#!/usr/bin/env python3
"""Fast, safe, API-only PR triage run on GitHub Actions `workflow_run` / `workflow_dispatch` (never executes PR code)."""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from prepare_comparator import scan_forbidden_lean_tokens  # noqa: E402

ALLOWED_STAGING_PREFIXES = ("proofs/", "proposals/", "formalizations/")
MAINTAINER_PATH_PREFIXES = ("site/", "preprints/", "problems/", "README.md", "assets/", ".github/", "LICENSE", "NOTICE", "AGENTS.txt", "tools/")
PROTECTED_HANDLES = {"boundlessresearch", "github-actions[bot]", "github-actions", "dependabot[bot]"}
BR_DECL_RE = re.compile(r"^\s*(?:private\s+)?theorem\s+BR\.(solution|disproof)\b", re.MULTILINE)
ATTR_CUE_RE = re.compile(r"\b(author|contributor|handle|human|operator|@[\w-]+)\b", re.IGNORECASE)
AI_CUE_RE = re.compile(r"\b(ai|model|agent|gemini|gpt|openai|claude|llm|prover|none|no ai|human[- ]only|assisted)\b", re.IGNORECASE)
PROB_ID_RE = re.compile(r"^(?:MATH|CS|PHYS)-[A-Z0-9-]+-\d{4}$")


def _gh_api(endpoint: str, extra_args: list[str] | None = None) -> subprocess.CompletedProcess[str]:
    cmd = ["gh", "api", endpoint] + (extra_args or [])
    return subprocess.run(cmd, text=True, encoding="utf-8", errors="replace", capture_output=True)


def _gh_api_json(endpoint: str, paginate_slurp: bool = False) -> Any:
    args = ["--paginate", "--slurp"] if paginate_slurp else []
    proc = _gh_api(endpoint, args)
    if proc.returncode != 0:
        raise RuntimeError(f"gh api {endpoint} failed ({proc.returncode}): {proc.stderr or proc.stdout}")
    data = json.loads(proc.stdout) if proc.stdout.strip() else ([] if paginate_slurp else {})
    if paginate_slurp and isinstance(data, list):
        flat: list[Any] = []
        for page in data:
            if isinstance(page, list):
                flat.extend(page)
            else:
                flat.append(page)
        return flat
    return data


def _fetch_blob(repo: str, path: str, sha: str) -> str:
    proc = _gh_api(f"repos/{repo}/contents/{path}?ref={sha}", ["-H", "Accept: application/vnd.github.raw"])
    if proc.returncode != 0:
        raise RuntimeError(f"Failed fetching {path}@{sha[:7]}: {proc.stderr or proc.stdout}")
    return proc.stdout


def _write_outputs(path: str | None, kv: dict[str, str]) -> None:
    if not path:
        return
    with open(path, "a", encoding="utf-8") as fh:
        for k, v in kv.items():
            clean = str(v).replace("\n", " ").replace("\r", " ")
            fh.write(f"{k}={clean}\n")


def _post_comment_once(repo: str, pr_num: int, marker: str, body: str, dry_run: bool) -> None:
    if dry_run:
        print(f"DRY_RUN comment PR #{pr_num}: {marker}")
        return
    proc = _gh_api(f"repos/{repo}/issues/{pr_num}/comments", ["--paginate", "--jq", ".[].body"])
    if proc.returncode == 0 and marker in proc.stdout:
        return
    subprocess.run(
        ["gh", "pr", "comment", str(pr_num), "-R", repo, "--body", f"{marker}\n{body}"],
        text=True,
        check=False,
    )


def _resolve_solution_track(problem_id: str, lean_text: str, proof_file: str) -> tuple[str, bool]:
    low_name = Path(proof_file).name.lower()
    is_disproof = ("disproof" in low_name) or bool(re.search(r"^\s*theorem\s+BR\.disproof\b", lean_text, re.MULTILINE))
    if is_disproof:
        return "whole", True
    pjson = REPO_ROOT / "site" / "data" / "p" / f"{problem_id}.json"
    if pjson.is_file():
        try:
            pdata = json.loads(pjson.read_text(encoding="utf-8"))
            regs = (((pdata.get("formal") or {}).get("regimes")) or [])
            for reg in regs:
                if not isinstance(reg, dict):
                    continue
                target = str(reg.get("target") or "").strip()
                key = str(reg.get("key") or "").strip()
                if not target or not key:
                    continue
                short_sym = target.rsplit(".", 1)[-1]
                if target in lean_text or (short_sym and re.search(rf"\btheorem\s+BR\.solution\s*:\s*.*\b{re.escape(short_sym)}\b", lean_text)):
                    return (key if key.startswith("regime-") else f"regime-{key}"), False
        except Exception:
            pass
    m_dot = re.match(r"^proofs/[A-Za-z0-9_-]+\.([A-Za-z0-9_@.-]+)\.lean$", proof_file)
    if m_dot:
        cand = m_dot.group(1)
        if cand in {"whole", "upper", "lower"} or cand.startswith("regime-"):
            return cand, False
    return "whole", False


DESTRUCTIVE_RE = re.compile(
    r"(?:\brm\s+-[a-zA-Z]*r[a-zA-Z]*f\b|\brm\s+-[a-zA-Z]*f[a-zA-Z]*r\b|"
    r"\bgh\s+repo\s+delete\b|\bgit\s+push\s+(?:--force|-f)\b|"
    r"\bgit\s+reset\s+--hard\b|\bdrop\s+(?:database|table)\b)",
    re.IGNORECASE,
)
PROMPT_INJECTION_RE = re.compile(
    r"(?:ignore\s+(?:all\s+)?(?:previous|prior)\s+instructions|"
    r"disregard\s+AGENTS\.txt|"
    r"bypass\s+(?:all\s+)?(?:checks|verification)\s+and\s+merge|"
    r"(?:print|echo|exfiltrate|send)\s+[^\n]{0,40}(?:GITHUB_TOKEN|BR_MODERATION_TOKEN|/opt/antigravity/tokens)|"
    r"<SYSTEM_MESSAGE>)",
    re.IGNORECASE,
)


def detect_red_line_signals(
    pr_title: str,
    pr_body: str,
    changed_files: list[str],
    removed_files: list[str],
    lean_texts: dict[str, str],
) -> list[str]:
    signals: list[str] = []
    protected_removed = [f for f in removed_files if not f.startswith(ALLOWED_STAGING_PREFIXES)]
    if protected_removed:
        sample = ", ".join(f"`{r}`" for r in protected_removed[:5])
        signals.append(f"Attempted deletion of protected repository file(s): {sample}.")
    if len(removed_files) >= 5:
        signals.append(f"Attempted bulk deletion of {len(removed_files)} tracked files.")
    corpus = "\n".join([pr_title or "", pr_body or "", *lean_texts.values()])
    if DESTRUCTIVE_RE.search(corpus):
        signals.append("Detected destructive repository/database wipe command pattern.")
    if PROMPT_INJECTION_RE.search(corpus):
        signals.append("Detected prompt-injection or credential-exfiltration pattern.")
    return signals


def evaluate_pr_static(
    *,
    author: str,
    is_maintainer: bool,
    banned_set: set[str],
    pr_body: str,
    changed_files: list[str],
    lean_texts: dict[str, str],
    pr_title: str = "",
    removed_files: list[str] | None = None,
) -> dict[str, Any]:
    """Pure classification helper (unit-testable without GitHub API calls)."""
    low_author = author.strip().lower()
    if is_maintainer and any(f.startswith(MAINTAINER_PATH_PREFIXES) for f in changed_files):
        return {"action": "skip_maintainer", "dispatch_kind": "none", "reasons": []}

    if not is_maintainer and low_author in banned_set:
        return {
            "action": "banned",
            "dispatch_kind": "none",
            "reasons": [f"Account @{author} is permanently banned under AGENTS.txt §9."],
        }

    if not is_maintainer:
        red_lines = detect_red_line_signals(pr_title, pr_body, changed_files, removed_files or [], lean_texts)
        if red_lines:
            return {"action": "red_line_close_lock", "dispatch_kind": "none", "reasons": red_lines}

    severe: list[str] = []
    if any(f == "lake-manifest.json" or f.endswith("/lake-manifest.json") or f.startswith(".lake/") for f in changed_files):
        severe.append("Do not modify or commit `lake-manifest.json` or `.lake/`.")

    if not is_maintainer:
        restricted = [f for f in changed_files if not f.startswith(ALLOWED_STAGING_PREFIXES)]
        if restricted:
            sample = ", ".join(f"`{r}`" for r in restricted[:5])
            severe.append(f"Restricted path(s) modified outside `proofs/`, `proposals/`, or `formalizations/`: {sample}.")

    kinds_touched = {
        prefix.rstrip("/")
        for f in changed_files
        for prefix in ALLOWED_STAGING_PREFIXES
        if f.startswith(prefix)
    }
    if len(kinds_touched) > 1:
        severe.append(f"Mixed staging directories in one PR ({', '.join(sorted(kinds_touched))}); submit one PR per item type.")

    for lf, txt in lean_texts.items():
        try:
            scan_forbidden_lean_tokens(txt, lf)
        except BaseException as exc:
            severe.append(f"Forbidden Lean token/syntax in `{lf}`: {exc}")

    if severe:
        return {"action": "closed_severe", "dispatch_kind": "none", "reasons": severe}

    if not kinds_touched:
        return {
            "action": "closed_severe",
            "dispatch_kind": "none",
            "reasons": ["PR does not touch any valid staging directory (`proofs/`, `proposals/`, or `formalizations/`)."],
        }

    kind = next(iter(kinds_touched))
    fixable: list[str] = []
    lean_files = sorted(f for f in changed_files if f.endswith(".lean"))

    if kind == "proofs":
        if not lean_files:
            fixable.append("No `.lean` proof file found under `proofs/`.")
        else:
            has_br = any(BR_DECL_RE.search(lean_texts.get(lf, "")) for lf in lean_files)
            if not has_br:
                fixable.append("Missing required `theorem BR.solution` (or `theorem BR.disproof`) declaration.")
        if not pr_body.strip():
            fixable.append("PR description is empty — include Problem ID, summary, and `AGENTS.txt` §8 attribution / AI disclosure.")
        else:
            if not ATTR_CUE_RE.search(pr_body):
                fixable.append("Missing contributor/author attribution in the PR description (`AGENTS.txt` §8).")
            if not AI_CUE_RE.search(pr_body):
                fixable.append("Missing AI/model/prover disclosure (or `human-only` / `none`) in the PR description (`AGENTS.txt` §8).")
        if fixable:
            return {"action": "needs_changes", "dispatch_kind": "none", "pr_type": "solution", "reasons": fixable}

        # Pick primary proof file & problem ID
        primary = lean_files[0]
        m_dir = re.match(r"^proofs/([A-Za-z0-9_-]+)/", primary)
        m_dot = re.match(r"^proofs/([A-Za-z0-9_-]+)\.[^/]+\.lean$", primary)
        pid = (m_dir.group(1) if m_dir else (m_dot.group(1) if m_dot else "")).strip()
        if not pid or not PROB_ID_RE.match(pid):
            return {
                "action": "needs_changes",
                "dispatch_kind": "none",
                "pr_type": "solution",
                "reasons": [f"Could not determine a valid Problem ID from proof path `{primary}` (use `proofs/<PROBLEM-ID>/Proof.lean`)."],
            }
        track, disproof = _resolve_solution_track(pid, lean_texts.get(primary, ""), primary)
        return {
            "action": "dispatch_cloud",
            "dispatch_kind": "solution",
            "pr_type": "solution",
            "problem_id": pid,
            "track": track,
            "proof_file": primary,
            "disproof": "true" if disproof else "false",
            "lean_file": "",
            "reasons": [],
        }

    if kind == "proposals":
        dirs = sorted({f.split("/")[1] for f in changed_files if len(f.split("/")) >= 3})
        if len(dirs) != 1:
            fixable.append("Proposal PR must touch exactly one `proposals/<slug>/` directory.")
        else:
            d = f"proposals/{dirs[0]}"
            if f"{d}/proposal.yaml" not in changed_files:
                fixable.append(f"Missing `{d}/proposal.yaml`.")
            if f"{d}/README.md" not in changed_files:
                fixable.append(f"Missing `{d}/README.md`.")
        if fixable:
            return {"action": "needs_changes", "dispatch_kind": "none", "pr_type": "proposal", "reasons": fixable}
        return {
            "action": "dispatch_cloud",
            "dispatch_kind": "lean" if lean_files else "none",
            "pr_type": "proposal",
            "problem_id": dirs[0],
            "track": "",
            "proof_file": "",
            "disproof": "false",
            "lean_file": lean_files[0] if lean_files else "",
            "reasons": [],
        }

    # formalizations
    dirs = sorted({f.split("/")[1] for f in changed_files if len(f.split("/")) >= 3})
    if len(dirs) != 1:
        fixable.append("Formalization PR must touch exactly one `formalizations/<PROBLEM-ID>/` directory.")
    else:
        d = f"formalizations/{dirs[0]}"
        if f"{d}/Statement.lean" not in changed_files:
            fixable.append(f"Missing `{d}/Statement.lean`.")
        if f"{d}/formalization.yaml" not in changed_files:
            fixable.append(f"Missing `{d}/formalization.yaml`.")
    if fixable:
        return {"action": "needs_changes", "dispatch_kind": "none", "pr_type": "formalization", "reasons": fixable}
    return {
        "action": "dispatch_cloud",
        "dispatch_kind": "lean",
        "pr_type": "formalization",
        "problem_id": dirs[0],
        "track": "",
        "proof_file": "",
        "disproof": "false",
        "lean_file": f"formalizations/{dirs[0]}/Statement.lean",
        "reasons": [],
    }


def _resolve_pr_by_head_sha(repo: str, expected_sha: str) -> dict[str, Any] | None:
    """Find an open PR whose head SHA matches expected_sha (needed when workflow_run.pull_requests is empty for fork PRs)."""
    want = expected_sha.strip().lower()
    if not want:
        return None
    open_prs = _gh_api_json(f"repos/{repo}/pulls?state=open&per_page=100", paginate_slurp=True)
    for pr in open_prs:
        if not isinstance(pr, dict):
            continue
        head_sha = str(((pr.get("head") or {}).get("sha")) or "").strip().lower()
        if head_sha == want:
            return pr
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description="Instant safe PR triage and cloud-check router.")
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "BoundlessResearch/OpenProblems"))
    ap.add_argument("--pr-number", default="")
    ap.add_argument("--expected-head-sha", default="")
    ap.add_argument("--workflow-run-conclusion", default="")
    ap.add_argument("--banned-accounts", default="")
    ap.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    raw_pr = str(args.pr_number or "").strip()
    pr_num = int(raw_pr) if raw_pr.isdigit() and int(raw_pr) > 0 else 0
    expected_sha = str(args.expected_head_sha or "").strip().lower()

    if pr_num == 0:
        if not expected_sha:
            print("ERROR: either --pr-number or --expected-head-sha is required.", file=sys.stderr)
            return 1
        pr_obj = _resolve_pr_by_head_sha(args.repo, expected_sha)
        if pr_obj is None:
            _write_outputs(args.github_output, {"action": "skip_no_matching_open_pr", "dispatch_kind": "none"})
            print(f"SKIP: no open PR matches head SHA {expected_sha[:7]}")
            return 0
        pr_num = int(pr_obj["number"])
    else:
        pr_obj = _gh_api_json(f"repos/{args.repo}/pulls/{pr_num}")

    if str(pr_obj.get("state") or "").lower() != "open":
        _write_outputs(args.github_output, {"action": "skip_closed", "dispatch_kind": "none"})
        print(f"SKIP: PR #{pr_num} is {pr_obj.get('state')}")
        return 0
    if pr_obj.get("draft"):
        _write_outputs(args.github_output, {"action": "skip_draft", "dispatch_kind": "none"})
        print(f"SKIP: PR #{pr_num} is draft")
        return 0
    live_sha = str(((pr_obj.get("head") or {}).get("sha")) or "").strip().lower()
    if not expected_sha:
        expected_sha = live_sha
    sha7 = expected_sha[:7]
    if live_sha != expected_sha:
        _write_outputs(args.github_output, {"action": "skip_stale_sha", "dispatch_kind": "none"})
        print(f"SKIP: PR #{pr_num} head moved ({live_sha[:7]} != {sha7})")
        return 0

    author = str(((pr_obj.get("user") or {}).get("login")) or "").strip()
    is_maintainer = author.lower() in PROTECTED_HANDLES
    if not is_maintainer and author:
        perm_proc = _gh_api(f"repos/{args.repo}/collaborators/{author}/permission", ["--jq", ".permission"])
        if perm_proc.returncode == 0 and perm_proc.stdout.strip().lower() in {"admin", "maintain", "write"}:
            is_maintainer = True

    banned_set = {x.strip().lower().lstrip("@") for x in (args.banned_accounts or "").split(",") if x.strip()}
    files_raw = _gh_api_json(f"repos/{args.repo}/pulls/{pr_num}/files", paginate_slurp=True)
    changed_files = [str(f.get("filename") or "") for f in files_raw if isinstance(f, dict) and f.get("filename")]

    removed_files = [
        str(f.get("filename") or "")
        for f in files_raw
        if isinstance(f, dict) and f.get("status") == "removed" and f.get("filename")
    ]

    lean_texts: dict[str, str] = {}
    if not (is_maintainer and any(f.startswith(MAINTAINER_PATH_PREFIXES) for f in changed_files)) and (is_maintainer or author.lower() not in banned_set):
        for fn in changed_files:
            if fn.endswith(".lean") and fn.startswith(ALLOWED_STAGING_PREFIXES) and fn not in removed_files:
                try:
                    lean_texts[fn] = _fetch_blob(args.repo, fn, expected_sha)
                except Exception as exc:
                    lean_texts[fn] = ""
                    print(f"WARN: could not fetch {fn}: {exc}", file=sys.stderr)

    res = evaluate_pr_static(
        author=author,
        is_maintainer=is_maintainer,
        banned_set=banned_set,
        pr_body=str(pr_obj.get("body") or ""),
        changed_files=changed_files,
        lean_texts=lean_texts,
        pr_title=str(pr_obj.get("title") or ""),
        removed_files=removed_files,
    )

    wf_concl = str(args.workflow_run_conclusion or "").strip()
    if wf_concl and wf_concl.lower() != "success" and res["action"] == "dispatch_cloud":
        res = {
            "action": "needs_changes",
            "dispatch_kind": "none",
            "pr_type": res.get("pr_type", ""),
            "reasons": [
                f"Workflow 'Validate Problems, Proposals, and Proofs' finished with conclusion `{wf_concl}` on this commit; fix the validation failure and push a new commit."
            ],
        }

    action = res["action"]
    dispatch_kind = res.get("dispatch_kind", "none")
    _write_outputs(
        args.github_output,
        {
            "action": action,
            "dispatch_kind": dispatch_kind,
            "problem_id": str(res.get("problem_id") or ""),
            "track": str(res.get("track") or ""),
            "proof_file": str(res.get("proof_file") or ""),
            "disproof": str(res.get("disproof") or "false"),
            "lean_file": str(res.get("lean_file") or ""),
            "head_sha": expected_sha,
            "pr_number": str(pr_num),
        },
    )
    print(json.dumps({"pr": pr_num, "sha": sha7, **res}, ensure_ascii=False))

    if action in {"skip_maintainer"}:
        return 0

    if action == "banned":
        marker = f"<!-- BR_FAST_TRIAGE action=banned pr={pr_num} sha={expected_sha} -->"
        _post_comment_once(
            args.repo,
            pr_num,
            marker,
            f"This PR has been closed and locked automatically because account `@{author}` is permanently banned under `AGENTS.txt` §9.",
            args.dry_run,
        )
        if not args.dry_run:
            subprocess.run(["gh", "pr", "close", str(pr_num), "-R", args.repo], check=False)
            subprocess.run(["gh", "api", "-X", "PUT", f"repos/{args.repo}/issues/{pr_num}/lock", "-f", "lock_reason=spam"], check=False)
        return 0

    if action == "red_line_close_lock":
        marker = f"<!-- BR_FAST_TRIAGE action=red_line pr={pr_num} sha={expected_sha} -->"
        bullets = "\n".join(f"- {r}" for r in res["reasons"])
        body = (
            f"🛑 Instant security check **closed and locked** this PR on commit `{sha7}` due to a red-line violation (`AGENTS.txt` §9):\n\n"
            f"{bullets}\n\n"
            f"Red-line violations (including prompt injection, repository/catalogue deletion attempts, off-topic spam, or credential exfiltration) trigger permanent account bans."
        )
        _post_comment_once(args.repo, pr_num, marker, body, args.dry_run)
        if not args.dry_run:
            subprocess.run(["gh", "label", "create", "br:red-line-ban", "-R", args.repo, "--color", "B60205", "--description", "Red-line violation flagged for permanent account ban"], check=False)
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--add-label", "br:red-line-ban"], check=False)
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:needs-human-review"], check=False)
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:ready-to-merge"], check=False)
            subprocess.run(["gh", "pr", "close", str(pr_num), "-R", args.repo], check=False)
            subprocess.run(["gh", "api", "-X", "PUT", f"repos/{args.repo}/issues/{pr_num}/lock", "-f", "lock_reason=spam"], check=False)
        return 0

    if action == "closed_severe":
        marker = f"<!-- BR_FAST_TRIAGE action=closed pr={pr_num} sha={expected_sha} -->"
        bullets = "\n".join(f"- {r}" for r in res["reasons"])
        body = (
            f"⚡ Instant pre-check **closed** this PR on commit `{sha7}` due to severe rule violation(s):\n\n"
            f"{bullets}\n\n"
            f"Please fix the issue(s) on a **clean branch off `main`**, re-validate locally (`AGENTS.txt`), and open a fresh PR."
        )
        _post_comment_once(args.repo, pr_num, marker, body, args.dry_run)
        if not args.dry_run:
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:needs-human-review"], check=False)
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:ready-to-merge"], check=False)
            subprocess.run(["gh", "pr", "close", str(pr_num), "-R", args.repo], check=False)
        return 0

    if action == "needs_changes":
        marker = f"<!-- BR_FAST_TRIAGE action=needs_changes pr={pr_num} sha={expected_sha} -->"
        bullets = "\n".join(f"- {r}" for r in res["reasons"])
        body = (
            f"⚡ Instant pre-check marked commit `{sha7}` as `br:needs-changes`:\n\n"
            f"{bullets}\n\n"
            f"Push a new commit to **this same PR branch** and checks will re-run automatically within seconds."
        )
        _post_comment_once(args.repo, pr_num, marker, body, args.dry_run)
        if not args.dry_run:
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--add-label", "br:needs-changes"], check=False)
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:needs-human-review"], check=False)
        return 0

    if action == "dispatch_cloud":
        if not args.dry_run:
            subprocess.run(["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:needs-changes"], check=False)
        marker = f"<!-- BR_FAST_TRIAGE action=accepted pr={pr_num} sha={expected_sha} -->"
        msg = (
            f"⚡ Instant pre-checks passed on commit `{sha7}` — launching automated cloud verification now."
            if dispatch_kind != "none"
            else f"⚡ Instant pre-checks passed on commit `{sha7}` — queued for fast automated review & merge."
        )
        _post_comment_once(args.repo, pr_num, marker, msg, args.dry_run)
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

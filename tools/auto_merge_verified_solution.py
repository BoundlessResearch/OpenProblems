#!/usr/bin/env python3
"""SHA-locked GitHub Actions auto-merge for verified solution PRs (never executes PR code)."""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from prepare_comparator import scan_forbidden_lean_tokens  # noqa: E402

BLOCKING_LABELS = {"br:needs-human-review", "br:red-line-ban", "br:needs-changes", "br:hold"}
BR_DECL_RE = re.compile(r"^\s*(?:private\s+)?theorem\s+BR\.(solution|disproof)\b", re.MULTILINE)
TRUSTED_MARKER_AUTHORS = {"github-actions[bot]", "github-actions"}
COMPARATOR_MARKER_RE = re.compile(r"<!--\s*BR_CLOUD_CHECK\s+([^>]+?)\s*-->")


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


def _extract_comparator_pass(comments: list[dict[str, Any]], pr_num: int, expected_sha: str) -> str | None:
    """Return run_url if a trusted github-actions[bot] comparator PASS marker matches (pr, sha)."""
    want_sha = expected_sha.strip().lower()
    for c in comments:
        if not isinstance(c, dict):
            continue
        author = str(((c.get("user") or {}).get("login")) or "").strip().lower()
        if author not in TRUSTED_MARKER_AUTHORS:
            continue
        body = str(c.get("body") or "")
        for m in COMPARATOR_MARKER_RE.finditer(body):
            kv: dict[str, str] = {}
            for tok in m.group(1).split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    kv[k.strip()] = v.strip()
            if (
                kv.get("kind") == "comparator"
                and kv.get("pr") == str(pr_num)
                and kv.get("sha", "").lower() == want_sha
                and kv.get("verdict") == "PASS"
            ):
                return kv.get("run_url", "")
    return None


def _pr_touches_problem(pr_obj: dict[str, Any], problem_id: str) -> bool:
    if not problem_id:
        return False
    prefix_dir = f"proofs/{problem_id}/"
    prefix_dot = f"proofs/{problem_id}."
    for f in pr_obj.get("files") or []:
        path = str((f or {}).get("path") or (f or {}).get("filename") or "")
        if path.startswith(prefix_dir) or path.startswith(prefix_dot):
            return True
    return False


def verify_merge_gates(
    *,
    pr_num: int,
    expected_head_sha: str,
    problem_id: str,
    pr_obj: dict[str, Any],
    changed_files: list[str],
    lean_texts: dict[str, str],
    open_prs: list[dict[str, Any]],
    comments: list[dict[str, Any]],
    verify_pr_runs: list[dict[str, Any]],
) -> dict[str, Any]:
    """Pure security & readiness gate checker (unit-testable without API calls)."""
    want_sha = expected_head_sha.strip().lower()
    if str(pr_obj.get("state") or "").lower() != "open":
        return {"decision": "abort", "reason": f"PR #{pr_num} is not open (state={pr_obj.get('state')!r})."}
    if pr_obj.get("draft"):
        return {"decision": "abort", "reason": f"PR #{pr_num} is a draft."}
    base_ref = str(((pr_obj.get("base") or {}).get("ref")) or "")
    if base_ref != "main":
        return {"decision": "abort", "reason": f"PR #{pr_num} targets {base_ref!r}, not 'main'."}
    live_sha = str(((pr_obj.get("head") or {}).get("sha")) or "").strip().lower()
    if live_sha != want_sha:
        return {"decision": "abort", "reason": f"Head SHA mismatch: expected {want_sha[:7]}, got {live_sha[:7]}."}

    labels = {str((lbl or {}).get("name") or "") for lbl in (pr_obj.get("labels") or []) if isinstance(lbl, dict)}
    blocked = sorted(labels & BLOCKING_LABELS)
    if blocked:
        return {"decision": "abort", "reason": f"Blocking label(s) present: {', '.join(blocked)}."}

    if not changed_files:
        return {"decision": "abort", "reason": "No changed files in PR."}
    for fn in changed_files:
        if fn == "lake-manifest.json" or fn.endswith("/lake-manifest.json") or fn.startswith(".lake/"):
            return {"decision": "abort", "reason": f"Forbidden file modified: {fn}"}
        if not fn.startswith("proofs/"):
            return {"decision": "abort", "reason": f"Non-proof path modified: {fn}"}

    lean_files = [f for f in changed_files if f.endswith(".lean")]
    if not lean_files:
        return {"decision": "abort", "reason": "No .lean proof file found under proofs/."}

    has_br = False
    for lf in lean_files:
        txt = lean_texts.get(lf, "")
        try:
            scan_forbidden_lean_tokens(txt, lf)
        except BaseException as exc:
            return {"decision": "abort", "reason": f"Forbidden Lean token in {lf}: {exc}"}
        if BR_DECL_RE.search(txt):
            has_br = True
    if not has_br:
        return {"decision": "abort", "reason": "Missing theorem BR.solution / BR.disproof declaration."}

    competing = [
        int(o["number"])
        for o in open_prs
        if int(o.get("number") or 0) != pr_num and not o.get("isDraft") and _pr_touches_problem(o, problem_id)
    ]
    if competing:
        return {"decision": "skip_competing", "reason": f"Competing open PR(s) for {problem_id}: {competing}"}

    comp_run_url = _extract_comparator_pass(comments, pr_num, want_sha)
    if comp_run_url is None:
        return {"decision": "abort", "reason": f"Missing trusted comparator PASS marker for PR #{pr_num}@{want_sha[:7]}."}

    for run in verify_pr_runs:
        if str(run.get("status") or "") == "completed":
            concl = str(run.get("conclusion") or "").lower()
            if concl in {"failure", "timed_out", "cancelled"}:
                return {"decision": "abort", "reason": f"verify-pr.yml failed (conclusion={concl})."}

    return {"decision": "merge", "comparator_run_url": comp_run_url, "reason": "All merge gates passed."}


def _wait_verify_pr_runs(repo: str, expected_sha: str, max_wait_sec: int = 45) -> list[dict[str, Any]]:
    deadline = time.monotonic() + max_wait_sec
    while True:
        data = _gh_api_json(f"repos/{repo}/actions/runs?head_sha={expected_sha}&per_page=30")
        runs = [
            r for r in (data.get("workflow_runs") or [])
            if isinstance(r, dict) and str(r.get("path") or "").endswith("/verify-pr.yml")
        ]
        pending = any(str(r.get("status") or "") in {"queued", "in_progress"} for r in runs)
        if not pending or time.monotonic() >= deadline:
            return runs
        time.sleep(5)


def _sanitize_disclosure(text: str, max_len: int = 160) -> str:
    """Strip markdown, control chars, and shell/LaTeX metacharacters from extracted AI metadata."""
    s = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", str(text or ""))
    s = re.sub(r"[*`\\${};|<>\r\n\t]+", " ", s)
    s = re.sub(r"[\x00-\x1f\x7f]+", " ", s)
    s = re.sub(r"\s+", " ", s).strip(" ,.;:-")
    if len(s) > max_len:
        s = s[:max_len].rstrip(" ,.;:-")
    return s


_DISCLOSURE_LABEL_RE = re.compile(
    r"^\s*(?:[-*]\s*)?(?:\*\*)?"
    r"(ai\s*/\s*prover\s*/\s*agent\s*disclosure"
    r"|ai\s+assistance\s+disclosure"
    r"|ai\s+disclosure"
    r"|ai\s+assistance"
    r"|ai\s*/\s*tools"
    r"|ai\s+tools"
    r"|agent"
    r"|model)"
    r"(?:\s*\([^)]*\))?"
    r"(?:\*\*)?\s*:\s*(.+)$",
    re.IGNORECASE,
)

_NEGATIVE_DISCLOSURE_RE = re.compile(
    r"^\s*(?:none|n/a|na|no\s+ai|not\s+used|none\s+used|none\s+disclosed)\b",
    re.IGNORECASE,
)

_KNOWN_MODELS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bGemini\s*\(\s*Google\s+DeepMind\s*\)", re.IGNORECASE), "Gemini (Google DeepMind)"),
    (re.compile(r"\bGoogle\s+Gemini\b", re.IGNORECASE), "Google Gemini"),
    (re.compile(r"\bGemini(?:\s+[0-9]+(?:\.[0-9]+)?(?:\s+(?:Pro|Flash|Ultra))?)?\b", re.IGNORECASE), ""),
    (re.compile(r"\bClaude\s+(?:Opus|Sonnet|Haiku)(?:\s+[0-9]+(?:\.[0-9]+)?)(?:\s*\(\s*Anthropic\s*\))?", re.IGNORECASE), ""),
    (re.compile(r"\bClaude\s*\(\s*Anthropic\s*\)", re.IGNORECASE), "Claude (Anthropic)"),
    (re.compile(r"\bClaude\b", re.IGNORECASE), "Claude"),
    (re.compile(r"\bOpenAI\s+ChatGPT\s*/\s*Codex\s*\(\s*GPT-[0-9A-Za-z.-]+\s*\)", re.IGNORECASE), ""),
    (re.compile(r"\bGPT-[0-9]+(?:\.[0-9]+)?[A-Za-z0-9-]*\b", re.IGNORECASE), ""),
    (re.compile(r"\bOpenAI\s+ChatGPT\b", re.IGNORECASE), "OpenAI ChatGPT"),
    (re.compile(r"\bDeepSeek(?:-[A-Za-z0-9.]+)?\b", re.IGNORECASE), ""),
    (re.compile(r"\bo[134](?:-[a-z]+)?\b"), ""),
]

_KNOWN_AGENTS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bClaude\s+Code\b", re.IGNORECASE), "Claude Code"),
    (re.compile(r"\bCodex\b", re.IGNORECASE), "Codex"),
    (re.compile(r"\bAntigravity\b", re.IGNORECASE), "Antigravity"),
    (re.compile(r"\bCursor\b", re.IGNORECASE), "Cursor"),
    (re.compile(r"\bcoding\s+agents?\b", re.IGNORECASE), "coding agents"),
]


def _append_unique(items: list[str], val: str) -> None:
    clean = _sanitize_disclosure(val, max_len=120)
    if not clean:
        return
    low = clean.lower()
    if any(x.lower() == low or low in x.lower() for x in items):
        return
    items.append(clean)


def extract_ai_disclosure(pr_body: str) -> tuple[str, str]:
    """Extract sanitized (agent, model) strings from a PR body's AI disclosure lines."""
    if not pr_body:
        return "", ""
    models: list[str] = []
    agents: list[str] = []
    fallback_models: list[str] = []
    explicit_agents: list[str] = []
    explicit_models: list[str] = []

    for raw_line in str(pr_body).splitlines():
        m = _DISCLOSURE_LABEL_RE.match(raw_line)
        if not m:
            continue
        label = re.sub(r"\s+", " ", m.group(1).strip().lower())
        val = _sanitize_disclosure(m.group(2), max_len=360)
        if not val or _NEGATIVE_DISCLOSURE_RE.match(val):
            continue
        if label == "agent":
            _append_unique(explicit_agents, val)
            continue
        if label == "model":
            _append_unique(explicit_models, val)
            continue

        matched_any = False
        for pat, canonical in _KNOWN_AGENTS:
            am = pat.search(val)
            if am:
                _append_unique(agents, canonical or am.group(0))
                matched_any = True
        for pat, canonical in _KNOWN_MODELS:
            mm = pat.search(val)
            if mm:
                tok = canonical or mm.group(0)
                if tok.lower() == "google gemini" and any("gemini (google deepmind)" in x.lower() for x in models):
                    continue
                if tok.lower() == "claude" and any(x.lower().startswith("claude ") for x in models):
                    continue
                if tok.lower() == "gemini" and any("gemini" in x.lower() for x in models):
                    continue
                _append_unique(models, tok)
                matched_any = True
        if not matched_any:
            first_sentence = re.split(r"(?<=[.!?])\s+", val, maxsplit=1)[0]
            _append_unique(fallback_models, _sanitize_disclosure(first_sentence, max_len=140))

    for a in explicit_agents:
        _append_unique(agents, a)
    for mdl in explicit_models:
        _append_unique(models, mdl)
    if not models and fallback_models:
        models = fallback_models

    agent_str = _sanitize_disclosure(", ".join(agents), max_len=160)
    model_str = _sanitize_disclosure(", ".join(models), max_len=160)
    return agent_str, model_str


def _write_outputs(path: str, kv: dict[str, str]) -> None:
    if not path:
        return
    with open(path, "a", encoding="utf-8") as fh:
        for k, v in kv.items():
            clean = str(v).replace("\r", " ").replace("\n", " ").strip()
            fh.write(f"{k}={clean}\n")


def main() -> int:
    ap = argparse.ArgumentParser(description="SHA-locked auto-merge for verified solution PRs.")
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "BoundlessResearch/OpenProblems"))
    ap.add_argument("--pr-number", type=int, required=True)
    ap.add_argument("--expected-head-sha", required=True)
    ap.add_argument("--problem-id", required=True)
    ap.add_argument("--track", default="whole")
    ap.add_argument("--proof-file", default="")
    ap.add_argument("--disproof", default="false")
    ap.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    pr_num = args.pr_number
    expected_sha = args.expected_head_sha.strip().lower()
    sha7 = expected_sha[:7]

    pr_obj = _gh_api_json(f"repos/{args.repo}/pulls/{pr_num}")
    files_raw = _gh_api_json(f"repos/{args.repo}/pulls/{pr_num}/files", paginate_slurp=True)
    changed_files = [str(f.get("filename") or "") for f in files_raw if isinstance(f, dict) and f.get("filename")]

    lean_texts: dict[str, str] = {}
    for fn in changed_files:
        if fn.endswith(".lean") and fn.startswith("proofs/"):
            lean_texts[fn] = _fetch_blob(args.repo, fn, expected_sha)

    open_proc = subprocess.run(
        ["gh", "pr", "list", "-R", args.repo, "--state", "open", "--limit", "100", "--json", "number,isDraft,files,title"],
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        check=True,
    )
    open_prs = json.loads(open_proc.stdout) if open_proc.stdout.strip() else []
    comments = _gh_api_json(f"repos/{args.repo}/issues/{pr_num}/comments", paginate_slurp=True)
    verify_pr_runs = _wait_verify_pr_runs(args.repo, expected_sha, max_wait_sec=0 if args.dry_run else 45)

    res = verify_merge_gates(
        pr_num=pr_num,
        expected_head_sha=expected_sha,
        problem_id=args.problem_id.strip(),
        pr_obj=pr_obj,
        changed_files=changed_files,
        lean_texts=lean_texts,
        open_prs=open_prs,
        comments=comments,
        verify_pr_runs=verify_pr_runs,
    )
    print(json.dumps({"pr": pr_num, "sha": sha7, **res}, ensure_ascii=False))

    if res["decision"] == "skip_competing":
        _write_outputs(args.github_output, {"merged": "false"})
        print(f"SKIP_COMPETING_PR: {res['reason']}")
        return 0
    if res["decision"] != "merge":
        _write_outputs(args.github_output, {"merged": "false"})
        print(f"ABORT_MERGE: {res['reason']}", file=sys.stderr)
        return 1

    if args.dry_run:
        _write_outputs(args.github_output, {"merged": "false"})
        print(f"DRY_RUN_WOULD_MERGE pr={pr_num} sha={sha7}")
        return 0

    subprocess.run(
        ["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--add-label", "br:ready-to-merge,br:verified-comparator"],
        check=False,
    )
    subprocess.run(
        ["gh", "pr", "edit", str(pr_num), "-R", args.repo, "--remove-label", "br:needs-changes"],
        check=False,
    )

    merge_proc: subprocess.CompletedProcess[str] | None = None
    for attempt in range(1, 5):
        if attempt >= 2:
            re_pr = _gh_api_json(f"repos/{args.repo}/pulls/{pr_num}")
            if str(re_pr.get("state") or "").lower() != "open":
                print(f"ABORT_MERGE: PR #{pr_num} is no longer open (state={re_pr.get('state')!r}).", file=sys.stderr)
                return 1
            re_sha = str(((re_pr.get("head") or {}).get("sha")) or "").strip().lower()
            if re_sha != expected_sha:
                print(f"ABORT_MERGE: Head SHA moved on retry ({re_sha[:7]} != {sha7}).", file=sys.stderr)
                return 1
        merge_proc = subprocess.run(
            [
                "gh", "api", "-X", "PUT", f"repos/{args.repo}/pulls/{pr_num}/merge",
                "-f", f"sha={expected_sha}",
                "-f", "merge_method=squash",
            ],
            text=True,
            encoding="utf-8",
            errors="replace",
            capture_output=True,
        )
        if merge_proc.returncode == 0:
            break
        err_low = f"{merge_proc.stderr or ''} {merge_proc.stdout or ''}".lower()
        transient = any(
            tok in err_low
            for tok in ("base branch was modified", "not mergeable", "http 405", "http 409", "try the merge again")
        )
        if not transient or attempt == 4:
            break
        print(f"RETRY_MERGE attempt={attempt} pr={pr_num} sha={sha7}: transient merge race, sleeping 4s", file=sys.stderr)
        time.sleep(4)
    if merge_proc is None or merge_proc.returncode != 0:
        _write_outputs(args.github_output, {"merged": "false"})
        msg = f"{merge_proc.stderr or merge_proc.stdout}" if merge_proc else "no merge attempt executed"
        print(f"MERGE_FAILED: {msg}", file=sys.stderr)
        return 1

    merge_sha = expected_sha
    try:
        merge_json = json.loads(merge_proc.stdout) if merge_proc.stdout.strip() else {}
        if isinstance(merge_json, dict) and str(merge_json.get("sha") or "").strip():
            merge_sha = str(merge_json["sha"]).strip().lower()
    except json.JSONDecodeError:
        pass
    author_login = str(((pr_obj.get("user") or {}).get("login")) or "").strip()
    merged_date = datetime.now(timezone.utc).strftime("%Y-%m-%d")

    comp_url = res.get("comparator_run_url") or ""
    ai_agent, ai_model = extract_ai_disclosure(str(pr_obj.get("body") or ""))
    _write_outputs(
        args.github_output,
        {
            "merged": "true",
            "author_login": author_login,
            "comparator_url": comp_url,
            "merge_sha": merge_sha,
            "merged_date": merged_date,
            "ai_agent": ai_agent,
            "ai_model": ai_model,
        },
    )

    marker = f"<!-- BR_FAST_AUTO_MERGE pr={pr_num} sha={expected_sha} problem={args.problem_id} track={args.track} -->"
    kind_word = "disproof" if str(args.disproof).lower() == "true" else "solution"
    body_lines = [
        marker,
        f"🎉 Verified {kind_word} for **`{args.problem_id}`** (`{args.track}`) on commit `{sha7}` has been **automatically squash-merged**!",
        "",
    ]
    if comp_url:
        body_lines.append(f"- **Cloud Comparator Verification**: {comp_url}")
    body_lines.append("- **Next steps**: Catalogue stats and the live GitHub Pages site are updating automatically now; the PDF technical report will follow on the next cycle.")
    body = "\n".join(body_lines)

    c_check = _gh_api(f"repos/{args.repo}/issues/{pr_num}/comments", ["--paginate", "--jq", ".[].body"])
    if c_check.returncode != 0 or marker not in c_check.stdout:
        subprocess.run(["gh", "pr", "comment", str(pr_num), "-R", args.repo, "--body", body], check=False)

    print(f"AUTO_MERGED_SOLUTION pr={pr_num} sha={sha7} problem={args.problem_id} track={args.track} merge_sha={merge_sha[:7]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

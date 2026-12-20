#!/usr/bin/env python3
"""Prepare isolated cloud comparator / Lean check artifacts without checking out untrusted PRs.

Used inside ephemeral GitHub Actions runners (`.github/workflows/verify-solution.yml` and
`.github/workflows/verify-lean.yml`). Strictly stdlib-only.
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
P_DIR = REPO_ROOT / "site" / "data" / "p"

PROBLEM_ID_RE = re.compile(r"^[A-Z][A-Z0-9]*-[A-Z0-9]+-[A-Z0-9]+-[0-9]{4,}$")
TRACK_RE = re.compile(r"^[A-Za-z0-9._-]{1,64}$")
DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")

FORBIDDEN_LEAN_PATTERNS = [
    re.compile(
        r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|unsafeCast|run_meta|initialize)\b"
    ),
    re.compile(r"debug\.skipKernelTC"),
    re.compile(r"#eval\b"),
    re.compile(r"Elab\.Command"),
]

STDLIB_IMPORT_PREFIXES = ("Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq")
IMPORT_RE = re.compile(r"(?m)^\s*import\s+([^\s]+)")
PR_SAFE_DOC_EXTS = {".lean", ".md"}


def _gh_api_json(path_or_url: str, token: str | None) -> object:
    url = (
        path_or_url
        if path_or_url.startswith("https://")
        else f"https://api.github.com{path_or_url}"
    )
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "boundless-comparator-prep",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, headers=headers, method="GET")
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def _fetch_pr_info(repo: str, pr_number: int, token: str | None) -> tuple[str, list[dict]]:
    pr = _gh_api_json(f"/repos/{repo}/pulls/{pr_number}", token)
    if not isinstance(pr, dict):
        raise RuntimeError(f"Unexpected PR payload for #{pr_number}")
    head_sha = str(((pr.get("head") or {}).get("sha")) or "").strip()
    if not re.fullmatch(r"[0-9a-f]{40}", head_sha):
        raise RuntimeError(f"Invalid PR head SHA for #{pr_number}: {head_sha!r}")

    files: list[dict] = []
    page = 1
    while page <= 5:
        chunk = _gh_api_json(
            f"/repos/{repo}/pulls/{pr_number}/files?per_page=100&page={page}", token
        )
        if not isinstance(chunk, list):
            raise RuntimeError(f"Unexpected PR files payload for #{pr_number}")
        files.extend(chunk)
        if len(chunk) < 100:
            break
        page += 1
    if len(files) >= 500:
        raise RuntimeError(f"PR #{pr_number} touches too many files (>= 500); refusing.")
    return head_sha, files


def _fetch_blob_text(repo: str, rel_path: str, ref_sha: str, token: str | None) -> str:
    qpath = "/".join(urllib.parse.quote(seg, safe="") for seg in rel_path.split("/"))
    obj = _gh_api_json(
        f"/repos/{repo}/contents/{qpath}?ref={urllib.parse.quote(ref_sha)}", token
    )
    if not isinstance(obj, dict):
        raise RuntimeError(f"Unexpected contents object for {rel_path}")
    encoding = obj.get("encoding")
    content = obj.get("content")
    if encoding == "base64" and isinstance(content, str):
        return base64.b64decode(content).decode("utf-8")
    blob_sha = obj.get("sha")
    if isinstance(blob_sha, str) and blob_sha:
        blob = _gh_api_json(f"/repos/{repo}/git/blobs/{blob_sha}", token)
        if isinstance(blob, dict) and blob.get("encoding") == "base64":
            return base64.b64decode(blob["content"]).decode("utf-8")
    raise RuntimeError(f"Unable to download UTF-8 text for {rel_path} at {ref_sha}")


def scan_forbidden_lean_tokens(text: str, label: str) -> None:
    hits: list[str] = []
    for pat in FORBIDDEN_LEAN_PATTERNS:
        for m in pat.finditer(text):
            hits.append(m.group(0))
    if hits:
        uniq = sorted(set(hits))
        raise RuntimeError(f"Forbidden Lean tokens found in {label}: {uniq}")


def _safe_rel_path(raw: str, root: Path) -> Path:
    if not raw or raw.startswith("/") or "\\" in raw or ".." in Path(raw).parts:
        raise RuntimeError(f"Unsafe relative path: {raw!r}")
    target = (root / raw).resolve()
    root_resolved = root.resolve()
    try:
        target.relative_to(root_resolved)
    except ValueError as exc:
        raise RuntimeError(f"Path escapes root {root_resolved}: {raw!r}") from exc
    return target


def _write_gh_output(output_path: str | None, kv: dict[str, str]) -> None:
    if not output_path:
        return
    p = Path(output_path)
    with p.open("a", encoding="utf-8") as fh:
        for k, v in kv.items():
            clean = str(v).replace("\r", " ").replace("\n", " ").strip()
            fh.write(f"{k}={clean}\n")


def _load_lean_sources_index(p_dir: Path) -> dict[str, str]:
    sources: dict[str, str] = {}
    if not p_dir.is_dir():
        return sources
    for pfile in sorted(p_dir.glob("*.json")):
        try:
            data = json.loads(pfile.read_text(encoding="utf-8"))
        except Exception:
            continue
        ls = data.get("leanSources")
        if isinstance(ls, dict):
            for mod, src in ls.items():
                if isinstance(mod, str) and isinstance(src, str) and mod not in sources:
                    sources[mod] = src
    return sources


def hydrate_module_tree(
    target_module: str,
    local_sources: dict[str, str],
    out_dir: Path,
    p_dir: Path,
) -> list[str]:
    """Ensure `target_module` and its transitive non-Mathlib imports exist under `out_dir`."""
    if not MODULE_RE.match(target_module):
        raise RuntimeError(f"Invalid target Lean module name: {target_module!r}")

    hydrated: list[str] = []
    seen: set[str] = set()
    global_sources: dict[str, str] | None = None

    def ensure(mod: str) -> None:
        nonlocal global_sources
        if mod in seen:
            return
        seen.add(mod)
        if any(mod == pfx or mod.startswith(pfx + ".") for pfx in STDLIB_IMPORT_PREFIXES):
            return
        if not MODULE_RE.match(mod):
            raise RuntimeError(f"Unsafe imported module name: {mod!r}")
        rel_path = mod.replace(".", "/") + ".lean"
        disk_path = _safe_rel_path(rel_path, out_dir)
        if disk_path.is_file():
            src = disk_path.read_text(encoding="utf-8")
        else:
            src = local_sources.get(mod)
            if src is None:
                if global_sources is None:
                    global_sources = _load_lean_sources_index(p_dir)
                src = global_sources.get(mod)
            if src is None:
                raise RuntimeError(
                    f"Missing curated statement module {mod!r} ({rel_path}) on disk and in site/data/p/*.json"
                )
            disk_path.parent.mkdir(parents=True, exist_ok=True)
            disk_path.write_text(src, encoding="utf-8")
            hydrated.append(rel_path)

        for dep in IMPORT_RE.findall(src):
            ensure(dep)

    ensure(target_module)
    return hydrated


def resolve_target_spec(
    problem_json: dict,
    track: str,
    disproof: bool,
    custom_target: str,
) -> tuple[str, str]:
    formal = problem_json.get("formal") or {}
    lean_sources = problem_json.get("leanSources") or {}
    target_module = str(formal.get("module") or "").strip()
    if not target_module and isinstance(lean_sources, dict) and lean_sources:
        target_module = str(next(iter(lean_sources.keys()))).strip()
    if not target_module:
        pid = problem_json.get("id", "<unknown>")
        raise RuntimeError(f"Problem {pid} has no curated Lean statement module.")

    if custom_target.strip():
        ct = custom_target.strip()
        if "\n" in ct or "\r" in ct or ";" in ct or len(ct) > 500:
            raise RuntimeError("Invalid custom target proposition.")
        scan_forbidden_lean_tokens(ct, "--custom-target")
        prop_expr = f"¬ ({ct})" if disproof else ct
        return target_module, prop_expr

    targets = problem_json.get("targets") or {}
    regimes = problem_json.get("regimes") or []
    raw_target = ""
    if isinstance(targets, dict) and isinstance(targets.get(track), str):
        raw_target = targets[track].strip()
    elif isinstance(regimes, list):
        want_key = track[len("regime-") :] if track.startswith("regime-") else track
        for r in regimes:
            if isinstance(r, dict) and str(r.get("key") or "") == want_key:
                raw_target = str(r.get("target") or "").strip()
                break

    if not raw_target:
        avail = list(targets.keys()) if isinstance(targets, dict) else []
        if isinstance(regimes, list):
            for r in regimes:
                if isinstance(r, dict) and r.get("key"):
                    avail.append(f"regime-{r['key']}")
        raise RuntimeError(
            f"Unknown track {track!r} for {problem_json.get('id')}. Available: {avail}"
        )

    if not DECL_RE.match(raw_target):
        raise RuntimeError(f"Unsafe target proposition identifier: {raw_target!r}")
    prop_expr = f"¬ ({raw_target})" if disproof else raw_target
    return target_module, prop_expr


def _append_comparator_libs(lakefile_path: Path) -> None:
    text = lakefile_path.read_text(encoding="utf-8") if lakefile_path.is_file() else ""
    additions: list[str] = []
    if 'name = "ComparatorChallenge"' not in text:
        additions.append('[[lean_lib]]\nname = "ComparatorChallenge"\nroots = ["ComparatorChallenge"]\n')
    if 'name = "ComparatorSolution"' not in text:
        additions.append('[[lean_lib]]\nname = "ComparatorSolution"\nroots = ["ComparatorSolution"]\n')
    if additions:
        sep = "\n" if text and not text.endswith("\n") else ""
        suffix = "\n" if text else ""
        lakefile_path.write_text(text + sep + suffix + "\n".join(additions), encoding="utf-8")


def _validate_solution_pr_files(pid: str, files: list[dict]) -> list[str]:
    if not files:
        raise RuntimeError("PR modifies zero files.")
    single_prefix = f"proofs/{pid}."
    dir_prefix = f"proofs/{pid}/"
    lean_files: list[str] = []
    for f in files:
        fn = str(f.get("filename") or "")
        status = str(f.get("status") or "")
        if not fn or "\\" in fn or ".." in Path(fn).parts:
            raise RuntimeError(f"Unsafe filename in PR: {fn!r}")
        if status == "removed":
            raise RuntimeError(f"Solution PR cannot delete files ({fn}).")
        if not (fn.startswith(single_prefix) or fn.startswith(dir_prefix)):
            raise RuntimeError(
                f"Solution PR touches disallowed path {fn!r}; only proofs/{pid}.<track>.lean or proofs/{pid}/ is allowed."
            )
        ext = Path(fn).suffix.lower()
        if ext not in PR_SAFE_DOC_EXTS:
            raise RuntimeError(
                f"Solution PR contains disallowed file extension {fn!r} (only .lean and .md permitted)."
            )
        if ext == ".lean":
            lean_files.append(fn)
    if not lean_files:
        raise RuntimeError(f"No .lean proof files found under proofs/{pid}* in PR.")
    return lean_files


def _pick_primary_proof_file(
    pid: str, track: str, lean_files: list[str], explicit_file: str
) -> str:
    if explicit_file:
        if explicit_file not in lean_files:
            raise RuntimeError(
                f"Requested proof file {explicit_file!r} not in allowed PR proof files: {lean_files}"
            )
        return explicit_file
    cand_single = f"proofs/{pid}.{track}.lean"
    if cand_single in lean_files:
        return cand_single
    cand_multi = f"proofs/{pid}/Proof.lean"
    if cand_multi in lean_files:
        return cand_multi
    if len(lean_files) == 1:
        return lean_files[0]
    raise RuntimeError(
        f"Multiple .lean files present ({lean_files}); specify --proof-file explicitly."
    )


def cmd_solution(args: argparse.Namespace) -> None:
    pid = args.problem.strip()
    track = args.track.strip()
    thm_name = args.theorem_name.strip()
    if not PROBLEM_ID_RE.match(pid):
        raise RuntimeError(f"Invalid problem ID: {pid!r}")
    if not TRACK_RE.match(track):
        raise RuntimeError(f"Invalid track: {track!r}")
    if not DECL_RE.match(thm_name):
        raise RuntimeError(f"Invalid theorem name: {thm_name!r}")

    out_dir = Path(args.out_dir).resolve()
    pjson_path = Path(args.p_dir).resolve() / f"{pid}.json"
    if not pjson_path.is_file():
        raise RuntimeError(f"Missing problem detail JSON: {pjson_path}")
    problem_json = json.loads(pjson_path.read_text(encoding="utf-8"))

    target_module, prop_expr = resolve_target_spec(
        problem_json, track, args.disproof, args.custom_target
    )

    token = os.environ.get("GITHUB_TOKEN", "").strip() or None
    pr_head_sha = ""
    staged_proofs: dict[str, str] = {}

    if args.pr_number:
        pr_num = int(args.pr_number)
        pr_head_sha, files = _fetch_pr_info(args.repo, pr_num, token)
        exp_sha = args.expected_head_sha.strip().lower()
        if exp_sha and pr_head_sha != exp_sha:
            raise RuntimeError(
                f"TOCTOU head SHA mismatch for PR #{pr_num}: expected {exp_sha}, got {pr_head_sha}."
            )
        lean_files = _validate_solution_pr_files(pid, files)
        primary_rel = _pick_primary_proof_file(pid, track, lean_files, args.proof_file.strip())
        for rel in lean_files:
            content = _fetch_blob_text(args.repo, rel, pr_head_sha, token)
            scan_forbidden_lean_tokens(content, rel)
            staged_proofs[rel] = content
    else:
        proofs_root = out_dir / "proofs"
        if args.proof_file.strip():
            cand = _safe_rel_path(args.proof_file.strip(), out_dir)
            try:
                cand.relative_to(proofs_root.resolve())
            except ValueError as exc:
                raise RuntimeError(f"--proof-file must reside inside proofs/: {args.proof_file}") from exc
            if not cand.is_file() or cand.suffix != ".lean":
                raise RuntimeError(f"Proof file not found or not .lean: {args.proof_file}")
            primary_rel = str(cand.relative_to(out_dir))
            cands = [cand]
            multi_dir = out_dir / "proofs" / pid
            if multi_dir.is_dir() and cand.is_relative_to(multi_dir.resolve()):
                cands = sorted(multi_dir.rglob("*.lean"))
        else:
            single = out_dir / "proofs" / f"{pid}.{track}.lean"
            multi = out_dir / "proofs" / pid / "Proof.lean"
            if single.is_file():
                primary_rel = str(single.relative_to(out_dir))
                cands = [single]
            elif multi.is_file():
                primary_rel = str(multi.relative_to(out_dir))
                cands = sorted((out_dir / "proofs" / pid).rglob("*.lean"))
            else:
                raise RuntimeError(
                    f"No proof file found at proofs/{pid}.{track}.lean or proofs/{pid}/Proof.lean"
                )
        for p in cands:
            rel = str(p.relative_to(out_dir))
            content = p.read_text(encoding="utf-8")
            scan_forbidden_lean_tokens(content, rel)
            staged_proofs[rel] = content

    primary_src = staged_proofs[primary_rel]
    if not re.search(rf"(?m)^\s*import\s+{re.escape(target_module)}\b", primary_src):
        raise RuntimeError(
            f"Proof file {primary_rel} must import curated target module `{target_module}`."
        )

    hydrated = hydrate_module_tree(
        target_module,
        problem_json.get("leanSources") or {},
        out_dir,
        Path(args.p_dir).resolve(),
    )

    challenge_text = (
        f"import {target_module}\n\n"
        f"theorem {thm_name} : {prop_expr} := by\n"
        f"  sorry\n"
    )
    (out_dir / "ComparatorChallenge.lean").write_text(challenge_text, encoding="utf-8")
    (out_dir / "ComparatorSolution.lean").write_text(primary_src, encoding="utf-8")

    # Stage any helper modules inside proofs/<PID>/ under ComparatorSolution/
    dir_prefix = f"proofs/{pid}/"
    for rel, content in staged_proofs.items():
        if rel == primary_rel:
            continue
        if rel.startswith(dir_prefix):
            sub = rel[len(dir_prefix) :]
            dest = _safe_rel_path(f"ComparatorSolution/{sub}", out_dir)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")

    comp_cfg = {
        "challenge_module": "ComparatorChallenge",
        "solution_module": "ComparatorSolution",
        "theorem_names": [thm_name],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    (out_dir / "comparator.json").write_text(
        json.dumps(comp_cfg, indent=2) + "\n", encoding="utf-8"
    )
    _append_comparator_libs(out_dir / "lakefile.toml")

    meta = {
        "problem": pid,
        "track": track,
        "disproof": bool(args.disproof),
        "theorem_name": thm_name,
        "target_module": target_module,
        "target_prop": prop_expr,
        "proof_file": primary_rel,
        "pr_head_sha": pr_head_sha,
        "hydrated_modules": hydrated,
    }
    (out_dir / ".comparator_meta.json").write_text(
        json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    _write_gh_output(
        args.github_output or os.environ.get("GITHUB_OUTPUT"),
        {
            "target_module": target_module,
            "target_prop": prop_expr,
            "proof_file": primary_rel,
            "pr_head_sha": pr_head_sha,
            "theorem_name": thm_name,
        },
    )
    print(json.dumps(meta, ensure_ascii=False))


def cmd_fetch_pr_lean(args: argparse.Namespace) -> None:
    rel_file = args.file.strip()
    if not re.fullmatch(
        r"(?:formalizations|proposals)/[A-Za-z0-9._/-]+\.lean", rel_file
    ) or ".." in Path(rel_file).parts:
        raise RuntimeError(f"Invalid target Lean path for proposer/formalization: {rel_file!r}")

    parts = Path(rel_file).parts
    if len(parts) < 3:
        raise RuntimeError(f"Target path must live inside proposals/<slug>/ or formalizations/<ID>/: {rel_file!r}")
    allowed_dir_prefix = f"{parts[0]}/{parts[1]}/"

    token = os.environ.get("GITHUB_TOKEN", "").strip() or None
    pr_num = int(args.pr_number)
    head_sha, files = _fetch_pr_info(args.repo, pr_num, token)
    exp_sha = getattr(args, "expected_head_sha", "").strip().lower()
    if exp_sha and head_sha.lower() != exp_sha:
        raise RuntimeError(
            f"TOCTOU head SHA mismatch for PR #{pr_num}: expected {exp_sha}, got {head_sha}."
        )
    seen_target = False
    for f in files:
        fn = str(f.get("filename") or "")
        status = str(f.get("status") or "")
        if not fn or "\\" in fn or ".." in Path(fn).parts:
            raise RuntimeError(f"Unsafe filename in PR: {fn!r}")
        if status == "removed":
            raise RuntimeError(f"PR cannot delete repository files ({fn}).")
        if not fn.startswith(allowed_dir_prefix):
            raise RuntimeError(
                f"PR touches path outside {allowed_dir_prefix!r}: {fn!r}"
            )
        if fn == rel_file:
            seen_target = True

    if not seen_target:
        raise RuntimeError(f"Target file {rel_file!r} was not modified in PR #{args.pr_number}.")

    out_dir = Path(args.out_dir).resolve()
    content = _fetch_blob_text(args.repo, rel_file, head_sha, token)
    scan_forbidden_lean_tokens(content, rel_file)

    dest = _safe_rel_path(rel_file, out_dir)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(content, encoding="utf-8")

    _write_gh_output(
        args.github_output or os.environ.get("GITHUB_OUTPUT"),
        {"target_file": rel_file, "pr_head_sha": head_sha},
    )
    print(json.dumps({"target_file": rel_file, "pr_head_sha": head_sha}))


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Stage cloud Lean comparator challenge/solution or PR formalization files safely."
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_sol = sub.add_parser("solution", help="Prepare ComparatorChallenge, ComparatorSolution, and comparator.json")
    p_sol.add_argument("--problem", required=True)
    p_sol.add_argument("--track", default="whole")
    p_sol.add_argument("--disproof", action="store_true")
    p_sol.add_argument("--theorem-name", default="BR.solution")
    p_sol.add_argument("--custom-target", default="")
    p_sol.add_argument("--pr-number", default="")
    p_sol.add_argument("--expected-head-sha", default="")
    p_sol.add_argument("--proof-file", default="")
    p_sol.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "BoundlessResearch/OpenProblems"))
    p_sol.add_argument("--out-dir", default=str(REPO_ROOT))
    p_sol.add_argument("--p-dir", default=str(P_DIR))
    p_sol.add_argument("--github-output", default="")
    p_sol.set_defaults(func=cmd_solution)

    p_fetch = sub.add_parser("fetch-pr-lean", help="Fetch & static-scan a proposal/formalization .lean file from a PR")
    p_fetch.add_argument("--pr-number", required=True)
    p_fetch.add_argument("--expected-head-sha", default="")
    p_fetch.add_argument("--file", required=True)
    p_fetch.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "BoundlessResearch/OpenProblems"))
    p_fetch.add_argument("--out-dir", default=str(REPO_ROOT))
    p_fetch.add_argument("--github-output", default="")
    p_fetch.set_defaults(func=cmd_fetch_pr_lean)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic, idempotent catalog promoter for cloud-verified solution PRs.

Designed to run inside trusted GitHub Actions jobs on `main` (never executes PR code).
Updates only:
  - site/data/p/<PROBLEM_ID>.json
  - site/data/index.json
  - site/data/solved.json
  - site/data/stats.json
  - site/data/taxonomy.json
  - problems/<PROBLEM_ID>/problem.yaml (if present)

Does NOT modify README.md or assets/*.svg (refreshed separately by maintainer tooling).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

PROBLEM_ID_RE = re.compile(r"^[A-Z][A-Z0-9]*-[A-Z0-9]+-[A-Z0-9]+-[0-9]{4,}$")
TRACK_RE = re.compile(r"^[A-Za-z0-9._-]{1,64}$")
COMPARATOR_URL_RE = re.compile(
    r"^https://(?:github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/actions/runs/[0-9]+|comparator\.live\.lean-lang\.org/\S*)$"
)
GITHUB_LOGIN_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$")
SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def _parse_bool(val: str | bool) -> bool:
    if isinstance(val, bool):
        return val
    low = str(val).strip().lower()
    if low in ("true", "1", "yes", "y"):
        return True
    if low in ("false", "0", "no", "n", ""):
        return False
    raise argparse.ArgumentTypeError(f"Expected boolean value, got {val!r}")


def _safe_repo_file(repo_root: Path, rel: str, expected_root: Path) -> Path:
    if not rel or rel.startswith("/") or "\\" in rel or ".." in Path(rel).parts:
        sys.exit(f"Unsafe relative path: {rel!r}")
    p = (repo_root / rel).resolve()
    try:
        p.relative_to(expected_root.resolve())
    except ValueError:
        sys.exit(f"Path must reside inside {expected_root}: {rel!r}")
    return p


def _update_problem_yaml_status(yaml_path: Path, new_status: str) -> None:
    if not yaml_path.is_file():
        return
    lines = yaml_path.read_text(encoding="utf-8").splitlines()
    out: list[str] = []
    replaced = False
    for ln in lines:
        if not replaced and re.match(r"^status\s*:", ln):
            out.append(f"status: {new_status}")
            replaced = True
        else:
            out.append(ln)
    if not replaced:
        out.append(f"status: {new_status}")
    yaml_path.write_text("\n".join(out) + "\n", encoding="utf-8")


def _recompute_stats_and_taxonomy(
    index: list[dict],
    taxonomy: list[dict],
    old_stats: dict,
    solved_proofs: list[dict] | None = None,
) -> tuple[dict, list[dict]]:
    field_to_prefix = {f["key"]: f["prefix"] for a in taxonomy for f in a.get("fields", [])}
    status_counts = Counter(r["status"] for r in index)
    lifecycle_counts = Counter(r["st"] for r in index if r.get("st"))
    lean_counts = Counter(r["lean"] for r in index if r.get("lean"))
    gap_counts = Counter(r["g"] for r in index if r.get("g"))
    subfield_counts: dict[str, dict[str, int]] = {
        fk: {"total": 0, "open": 0, "partial": 0, "solved": 0, "known": 0, "leanStated": 0}
        for fk in field_to_prefix
    }
    for r in index:
        fk = r["field"]
        sb = subfield_counts.setdefault(
            fk, {"total": 0, "open": 0, "partial": 0, "solved": 0, "known": 0, "leanStated": 0}
        )
        sb["total"] += 1
        if r["status"] in ("open", "partial", "solved", "known"):
            sb[r["status"]] += 1
        if r.get("lean") != "unstated":
            sb["leanStated"] += 1

    new_stats = dict(old_stats)
    new_stats["problems"] = len(index)
    new_stats["openProblems"] = sum(
        1 for r in index if r["status"] in ("open", "partial", "claimed")
    )
    new_stats["status"] = {
        k: status_counts.get(k, 0)
        for k in ["open", "partial", "solved", "known", "refuted", "retired", "claimed"]
    }
    lc_order = ["stated", "unstated", "partly-settled", "proved", "disproved", "tight", "bracketed"]
    new_stats["lifecycle"] = {
        k: lifecycle_counts[k] for k in lc_order if lifecycle_counts.get(k, 0) > 0
    }
    lean_order = ["stated", "unstated", "certificate", "verified-results", "partial-lean", "proved"]
    new_stats["lean"] = {
        k: lean_counts[k] for k in lean_order if lean_counts.get(k, 0) > 0
    }
    gap_order = ["unrecorded", "gap", "missing-upper", "missing-lower", "tight"]
    new_stats["gap"] = {k: gap_counts.get(k, 0) for k in gap_order}
    new_stats["stated"] = int(old_stats.get("stated", 0))
    new_stats["verified"] = (
        lean_counts.get("verified-results", 0)
        + lean_counts.get("proved", 0)
        + lean_counts.get("partial-lean", 0)
    )
    if solved_proofs is not None:
        new_stats["progressHere"] = len(
            {x["problem"] for x in solved_proofs if isinstance(x, dict) and x.get("problem")}
        )
    new_stats["subfieldBreakdown"] = dict(sorted(subfield_counts.items()))

    for area in taxonomy:
        for fld in area.get("fields", []):
            sb = subfield_counts[fld["key"]]
            for metric in ("total", "open", "partial", "solved", "known", "leanStated"):
                fld[metric] = sb[metric]

    return new_stats, taxonomy


def _sanitize_meta(val: str, max_len: int = 200) -> str:
    s = re.sub(r"[\x00-\x1f\x7f\r\n]+", " ", str(val or ""))
    s = re.sub(r"\s+", " ", s).strip()
    if len(s) > max_len:
        s = s[:max_len].rstrip()
    return s


def _apply_urls(entry: dict, comp_url: str) -> None:
    if comp_url:
        entry["comparatorUrl"] = comp_url


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Idempotently register a cloud-verified solution/refutation in site/data."
    )
    ap.add_argument("--problem", required=True, help="Target problem ID (e.g., CS-C-PRIV-0073)")
    ap.add_argument("--track", default="whole", help="Track name (whole, upper, lower, regime-<key>, ...)")
    ap.add_argument("--file", default="", help="Repo-relative proof file under proofs/")
    ap.add_argument("--handle", required=True, help="Solver GitHub login")
    ap.add_argument("--agent", default="", help="Optional disclosed AI/agent harness")
    ap.add_argument("--model", default="", help="Optional disclosed AI/prover model(s)")
    ap.add_argument("--commit", default="", help="Optional commit SHA")
    ap.add_argument(
        "--date",
        default=datetime.now(timezone.utc).strftime("%Y-%m-%d"),
        help="Accepted date (YYYY-MM-DD, default today UTC)",
    )
    ap.add_argument("--comparator-url", default="", help="Trusted Actions Comparator run URL")
    ap.add_argument(
        "--disproof",
        nargs="?",
        const="true",
        default="false",
        type=_parse_bool,
        help="Mark entry as a refutation / counterexample (flag or true/false)",
    )
    ap.add_argument(
        "--partial-status",
        nargs="?",
        const="true",
        default="false",
        type=_parse_bool,
        help="Keep problem status as 'partial' even for track 'whole'",
    )
    ap.add_argument(
        "--repo-root",
        default=str(Path(__file__).resolve().parent.parent),
        help="Repository root directory",
    )
    ap.add_argument("--dry-run", action="store_true", help="Preview changes without modifying files")
    args = ap.parse_args()

    repo_root = Path(args.repo_root).resolve()
    problems_dir = repo_root / "problems"
    proofs_dir = repo_root / "proofs"
    data_dir = repo_root / "site" / "data"
    p_dir = data_dir / "p"

    pid = args.problem.strip()
    track = args.track.strip()
    handle = args.handle.strip()
    agent = _sanitize_meta(args.agent)
    model = _sanitize_meta(args.model)
    commit = args.commit.strip()
    date_str = args.date.strip()
    comp_url = args.comparator_url.strip()
    is_disproof = bool(args.disproof)
    partial_status = bool(args.partial_status)

    if not PROBLEM_ID_RE.match(pid):
        sys.exit(f"Invalid Problem ID: {pid!r}")
    if not TRACK_RE.match(track):
        sys.exit(f"Invalid track: {track!r}")
    if not GITHUB_LOGIN_RE.match(handle):
        sys.exit(f"Invalid solver --handle: {handle!r}")
    if commit and not SHA_RE.match(commit):
        sys.exit(f"Invalid --commit SHA: {commit!r}")
    if not DATE_RE.match(date_str):
        sys.exit(f"Invalid --date (expected YYYY-MM-DD): {date_str!r}")
    if comp_url and not COMPARATOR_URL_RE.match(comp_url):
        sys.exit(f"Invalid --comparator-url: {comp_url!r}")

    proof_file = args.file.strip() or f"proofs/{pid}.{track}.lean"
    pfile_path = _safe_repo_file(repo_root, proof_file, proofs_dir)
    if not args.dry_run and not pfile_path.is_file():
        sys.exit(f"Proof file does not exist on disk: {proof_file}")

    pjson_path = p_dir / f"{pid}.json"
    if not pjson_path.is_file():
        sys.exit(f"Missing problem detail JSON: {pjson_path}")

    index = json.loads((data_dir / "index.json").read_text(encoding="utf-8"))
    stats = json.loads((data_dir / "stats.json").read_text(encoding="utf-8"))
    taxonomy = json.loads((data_dir / "taxonomy.json").read_text(encoding="utf-8"))
    solved = json.loads((data_dir / "solved.json").read_text(encoding="utf-8"))
    prob_json = json.loads(pjson_path.read_text(encoding="utf-8"))

    idx_row = next((r for r in index if r.get("id") == pid), None)
    if idx_row is None:
        sys.exit(f"Problem {pid} not found in site/data/index.json")

    prob_proofs = prob_json.get("proofs")
    if not isinstance(prob_proofs, list):
        prob_proofs = []
        prob_json["proofs"] = prob_proofs

    solved_proofs = solved.get("proofs")
    if not isinstance(solved_proofs, list):
        solved_proofs = []
        solved["proofs"] = solved_proofs

    existing_p = next(
        (i for i, x in enumerate(prob_proofs) if isinstance(x, dict) and x.get("track") == track),
        None,
    )
    existing_s = next(
        (
            i
            for i, x in enumerate(solved_proofs)
            if isinstance(x, dict) and x.get("problem") == pid and x.get("track") == track
        ),
        None,
    )

    author_obj: dict[str, object] = {"handle": handle, "affiliations": []}
    detail_entry: dict[str, object] = {
        "track": track,
        "file": proof_file,
        "kind": "disproof" if is_disproof else "proof",
        "handle": handle,
        "agent": agent,
        "model": model,
        "commit": commit,
        "date": date_str,
        "disproof": is_disproof,
        "authors": [author_obj],
    }
    _apply_urls(detail_entry, comp_url)

    solved_entry: dict[str, object] = {
        "problem": pid,
        "track": track,
        "file": proof_file,
        "kind": "disproof" if is_disproof else "proof",
        "handle": handle,
        "agent": agent,
        "model": model,
        "commit": commit,
        "date": date_str,
        "disproof": is_disproof,
        "authors": [author_obj],
    }
    _apply_urls(solved_entry, comp_url)

    prev_p_agent = ""
    prev_p_model = ""
    if existing_p is not None:
        prev = prob_proofs[existing_p]
        prev_p_agent = str(prev.get("agent") or "")
        prev_p_model = str(prev.get("model") or "")
        for preserve_key in ("preprint", "comparatorUrl", "agent", "model", "authors"):
            if preserve_key in prev and (
                not detail_entry.get(preserve_key)
                or (preserve_key == "authors" and isinstance(prev[preserve_key], list) and prev[preserve_key])
            ):
                detail_entry[preserve_key] = prev[preserve_key]
        if comp_url:
            detail_entry["comparatorUrl"] = comp_url
        if not commit and prev.get("commit"):
            detail_entry["commit"] = prev["commit"]
        prob_proofs[existing_p] = detail_entry
    else:
        prob_proofs.append(detail_entry)

    prev_s_agent = ""
    prev_s_model = ""
    if existing_s is not None:
        prev_s = solved_proofs[existing_s]
        prev_s_agent = str(prev_s.get("agent") or "")
        prev_s_model = str(prev_s.get("model") or "")
        for preserve_key in ("preprint", "comparatorUrl", "agent", "model", "authors"):
            if preserve_key in prev_s and (
                not solved_entry.get(preserve_key)
                or (preserve_key == "authors" and isinstance(prev_s[preserve_key], list) and prev_s[preserve_key])
            ):
                solved_entry[preserve_key] = prev_s[preserve_key]
        if comp_url:
            solved_entry["comparatorUrl"] = comp_url
        if not commit and prev_s.get("commit"):
            solved_entry["commit"] = prev_s["commit"]
        solved_proofs[existing_s] = solved_entry
    else:
        solved_proofs.insert(0, solved_entry)

    regimes = prob_json.get("regimes")
    is_regime = track.startswith("regime-")
    regime_key = track[len("regime-") :] if is_regime else ""
    if isinstance(regimes, list) and is_regime:
        for r in regimes:
            if isinstance(r, dict) and str(r.get("key") or "") == regime_key:
                r["state"] = "disproved" if is_disproof else "proved"

    all_regimes_done = (
        isinstance(regimes, list)
        and bool(regimes)
        and all(isinstance(r, dict) and r.get("state") in ("proved", "disproved") for r in regimes)
    )
    full_settlement = (track == "whole" and not partial_status) or all_regimes_done

    cur_status = str(prob_json.get("status") or idx_row.get("status") or "open")
    if full_settlement:
        new_status = "refuted" if is_disproof else "solved"
        new_lean = "proved"
        new_lc = "disproved" if is_disproof else "proved"
    else:
        new_status = cur_status if cur_status in ("solved", "refuted") else "partial"
        new_lean = str(prob_json.get("lean") or "stated")
        if new_lean != "proved":
            new_lean = "partial-lean"
        new_lc = str((prob_json.get("lifecycle") or {}).get("state") or "stated")
        if new_lc not in ("proved", "disproved", "tight"):
            new_lc = "partly-settled"

    already_exact = (
        existing_p is not None
        and existing_s is not None
        and str(detail_entry.get("agent") or "") == prev_p_agent
        and str(detail_entry.get("model") or "") == prev_p_model
        and str(solved_entry.get("agent") or "") == prev_s_agent
        and str(solved_entry.get("model") or "") == prev_s_model
        and prob_json.get("status") == new_status
        and prob_json.get("lean") == new_lean
        and idx_row.get("status") == new_status
        and idx_row.get("lean") == new_lean
        and idx_row.get("st") == new_lc
    )

    prob_json["status"] = new_status
    prob_json["lean"] = new_lean
    lc = prob_json.get("lifecycle")
    if not isinstance(lc, dict):
        lc = {"state": new_lc, "curated": cur_status}
    lc["state"] = new_lc
    prob_json["lifecycle"] = lc

    idx_row["status"] = new_status
    idx_row["lean"] = new_lean
    idx_row["st"] = new_lc
    if isinstance(regimes, list) and regimes:
        done_cnt = sum(
            1 for r in regimes if isinstance(r, dict) and r.get("state") in ("proved", "disproved")
        )
        idx_row["rg"] = [done_cnt, len(regimes)]

    new_stats, new_taxonomy = _recompute_stats_and_taxonomy(
        index, taxonomy, stats, solved_proofs=solved_proofs
    )

    if args.dry_run:
        print(
            json.dumps(
                {
                    "dry_run": True,
                    "problem": pid,
                    "track": track,
                    "file": proof_file,
                    "already_exact": already_exact,
                    "new_status": new_status,
                    "new_lean": new_lean,
                    "new_lifecycle": new_lc,
                    "total_proofs": len(solved_proofs),
                },
                indent=2,
                ensure_ascii=False,
            )
        )
        return 0

    pjson_path.write_text(json.dumps(prob_json, ensure_ascii=False), encoding="utf-8")
    (data_dir / "solved.json").write_text(
        json.dumps(solved, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    (data_dir / "index.json").write_text(json.dumps(index, ensure_ascii=False), encoding="utf-8")
    (data_dir / "stats.json").write_text(
        json.dumps(new_stats, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    (data_dir / "taxonomy.json").write_text(
        json.dumps(new_taxonomy, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )

    prob_yaml_path = problems_dir / pid / "problem.yaml"
    if prob_yaml_path.is_file():
        _update_problem_yaml_status(prob_yaml_path, new_status)

    tag = "ALREADY_PROMOTED" if already_exact else "PROMOTED_PROOF"
    print(f"{tag}={pid} TRACK={track} STATUS={new_status} LEAN={new_lean} PROOFS_COUNT={len(solved_proofs)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

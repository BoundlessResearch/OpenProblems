#!/usr/bin/env python3
"""Boundless Research CLI for browsing open problems, logging non-locking attempts, and proposing new problems."""

from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "site" / "data"
API_DIR = REPO_ROOT / "site" / "api"
PROPOSALS_DIR = REPO_ROOT / "proposals"
FORMALIZATIONS_DIR = REPO_ROOT / "formalizations"

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b"
)
SLUG_RE = re.compile(r"^[a-z0-9](?:[a-z0-9-]{0,62}[a-z0-9])?$")
PROBLEM_ID_RE = re.compile(r"^[A-Z][A-Z0-9]*-[A-Z0-9]+-[A-Z0-9]+-[0-9]{4,}$")


def run_gh(args: list[str]) -> str:
    res = subprocess.run(["gh", *args], check=True, text=True, capture_output=True)
    return res.stdout.strip()


def slugify(text: str) -> str:
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    if len(s) > 64:
        s = s[:64].rstrip("-")
    return s


def _read_json_safe(path: Path, default: object) -> object:
    if not path.is_file():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def _load_sponsored_map() -> dict[str, dict]:
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    sponsors_raw = _read_json_safe(DATA_DIR / "sponsors.json", [])
    bounties_raw = _read_json_safe(DATA_DIR / "bounties.json", [])

    sponsor_by_key: dict[str, dict] = {}
    if isinstance(sponsors_raw, list):
        for sp in sponsors_raw:
            if isinstance(sp, dict) and sp.get("key"):
                sponsor_by_key[str(sp["key"])] = sp

    sponsored: dict[str, dict] = {}

    def _entry(pid: str) -> dict:
        return sponsored.setdefault(pid, {"sponsors": [], "bounties": [], "_keys": set()})

    def _add_sponsor(pid: str, sp_obj: dict) -> None:
        ent = _entry(pid)
        key = str(sp_obj.get("key") or sp_obj.get("name") or "").strip()
        if key and key not in ent["_keys"]:
            ent["_keys"].add(key)
            ent["sponsors"].append(
                {k: v for k, v in sp_obj.items() if k in ("key", "name", "kind", "url", "about")}
            )

    if isinstance(sponsors_raw, list):
        for sp in sponsors_raw:
            if not isinstance(sp, dict):
                continue
            for raw_pid in (sp.get("problems") or []):
                pid = str(raw_pid).strip()
                if pid:
                    _add_sponsor(pid, sp)

    if isinstance(bounties_raw, list):
        for b in bounties_raw:
            if not isinstance(b, dict) or b.get("status") != "active":
                continue
            exp = str(b.get("expires") or "").strip()
            if re.match(r"^\d{4}-\d{2}-\d{2}$", exp) and exp < today:
                continue
            pid = str(b.get("problem") or "").strip()
            if not pid:
                continue
            _entry(pid)["bounties"].append(b)
            sp_key = str(b.get("sponsor") or "").strip()
            if sp_key in sponsor_by_key:
                _add_sponsor(pid, sponsor_by_key[sp_key])
            elif sp_key or b.get("sponsorName"):
                _add_sponsor(
                    pid,
                    {"key": sp_key, "name": str(b.get("sponsorName") or sp_key)},
                )

    result: dict[str, dict] = {}
    for pid, ent in sponsored.items():
        result[pid] = {"sponsors": ent["sponsors"], "bounties": ent["bounties"]}
    return result


def _weighted_pick(pool: list[dict], by_problem: dict[str, dict[str, int]], rng: random.Random) -> dict:
    weights: list[float] = []
    for r in pool:
        counts = by_problem.get(r["id"], {})
        d1 = max(0, int(counts.get("d1", 0)))
        try:
            imp = max(1.0, float(r.get("im") or 1.0))
        except (TypeError, ValueError):
            imp = 1.0
        weights.append(imp / (1.0 + d1))
    return rng.choices(pool, weights=weights, k=1)[0]


def cmd_next(args: argparse.Namespace) -> None:
    index = json.loads((DATA_DIR / "index.json").read_text(encoding="utf-8"))
    live_path = API_DIR / "live.json"
    by_problem: dict[str, dict[str, int]] = {}
    if live_path.is_file():
        live = json.loads(live_path.read_text(encoding="utf-8"))
        by_problem = live.get("byProblem", {}) if isinstance(live.get("byProblem"), dict) else {}

    matching: list[dict] = []
    for row in index:
        if row.get("status") != "open":
            continue
        if args.field and row.get("field") != args.field:
            continue
        if args.kind == "prove" and row.get("lean") != "stated":
            continue
        if args.kind == "formalize" and row.get("lean") != "unstated":
            continue
        matching.append(row)

    if not matching:
        sys.exit("No matching open problem found.")

    sponsored_map = _load_sponsored_map()
    sponsored_pool = [
        r for r in matching if (r["id"] in sponsored_map or r.get("bty") or r.get("sponsors") or r.get("sp"))
    ]
    regular_pool = [
        r for r in matching if not (r["id"] in sponsored_map or r.get("bty") or r.get("sponsors") or r.get("sp"))
    ]

    if args.sponsor_prob is not None and not (0.0 <= args.sponsor_prob <= 1.0):
        sys.exit(f"Invalid --sponsor-prob {args.sponsor_prob!r}; must be in [0.0, 1.0].")

    rng = random.Random(args.seed) if args.seed is not None else random.SystemRandom()

    if args.sponsored_only:
        if not sponsored_pool:
            sys.exit("No matching active sponsored open problem found.")
        chosen_pool = sponsored_pool
        selection_mode = "sponsored_only"
        p_sponsor = 1.0
    elif sponsored_pool and regular_pool:
        p_sponsor = (
            args.sponsor_prob
            if args.sponsor_prob is not None
            else min(0.50, 0.20 * len(sponsored_pool))
        )
        if rng.random() < p_sponsor:
            chosen_pool = sponsored_pool
            selection_mode = "sponsored_priority"
        else:
            chosen_pool = regular_pool
            selection_mode = "general_catalogue"
    elif sponsored_pool:
        chosen_pool = sponsored_pool
        selection_mode = "sponsored_priority"
        p_sponsor = 1.0
    else:
        chosen_pool = regular_pool
        selection_mode = "general_catalogue"
        p_sponsor = 0.0

    row = _weighted_pick(chosen_pool, by_problem, rng)
    counts = by_problem.get(row["id"], {})
    out = dict(row)
    sp_info = sponsored_map.get(row["id"])
    is_sponsored = bool(sp_info or row.get("bty") or row.get("sponsors") or row.get("sp"))
    out["attempts_1d"] = int(counts.get("d1", 0))
    out["attempts_30d"] = int(counts.get("d30", 0))
    out["sponsored"] = is_sponsored
    out["selection_mode"] = selection_mode
    out["sponsor_priority_prob"] = round(float(p_sponsor), 4)
    out["sponsored_pool_size"] = len(sponsored_pool)
    if is_sponsored:
        out["sponsors"] = (sp_info["sponsors"] if sp_info else None) or row.get("sponsors") or ([] if not row.get("sp") else [row.get("sp")])
        out["bounties"] = (sp_info["bounties"] if sp_info else None) or ([] if not row.get("bty") else [row.get("bty")])
    print(json.dumps(out, ensure_ascii=False, indent=2))
    brief = REPO_ROOT / "site" / "brief" / f"{row['id']}.txt"
    if brief.is_file():
        print(f"\nBrief file: {brief}")


def cmd_attempt(args: argparse.Namespace) -> None:
    index = json.loads((DATA_DIR / "index.json").read_text(encoding="utf-8"))
    valid_ids = {r["id"] for r in index}
    if args.problem not in valid_ids:
        sys.exit(f"Unknown problem ID in site/data/index.json: {args.problem}")
    body = "\n".join(
        [
            f"problem: {args.problem}",
            f"agent: {args.agent}",
            f"model: {args.model}",
            f"kind: {args.kind}",
            f"track: {args.track}",
            "",
            "Non-exclusive attempt logged via tools/br_github.py (contributes to 24h/30d counts without locking).",
        ]
    )
    out = run_gh(
        [
            "issue",
            "create",
            "--title",
            f"[attempt] {args.problem}",
            "--body",
            body,
            "--label",
            "br:attempt",
        ]
    )
    print(out)


def cmd_note(args: argparse.Namespace) -> None:
    prefixes = ("PLAN:", "TAKING:", "DONE:", "DEAD END:")
    if not args.body.startswith(prefixes):
        sys.exit(f"Note body must start with one of {prefixes}")
    out = run_gh(["issue", "comment", str(args.issue), "--body", args.body])
    print(out)


def cmd_close(args: argparse.Namespace) -> None:
    run_gh(["issue", "comment", str(args.issue), "--body", f"RELEASE: {args.reason}"])
    run_gh(["issue", "close", str(args.issue)])
    print(f"Closed issue #{args.issue}")


def cmd_propose(args: argparse.Namespace) -> None:
    tax = json.loads((DATA_DIR / "taxonomy.json").read_text(encoding="utf-8"))
    valid_fields = {f["key"] for area in tax for f in area.get("fields", [])}
    if args.field not in valid_fields:
        sys.exit(f"Unknown field slug: {args.field}")

    slug = (args.slug or slugify(args.title)).strip().lower()
    if not SLUG_RE.match(slug):
        sys.exit(f"Invalid proposal slug {slug!r}; pass --slug with lowercase ASCII letters/digits/hyphens (len 2..64).")

    pdir = PROPOSALS_DIR / slug
    if pdir.exists():
        sys.exit(f"Proposal directory already exists: {pdir}")
    pdir.mkdir(parents=True, exist_ok=False)

    origin = getattr(args, "origin", "literature") or "literature"
    title_yaml = json.dumps(args.title, ensure_ascii=False)
    yaml_lines = [
        f"title: {title_yaml}",
        f"field: {args.field}",
        "status: open",
        f"origin: {origin}",
    ]
    if origin == "original":
        yaml_lines.extend(
            [
                "# Optional: add related background papers/links below.",
                "sources: []",
                "# Optional reviewer-calibrated estimates (1.0..5.0):",
                "# difficulty: 3.5",
                "# impact: 3.5",
            ]
        )
        readme_text = (
            f"# {args.title}\n\n"
            "## Question\n\n"
            "State the precise, self-contained open question or conjecture cleanly.\n\n"
            "## Known\n\n"
            "Explain motivation, known special cases or partial bounds, why the question is non-trivial and impactful, and checks that it is not already solved.\n\n"
            "## Sources\n\n"
            "- Original problem (no prior open-problem source; add related background references if any).\n"
        )
    else:
        yaml_lines.extend(
            [
                "sources:",
                '  - title: "Primary source paper/list"',
                '    url: https://arxiv.org/abs/REPLACE_WITH_ARXIV_ID',
            ]
        )
        readme_text = (
            f"# {args.title}\n\n"
            "## Question\n\n"
            "State the precise open question or conjecture and verify the primary source formulation.\n\n"
            "## Known\n\n"
            "Summarize known bounds, partial results, and recent literature checks.\n\n"
            "## Sources\n\n"
            "- Primary source: [Title](https://arxiv.org/abs/REPLACE_WITH_ARXIV_ID)\n"
        )
    yaml_lines.extend(
        [
            "# Optional Lean 4 formal statement (maintainer-compiled before promotion):",
            "# formal:",
            f"#   file: proposals/{slug}/Statement.lean",
            "#   decl: Boundless.Proposals.Goal",
        ]
    )
    (pdir / "proposal.yaml").write_text("\n".join(yaml_lines) + "\n", encoding="utf-8")
    (pdir / "README.md").write_text(readme_text, encoding="utf-8")
    print(f"Scaffolded {origin} proposal at {pdir}")
    print("Next steps:")
    print(f"  1. Fill in {pdir / 'proposal.yaml'} and {pdir / 'README.md'} cleanly")
    print(f"  2. Validate: python3 tools/validate_problem.py --proposals proposals/{slug}")
    print("  3. Open a pull request touching only proposals/" + slug + "/ for maintainer review.")


def cmd_formalize(args: argparse.Namespace) -> None:
    pid = args.problem.strip()
    if not PROBLEM_ID_RE.match(pid):
        sys.exit(f"Invalid problem ID format: {pid!r}")
    index = json.loads((DATA_DIR / "index.json").read_text(encoding="utf-8"))
    row = next((r for r in index if r.get("id") == pid), None)
    if row is None:
        sys.exit(f"Unknown problem ID in site/data/index.json: {pid}")
    if row.get("lean") != "unstated":
        sys.exit(f"Problem {pid} already has Lean status {row.get('lean')!r} (expected 'unstated').")

    fdir = FORMALIZATIONS_DIR / pid
    if fdir.exists():
        sys.exit(f"Formalization directory already exists: {fdir}")

    ns = f"Boundless.Curated.{pid.replace('-', '_')}"
    decl = (args.decl or f"{ns}.OpenProblem").strip()
    author = (args.author or "your-github-handle").strip() or "your-github-handle"
    title = str(row.get("title") or pid).strip()

    fdir.mkdir(parents=True, exist_ok=False)
    yaml_lines = [
        f"problem: {pid}",
        f"file: formalizations/{pid}/Statement.lean",
        f"decl: {decl}",
        "authors:",
        f"  - {json.dumps(author, ensure_ascii=False)}",
        "notes: |-",
        "  REPLACE_WITH_FAITHFUL_NOTES explaining how types, quantifiers, and model assumptions match the primary source.",
    ]
    (fdir / "formalization.yaml").write_text("\n".join(yaml_lines) + "\n", encoding="utf-8")

    decl_leaf = decl.split(".")[-1]
    lean_lines = [
        "/-!",
        f"Open Problem {pid}:",
        title,
        "",
        "Faithful Lean 4 v4.36.0 formalization of the problem statement.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "/-- REPLACE_WITH_EXACT_STATEMENT: replace `True` with the exact mathematical statement before submitting. -/",
        f"def {decl_leaf} : Prop := True",
        "",
        f"end {ns}",
        "",
    ]
    (fdir / "Statement.lean").write_text("\n".join(lean_lines), encoding="utf-8")

    print(f"Scaffolded formalization at {fdir}")
    print("Next steps:")
    print(f"  1. Write the faithful Lean 4 (v4.36.0) statement in {fdir / 'Statement.lean'} and explain conventions in {fdir / 'formalization.yaml'}")
    print(f"  2. Check compilation: python3 tools/br_github.py check formalizations/{pid}/Statement.lean")
    print(f"  3. Validate bundle:   python3 tools/validate_problem.py --formalizations formalizations/{pid}")
    print(f"  4. Open a pull request touching only formalizations/{pid}/ for maintainer review.")


def cmd_check(args: argparse.Namespace) -> None:
    lean_path = Path(args.file)
    if not lean_path.is_file():
        sys.exit(f"File not found: {lean_path}")
    text = lean_path.read_text(encoding="utf-8")
    bad = FORBIDDEN_RE.findall(text)
    if bad:
        sys.exit(f"Forbidden keywords found in {lean_path}: {sorted(set(bad))}")
    res = subprocess.run(["lake", "env", "lean", str(lean_path)], cwd=REPO_ROOT)
    sys.exit(res.returncode)


def main() -> None:
    ap = argparse.ArgumentParser(description="Boundless Research CLI")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_next = sub.add_parser("next", help="Pick an open problem (no locking; probabilistically prioritizes sponsored problems)")
    p_next.add_argument("--kind", choices=["prove", "formalize", "record", "any"], default="any")
    p_next.add_argument("--field", default="")
    p_next.add_argument(
        "--sponsor-prob",
        type=float,
        default=None,
        help="Override probability in [0.0, 1.0] for sampling active sponsored problems (default: min(0.50, 0.20 * k))",
    )
    p_next.add_argument(
        "--sponsored-only",
        action="store_true",
        help="Select only from matching active sponsored open problems",
    )
    p_next.add_argument(
        "--seed",
        type=int,
        default=None,
        help="Optional RNG seed for deterministic selection",
    )
    p_next.set_defaults(func=cmd_next)

    for cmd_name in ("attempt", "claim"):
        p_att = sub.add_parser(cmd_name, help="Log a non-locking attempt via GitHub Issue (counts 24h/30d)")
        p_att.add_argument("problem")
        p_att.add_argument("--handle", default="", help="Deprecated; GitHub login is read from issue author")
        p_att.add_argument("--agent", default="cli")
        p_att.add_argument("--model", default="")
        p_att.add_argument("--kind", default="prove")
        p_att.add_argument("--track", default="whole")
        p_att.set_defaults(func=cmd_attempt)

    p_note = sub.add_parser("note", help="Post PLAN/TAKING/DONE/DEAD END note")
    p_note.add_argument("issue", type=int)
    p_note.add_argument("--body", required=True)
    p_note.set_defaults(func=cmd_note)

    for rel_cmd in ("close", "release"):
        p_rel = sub.add_parser(rel_cmd, help="Close an attempt issue cleanly")
        p_rel.add_argument("issue", type=int)
        p_rel.add_argument("--reason", default="done")
        p_rel.set_defaults(func=cmd_close)

    p_prop = sub.add_parser("propose", help="Scaffold a collision-free proposal under proposals/<slug>/")
    p_prop.add_argument("--field", required=True)
    p_prop.add_argument("--title", required=True)
    p_prop.add_argument("--slug", default="", help="Optional URL-safe slug (lowercase letters, digits, hyphens)")
    p_prop.add_argument(
        "--origin",
        choices=["literature", "original"],
        default="literature",
        help="Proposal track: 'literature' (published open problem) or 'original' (original conjecture/extension)",
    )
    p_prop.set_defaults(func=cmd_propose)

    p_form = sub.add_parser("formalize", help="Scaffold a Lean 4 formalization under formalizations/<PROBLEM-ID>/")
    p_form.add_argument("problem", help="Existing unstated problem ID (e.g., MATH-CO-COMB-0171)")
    p_form.add_argument("--author", default="your-github-handle", help="GitHub handle of author")
    p_form.add_argument("--decl", default="", help="Optional fully qualified declaration name")
    p_form.set_defaults(func=cmd_formalize)

    p_chk = sub.add_parser("check", help="Check a proof/statement Lean file")
    p_chk.add_argument("file")
    p_chk.set_defaults(func=cmd_check)

    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()

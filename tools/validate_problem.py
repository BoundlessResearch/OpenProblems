#!/usr/bin/env python3
"""Validate Boundless Research problem bundles (`problems/<ID>/`) and staged proposals (`proposals/<slug>/`)."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

try:
    import yaml  # type: ignore
except ImportError:  # pragma: no cover - stdlib fallback for bare CI runners
    yaml = None


REPO_ROOT = Path(__file__).resolve().parent.parent
PROBLEMS_DIR = REPO_ROOT / "problems"
PROPOSALS_DIR = REPO_ROOT / "proposals"
FORMALIZATIONS_DIR = REPO_ROOT / "formalizations"
TAXONOMY_PATH = REPO_ROOT / "site" / "data" / "taxonomy.json"
INDEX_PATH = REPO_ROOT / "site" / "data" / "index.json"

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b"
)
FORBIDDEN_FORMALIZATION_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b"
)
SLUG_RE = re.compile(r"^[a-z0-9](?:[a-z0-9-]{0,62}[a-z0-9])?$")
PROBLEM_ID_RE = re.compile(r"^[A-Z][A-Z0-9]*-[A-Z0-9]+-[A-Z0-9]+-[0-9]{4,}$")
DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
REQUIRED_MD_SECTIONS = ("## Question", "## Known", "## Sources")
PLACEHOLDER_URL_FRAGMENTS = ("0000.00000", "REPLACE_WITH_ARXIV_ID", "example.com")
VALID_ORIGINS = {"literature", "original"}


def _unquote(s: str) -> str:
    s = s.strip()
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        try:
            return str(json.loads(s))
        except Exception:
            return s[1:-1]
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    return re.split(r"\s+#", s, maxsplit=1)[0].strip()


def _parse_flow_dict(s: str) -> dict[str, str]:
    inner = s[1:-1].strip()
    obj: dict[str, str] = {}
    if not inner:
        return obj
    # Split on top-level commas outside quotes
    parts: list[str] = []
    cur: list[str] = []
    q: str | None = None
    esc = False
    for ch in inner:
        if esc:
            cur.append(ch)
            esc = False
            continue
        if ch == "\\" and q == '"':
            cur.append(ch)
            esc = True
            continue
        if ch in ('"', "'"):
            if q is None:
                q = ch
            elif q == ch:
                q = None
            cur.append(ch)
            continue
        if ch == "," and q is None:
            parts.append("".join(cur).strip())
            cur = []
            continue
        cur.append(ch)
    if cur:
        parts.append("".join(cur).strip())
    for p in parts:
        if ":" in p:
            k, v = p.split(":", 1)
            obj[k.strip()] = _unquote(v)
    return obj


def _fallback_parse_yaml(text: str) -> dict:
    """Fallback parser supporting flat/1-level-nested YAML, block strings `|-`, folded scalars, and flow/block lists."""
    data: dict[str, object] = {}
    cur_section: str | None = None
    cur_list: list[object] | None = None
    list_dict_indent: int = 2
    last_list_key: str | None = None
    last_scalar_key: str | None = None
    block_key: str | None = None
    block_lines: list[str] = []
    list_keys = ("sources", "bounds", "certificates", "authors", "tags")
    kv_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_-]*):(?:\s+(.*)|\s*)$")

    def flush_block() -> None:
        nonlocal block_key, block_lines
        if block_key is not None:
            data[block_key] = "\n".join(block_lines).strip()
            block_key = None
            block_lines = []

    for raw in text.splitlines():
        if block_key is not None:
            if raw.strip() == "" or (len(raw) - len(raw.lstrip(" "))) >= 2:
                block_lines.append(raw[4:] if raw.startswith("    ") else raw.lstrip())
                continue
            flush_block()

        if not raw.strip() or raw.lstrip().startswith("#"):
            continue
        indent = len(raw) - len(raw.lstrip(" "))
        s = raw.strip()

        if indent == 0 and not s.startswith("- ") and ":" in s:
            k, v = s.split(":", 1)
            k, v_raw = k.strip(), v.strip()
            cur_section, cur_list, last_list_key, last_scalar_key = None, None, None, None
            if v_raw in ("|-", "|"):
                block_key = k
                block_lines = []
            elif v_raw == "[]":
                data[k] = []
            elif v_raw.startswith("[") and v_raw.endswith("]") and "{" not in v_raw:
                data[k] = [_unquote(x) for x in v_raw[1:-1].split(",") if x.strip()]
            elif v_raw == "":
                if k in list_keys:
                    cur_list = []
                    data[k] = cur_list
                else:
                    sub: dict[str, str] = {}
                    data[k] = sub
                    cur_section = k
            else:
                data[k] = _unquote(v_raw)
                last_scalar_key = k
        elif cur_list is not None:
            if s.startswith("- "):
                item_s = s[2:].strip()
                list_dict_indent = indent + 2
                last_list_key = None
                if item_s.startswith("{") and item_s.endswith("}"):
                    cur_list.append(_parse_flow_dict(item_s))
                    continue
                m_kv = kv_re.match(item_s)
                if not m_kv:
                    cur_list.append(_unquote(item_s))
                    continue
                cur_list.append({})
                ik, iv = m_kv.group(1), (m_kv.group(2) or "").strip()
                cur_list[-1][ik] = _unquote(iv)
                last_list_key = ik
                continue
            if cur_list and isinstance(cur_list[-1], dict):
                m_kv = kv_re.match(s)
                if indent <= list_dict_indent and m_kv:
                    ik, iv = m_kv.group(1), (m_kv.group(2) or "").strip()
                    cur_list[-1][ik] = _unquote(iv)
                    last_list_key = ik
                elif last_list_key is not None:
                    prev = str(cur_list[-1].get(last_list_key, ""))
                    cur_list[-1][last_list_key] = _unquote((prev + " " + s).strip())
        elif indent > 0 and cur_section and ":" in s:
            k, v = s.split(":", 1)
            sub_d = data[cur_section]
            if isinstance(sub_d, dict):
                sub_d[k.strip()] = _unquote(v)
        elif indent > 0 and last_scalar_key is not None:
            prev = str(data.get(last_scalar_key, ""))
            data[last_scalar_key] = _unquote((prev + " " + s).strip())
    flush_block()
    return data


def load_yaml(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    if yaml is not None:
        obj = yaml.safe_load(text)
        return obj if isinstance(obj, dict) else {}
    return _fallback_parse_yaml(text)


def load_valid_fields() -> set[str]:
    tax = json.loads(TAXONOMY_PATH.read_text(encoding="utf-8"))
    return {f["key"] for area in tax for f in area.get("fields", [])}


def load_index_rows() -> list[dict]:
    if not INDEX_PATH.is_file():
        return []
    return json.loads(INDEX_PATH.read_text(encoding="utf-8"))


def _check_balanced_math(md_text: str, label: str, errors: list[str]) -> None:
    if "\x00" in md_text:
        errors.append(f"{label}: contains NUL byte")
    if md_text.count("$$") % 2 != 0:
        errors.append(f"{label}: unbalanced $$ display math delimiters")
    single = len(re.findall(r"(?<!\\)\$", md_text.replace("$$", "")))
    if single % 2 != 0:
        errors.append(f"{label}: unbalanced $ inline math delimiters")


def _validate_formal_dict(
    formal: object, label: str, errors: list[str], allow_relative_dir: Path | None = None
) -> None:
    if not isinstance(formal, dict):
        return
    rel_lean = str(formal.get("file", "")).strip()
    decl = str(formal.get("decl", "")).strip()
    if not rel_lean or not decl:
        errors.append(f"{label}: formal block must define both file and decl")
        return

    repo_root_resolved = REPO_ROOT.resolve()
    cand = Path(rel_lean)
    if cand.is_absolute():
        errors.append(f"{label}: formal.file must be repo-relative, got {rel_lean!r}")
        return

    lean_path = (REPO_ROOT / cand).resolve()
    if allow_relative_dir is not None and not lean_path.is_file():
        alt = (allow_relative_dir / cand).resolve()
        if alt.is_file():
            lean_path = alt

    try:
        lean_path.relative_to(repo_root_resolved)
    except ValueError:
        errors.append(f"{label}: formal.file escapes repository root: {rel_lean!r}")
        return

    if not lean_path.is_file():
        errors.append(f"{label}: missing formal Lean file {rel_lean}")
        return
    lean_text = lean_path.read_text(encoding="utf-8")
    bad = FORBIDDEN_LEAN_RE.findall(lean_text)
    if bad:
        errors.append(f"{label}: forbidden Lean tokens {sorted(set(bad))} in {rel_lean}")
    leaf = decl.split(".")[-1]
    if leaf not in lean_text:
        errors.append(f"{label}: declaration {decl} not found in {rel_lean}")


def _validate_origin_and_sources(
    ydata: dict, label: str, errors: list[str], *, check_placeholders: bool = False
) -> None:
    origin = str(ydata.get("origin", "")).strip()
    if origin and origin not in VALID_ORIGINS:
        errors.append(f"{label}: invalid origin {origin!r} (must be one of {sorted(VALID_ORIGINS)})")

    sources = ydata.get("sources")
    if origin == "original":
        if sources is None or sources == []:
            return
        if not isinstance(sources, list):
            errors.append(f"{label}: sources must be a list when provided for origin 'original'")
            return
    else:
        if not isinstance(sources, list) or not sources:
            errors.append(f"{label}: sources must be a non-empty list for origin {origin or 'literature'!r}")
            return

    for i, src in enumerate(sources):
        url = str(src.get("url", "")) if isinstance(src, dict) else ""
        if not url.startswith(("https://", "http://")):
            errors.append(f"{label}: sources[{i}].url must start with http(s)://")
        elif check_placeholders and any(frag in url for frag in PLACEHOLDER_URL_FRAGMENTS):
            errors.append(f"{label}: sources[{i}].url contains unresolved placeholder {url!r}")


def _validate_score_field(ydata: dict, key: str, label: str, errors: list[str]) -> None:
    if key not in ydata or ydata.get(key) in (None, ""):
        return
    try:
        val = float(ydata[key])
    except (TypeError, ValueError):
        errors.append(f"{label}: {key} must be a number in [1.0, 5.0], got {ydata[key]!r}")
        return
    if not (1.0 <= val <= 5.0):
        errors.append(f"{label}: {key} must be in [1.0, 5.0], got {val}")


def validate_one(pdir: Path, valid_fields: set[str], errors: list[str]) -> None:
    pid = pdir.name
    yaml_path = pdir / "problem.yaml"
    md_path = pdir / "README.md"
    if not yaml_path.is_file():
        errors.append(f"{pid}: missing problem.yaml")
        return
    if not md_path.is_file():
        errors.append(f"{pid}: missing README.md")
        return

    ydata = load_yaml(yaml_path)
    for req in ("title", "field", "status", "origin"):
        if not ydata.get(req):
            errors.append(f"{pid}: missing required field {req!r} in problem.yaml")

    field = str(ydata.get("field", ""))
    if field not in valid_fields:
        errors.append(f"{pid}: invalid taxonomy field {field!r}")

    _validate_origin_and_sources(ydata, pid, errors, check_placeholders=False)

    md_text = md_path.read_text(encoding="utf-8")
    for sec in REQUIRED_MD_SECTIONS:
        if sec not in md_text:
            errors.append(f"{pid}: missing section {sec!r} in README.md")
    if "file:///" in md_text or "/home/antigravity" in md_text:
        errors.append(f"{pid}: README.md contains forbidden local path/file:// link")
    _check_balanced_math(md_text, pid, errors)

    _validate_formal_dict(ydata.get("formal"), pid, errors)


def validate_proposal_dir(
    pdir: Path, valid_fields: set[str], index_rows: list[dict], errors: list[str]
) -> None:
    slug = pdir.name
    label = f"proposals/{slug}"
    if not SLUG_RE.match(slug):
        errors.append(f"{label}: invalid slug (must match ^[a-z0-9](?:[a-z0-9-]{{0,62}}[a-z0-9])?$)")

    yaml_path = pdir / "proposal.yaml"
    md_path = pdir / "README.md"
    if not yaml_path.is_file():
        errors.append(f"{label}: missing proposal.yaml")
        return
    if not md_path.is_file():
        errors.append(f"{label}: missing README.md")
        return

    ydata = load_yaml(yaml_path)
    for req in ("title", "field", "status", "origin"):
        if not ydata.get(req):
            errors.append(f"{label}: missing required field {req!r} in proposal.yaml")

    field = str(ydata.get("field", ""))
    if field not in valid_fields:
        errors.append(f"{label}: invalid taxonomy field {field!r}")

    status = str(ydata.get("status", ""))
    if status != "open":
        errors.append(f"{label}: proposal status must be 'open', got {status!r}")

    title_norm = str(ydata.get("title", "")).strip().lower()
    if title_norm:
        existing_titles = {str(r.get("title", "")).strip().lower(): r["id"] for r in index_rows}
        if title_norm in existing_titles:
            errors.append(f"{label}: duplicate title already in catalog as {existing_titles[title_norm]}")

    cat_key = str(ydata.get("catalogKey", "")).strip() or f"community-{slug}"
    existing_keys = {str(r.get("key", "")) for r in index_rows if r.get("key")}
    if cat_key in existing_keys:
        errors.append(f"{label}: catalogKey {cat_key!r} collides with existing catalog entry")

    _validate_origin_and_sources(ydata, label, errors, check_placeholders=True)
    _validate_score_field(ydata, "difficulty", label, errors)
    _validate_score_field(ydata, "impact", label, errors)

    md_text = md_path.read_text(encoding="utf-8")
    if not re.search(r"^#\s+\S+", md_text, re.MULTILINE):
        errors.append(f"{label}: README.md must begin with a '# Title' heading")
    for sec in REQUIRED_MD_SECTIONS:
        if sec not in md_text:
            errors.append(f"{label}: missing section {sec!r} in README.md")
    if re.search(r"^\s*TODO\s*$", md_text, re.MULTILINE) or "REPLACE_WITH_ARXIV_ID" in md_text:
        errors.append(f"{label}: README.md contains unfilled scaffold placeholders")
    if "file:///" in md_text or "/home/antigravity" in md_text:
        errors.append(f"{label}: README.md contains forbidden local path/file:// link")
    _check_balanced_math(md_text, label, errors)

    formal_obj = ydata.get("formal")
    _validate_formal_dict(formal_obj, label, errors, allow_relative_dir=pdir)


def validate_formalization_dir(
    fdir: Path, index_rows: list[dict], errors: list[str]
) -> None:
    pid = fdir.name
    label = f"formalizations/{pid}"
    if not PROBLEM_ID_RE.match(pid):
        errors.append(
            f"{label}: directory name must be a valid problem ID (e.g. MATH-CO-COMB-0171)"
        )
        return

    row = next((r for r in index_rows if r.get("id") == pid), None)
    if row is None:
        errors.append(f"{label}: unknown problem ID {pid!r} (not in site/data/index.json)")
        return
    if row.get("lean") != "unstated":
        errors.append(
            f"{label}: problem {pid} already has lean={row.get('lean')!r} (expected 'unstated')"
        )

    yaml_path = fdir / "formalization.yaml"
    if not yaml_path.is_file():
        errors.append(f"{label}: missing formalization.yaml")
        return

    yaml_text = yaml_path.read_text(encoding="utf-8")
    ydata = load_yaml(yaml_path)
    y_prob = str(ydata.get("problem", "")).strip()
    if y_prob != pid:
        errors.append(f"{label}: formalization.yaml 'problem' ({y_prob!r}) must match directory {pid!r}")

    decl = str(ydata.get("decl", "")).strip()
    if not decl or not DECL_RE.match(decl):
        errors.append(f"{label}: invalid or missing Lean declaration path 'decl': {decl!r}")

    rel_lean = str(ydata.get("file", "")).strip()
    if not rel_lean:
        errors.append(f"{label}: missing 'file' in formalization.yaml")

    notes = str(ydata.get("notes", "")).strip()
    if len(re.sub(r"\s+", "", notes)) < 20:
        errors.append(f"{label}: 'notes' must summarize conventions/faithfulness (>= 20 non-space chars)")
    elif "REPLACE_WITH_" in notes or re.search(r"^\s*TODO\s*$", notes, re.MULTILINE):
        errors.append(f"{label}: 'notes' contains unfilled scaffold placeholders")
    else:
        _check_balanced_math(notes, f"{label}/notes", errors)

    if rel_lean:
        cand = Path(rel_lean)
        if cand.is_absolute():
            errors.append(f"{label}: 'file' must be repo-relative, got {rel_lean!r}")
            return
        fdir_resolved = fdir.resolve()
        lean_path = (REPO_ROOT / cand).resolve()
        if not lean_path.is_file():
            alt = (fdir / cand).resolve()
            if alt.is_file():
                lean_path = alt
        try:
            lean_path.relative_to(fdir_resolved)
        except ValueError:
            errors.append(f"{label}: formalization file must reside inside {label}/: {rel_lean!r}")
            return
        if lean_path.suffix != ".lean":
            errors.append(f"{label}: formalization file must end with .lean: {rel_lean!r}")
            return
        if not lean_path.is_file():
            errors.append(f"{label}: missing Lean file {rel_lean}")
            return

        lean_text = lean_path.read_text(encoding="utf-8", errors="replace")
        if "REPLACE_WITH_EXACT_STATEMENT" in lean_text or re.search(r"^\s*--\s*TODO\b", lean_text, re.MULTILINE):
            errors.append(f"{label}: {lean_path.name} contains unfilled scaffold placeholders")
        bad = FORBIDDEN_FORMALIZATION_LEAN_RE.findall(lean_text)
        if bad:
            errors.append(f"{label}: forbidden Lean tokens {sorted(set(bad))} in {lean_path.name}")
        if decl:
            leaf = decl.split(".")[-1]
            if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(leaf)}(?![A-Za-z0-9_'])", lean_text):
                errors.append(f"{label}: declaration {decl} not found in {lean_path.name}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Validate OpenProblems bundles, proposals, and formalizations")
    ap.add_argument("paths", nargs="*", help="Problem, proposal, or formalization directories")
    ap.add_argument("--all", action="store_true", help="Validate all problem bundles under problems/")
    ap.add_argument("--proposals", action="store_true", help="Validate staged proposals under proposals/")
    ap.add_argument("--formalizations", action="store_true", help="Validate staged formalizations under formalizations/")
    ap.add_argument("--skip-lean", action="store_true", help="Accepted for CLI compatibility")
    args = ap.parse_args()

    valid_fields = load_valid_fields()
    index_rows = load_index_rows()
    errors: list[str] = []

    prob_targets: list[Path] = []
    prop_targets: list[Path] = []
    form_targets: list[Path] = []

    if args.paths:
        for raw in args.paths:
            p = Path(raw) if Path(raw).is_absolute() else (REPO_ROOT / raw)
            p_parent = p.resolve().parent
            if args.proposals or p_parent == PROPOSALS_DIR.resolve():
                prop_targets.append(p)
            elif args.formalizations or p_parent == FORMALIZATIONS_DIR.resolve():
                form_targets.append(p)
            else:
                prob_targets.append(p)
    else:
        run_problems = args.all or (not args.proposals and not args.formalizations)
        if run_problems and PROBLEMS_DIR.is_dir():
            prob_targets = sorted(p for p in PROBLEMS_DIR.iterdir() if p.is_dir())
        if args.proposals and PROPOSALS_DIR.is_dir():
            prop_targets = sorted(p for p in PROPOSALS_DIR.iterdir() if p.is_dir())
        if args.formalizations and FORMALIZATIONS_DIR.is_dir():
            form_targets = sorted(p for p in FORMALIZATIONS_DIR.iterdir() if p.is_dir())

    if prob_targets or (args.all and not args.paths) or (not args.proposals and not args.formalizations and not args.paths):
        for t in prob_targets:
            validate_one(t, valid_fields, errors)
        print(f"VALIDATED={len(prob_targets)} ERRORS={len(errors)}")

    if prop_targets or args.proposals:
        for t in prop_targets:
            validate_proposal_dir(t, valid_fields, index_rows, errors)
        print(f"VALIDATED_PROPOSALS={len(prop_targets)} ERRORS={len(errors)}")

    if form_targets or args.formalizations:
        for t in form_targets:
            validate_formalization_dir(t, index_rows, errors)
        print(f"VALIDATED_FORMALIZATIONS={len(form_targets)} ERRORS={len(errors)}")

    for err in errors:
        print("ERROR:", err)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()

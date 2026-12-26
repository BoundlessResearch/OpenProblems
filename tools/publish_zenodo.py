#!/usr/bin/env python3
"""Publish Boundless Research preprints to Zenodo and record minted DOIs.

Uses only Python 3.12 stdlib (no third-party packages required).
Implements Zenodo Legacy Deposit API for DOI reservation/minting/versioning
plus InvenioRDM community verification/attachment post-publish.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import html
import http.client
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
REPO_BLOB_BASE = "https://github.com/BoundlessResearch/OpenProblems/blob/main"
PREPRINTS_JSON = REPO_ROOT / "site" / "data" / "preprints.json"
SOLVED_JSON = REPO_ROOT / "site" / "data" / "solved.json"
INDEX_JSON = REPO_ROOT / "site" / "data" / "index.json"
TAXONOMY_JSON = REPO_ROOT / "site" / "data" / "taxonomy.json"
PROBLEM_DATA_DIR = REPO_ROOT / "site" / "data" / "p"
PREPRINTS_README = REPO_ROOT / "preprints" / "README.md"

USER_AGENT = "BoundlessResearch-OpenProblems/1.0 (+https://github.com/BoundlessResearch/OpenProblems)"
PLACEHOLDER_HANDLES = {"", "unknown", "example-handle", "none"}
RETRYABLE_HTTP_CODES = {429, 500, 502, 503, 504}
DOI_RE = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Za-z0-9]+$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def normalize_date(published_at: str, date_str: str) -> str:
    if isinstance(published_at, str) and re.match(r"^\d{4}-\d{2}-\d{2}", published_at.strip()):
        return published_at.strip()[:10]
    if isinstance(date_str, str):
        s = date_str.strip()
        if re.match(r"^\d{4}-\d{2}-\d{2}", s):
            return s[:10]
        for fmt in ("%b %d, %Y", "%B %d, %Y", "%d %b %Y", "%d %B %Y"):
            try:
                return dt.datetime.strptime(s, fmt).strftime("%Y-%m-%d")
            except ValueError:
                continue
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")


def _strip_latex_commands(text: str) -> str:
    """Convert common LaTeX markup in an abstract into clean plain text."""
    # Remove LaTeX comments (unescaped %)
    lines = []
    for line in text.splitlines():
        line = re.sub(r"(?<!\\)%.*$", "", line)
        lines.append(line)
    s = "\n".join(lines)

    # Replace \href{url}{label} -> label (url) or label
    s = re.sub(r"\\href\{[^}]*\}\{([^}]*)\}", r"\1", s)
    # Remove citations cleanly
    s = re.sub(r"~?\\cite(?:\[[^\]]*\])?\{[^}]*\}", "", s)
    s = re.sub(r"~?\\(?:eq)?ref\{[^}]*\}", "", s)

    # Unwrap common formatting commands (iterate to handle nesting)
    unwrap_re = re.compile(
        r"\\(?:texttt|emph|textbf|textit|textrm|textsf|mathrm|mathbf|mathit|mathbb|mathcal|operatorname|mbox|text)\{([^{}]*)\}"
    )
    for _ in range(5):
        new_s = unwrap_re.sub(r"\1", s)
        if new_s == s:
            break
        s = new_s

    # Handle \bigl, \bigr, \left, \right, spacing commands
    s = re.sub(r"\\(?:bigl|bigr|Bigl|Bigr|biggl|biggr|left|right)\b", "", s)
    s = s.replace("~", " ")
    s = re.sub(r"\\[,;:! ]", " ", s)
    s = s.replace("\\$", "$").replace("\\%", "%").replace("\\&", "&").replace("\\_", "_")
    s = s.replace("\\{", "{").replace("\\}", "}")
    s = s.replace("---", "—").replace("--", "–")

    # Common math symbols -> Unicode
    replacements = {
        r"\le": "≤",
        r"\leq": "≤",
        r"\ge": "≥",
        r"\geq": "≥",
        r"\neq": "≠",
        r"\ne": "≠",
        r"\approx": "≈",
        r"\equiv": "≡",
        r"\sim": "∼",
        r"\Rightarrow": "⇒",
        r"\Longrightarrow": "⟹",
        r"\implies": "⟹",
        r"\iff": "⟺",
        r"\leftrightarrow": "↔",
        r"\to": "→",
        r"\rightarrow": "→",
        r"\mapsto": "↦",
        r"\cdot": "·",
        r"\times": "×",
        r"\infty": "∞",
        r"\in": "∈",
        r"\notin": "∉",
        r"\subseteq": "⊆",
        r"\subset": "⊂",
        r"\cup": "∪",
        r"\cap": "∩",
        r"\forall": "∀",
        r"\exists": "∃",
        r"\bot": "⊥",
        r"\top": "⊤",
        r"\lambda": "λ",
        r"\beta": "β",
        r"\alpha": "α",
        r"\gamma": "γ",
        r"\delta": "δ",
        r"\epsilon": "ε",
        r"\varepsilon": "ε",
        r"\omega": "ω",
        r"\Omega": "Ω",
        r"\pi": "π",
        r"\sigma": "σ",
        r"\tau": "τ",
        r"\phi": "φ",
        r"\theta": "θ",
        r"\mu": "μ",
        r"\nu": "ν",
        r"\ell": "ℓ",
        r"\dots": "…",
        r"\cdots": "⋯",
        r"\ldots": "…",
    }
    for tex, uni in sorted(replacements.items(), key=lambda kv: -len(kv[0])):
        s = re.sub(re.escape(tex) + r"(?![A-Za-z])", uni, s)

    # Remove remaining simple math delimiters and empty braces
    s = s.replace("$", "")
    # Collapse braces around numbers like 2{,}843 -> 2,843
    s = re.sub(r"\{([^{}]{1,12})\}", r"\1", s)
    # Remove any leftover backslash control words (keep content if simple)
    s = re.sub(r"\\[A-Za-z]+\*?", "", s)
    # Remove stray braces
    s = s.replace("{", "").replace("}", "")

    # Normalize paragraphs
    paras = []
    for raw_p in re.split(r"\n\s*\n", s):
        cleaned = re.sub(r"\s+", " ", raw_p).strip()
        if cleaned:
            paras.append(cleaned)
    return "\n\n".join(paras)


_PREFIX_MOD = (
    r"(?:Machine[- ]Verified|Machine[- ]Checked|Formally[- ]Verified|"
    r"Formalized|Formal|Computer[- ]Verified|Lean\s*4[- ]Verified|"
    r"Mechanized|Automated)"
)
_VOWEL_SOUND_RE = re.compile(
    r"^(?:(?:Eight|Eleven|8\b|11\b|18\b|L1\b)|[AEIO](?!ne\b|nce\b)|U(?!(?:ni|se|ti|su)))",
    re.I,
)


def _cap_first(text: str) -> str:
    return text[0].upper() + text[1:] if text else text


def clean_preprint_title(title: str) -> str:
    """Strip redundant verification/formalization prefixes from preprint titles."""
    s = re.sub(r"\s+", " ", title).strip()
    if not s:
        return s

    m = re.match(rf"^An?\s+{_PREFIX_MOD}\s+Proof\s+[Tt]hat\s+(.+)$", s, re.I)
    if m:
        return _cap_first(m.group(1).strip())

    m = re.match(rf"^(?:An?\s+)?{_PREFIX_MOD}\s+Verification\s+of\s+(.+)$", s, re.I)
    if m:
        return _cap_first(m.group(1).strip())

    m = re.match(rf"^(?:An?\s+)?{_PREFIX_MOD}\s+(Proof|Refutation|Disproof)\s+of\s+(.+)$", s, re.I)
    if m:
        return f"{m.group(1).capitalize()} of {m.group(2).strip()}"

    m = re.match(rf"^An?\s+{_PREFIX_MOD}\s+(.+)$", s, re.I)
    if m:
        rest = m.group(1).strip()
        # Preserve leading capitalized acronym/number phrases naturally, picking A vs An
        article = "An" if _VOWEL_SOUND_RE.match(rest) else "A"
        return f"{article} {rest}"

    m = re.match(rf"^{_PREFIX_MOD}\s+(.+)$", s, re.I)
    if m:
        return _cap_first(m.group(1).strip())

    return s


def extract_abstract_html(preprint_dir: Path, entry: dict[str, Any]) -> str:
    main_tex = preprint_dir / "build" / "source" / "main.tex"
    if main_tex.is_file():
        tex = main_tex.read_text(encoding="utf-8", errors="replace")
        m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, flags=re.DOTALL)
        if m:
            plain = _strip_latex_commands(m.group(1))
            if plain:
                return "\n".join(f"<p>{html.escape(p)}</p>" for p in plain.split("\n\n"))
    title = html.escape(clean_preprint_title(str(entry.get("title", ""))))
    pid = html.escape(str(entry.get("problem", "")))
    track = html.escape(str(entry.get("track", "whole")))
    return (
        f"<p>Technical report for Boundless Research Open Problem "
        f"<code>{pid}</code> (track <code>{track}</code>): {title}.</p>"
    )


def build_description_html(
    entry: dict[str, Any],
    proof_rec: dict[str, Any] | None,
    abstract_html: str,
) -> str:
    pid = str(entry.get("problem", "")).strip()
    track = str(entry.get("track", "whole")).strip()
    status = str(entry.get("status", "solved")).strip()
    pdf_path = str(entry.get("pdf", "")).strip()
    comp_url = str(entry.get("comparatorUrl", "")).strip()
    provenance = str(entry.get("provenance", "")).strip()
    sponsor = str(entry.get("sponsorSummary", "")).strip()
    proof_file = str(proof_rec.get("file", "")).strip() if proof_rec else ""

    items = [
        f"<li><strong>Problem ID:</strong> <code>{html.escape(pid)}</code> (track: <code>{html.escape(track)}</code>)</li>",
        f"<li><strong>Verification Status:</strong> {html.escape(status)} (Lean 4)</li>",
    ]
    if comp_url.startswith("https://"):
        items.append(
            f'<li><strong>Formal Verification Log:</strong> <a href="{html.escape(comp_url, quote=True)}">{html.escape(comp_url)}</a></li>'
        )
    if pdf_path:
        pdf_url = f"{REPO_BLOB_BASE}/{pdf_path}"
        items.append(
            f'<li><strong>GitHub Preprint Archive:</strong> <a href="{html.escape(pdf_url, quote=True)}">{html.escape(pdf_url)}</a></li>'
        )
    if proof_file:
        proof_url = f"{REPO_BLOB_BASE}/{proof_file}"
        items.append(
            f'<li><strong>Lean 4 Proof Source:</strong> <a href="{html.escape(proof_url, quote=True)}">{html.escape(proof_url)}</a></li>'
        )
    if provenance:
        items.append(f"<li><strong>Provenance &amp; AI Disclosure:</strong> {html.escape(provenance)}</li>")
    if sponsor:
        items.append(f"<li><strong>Problem Sponsor:</strong> {html.escape(sponsor)}</li>")
    items.append(
        "<li><strong>License &amp; Standing:</strong> CC BY-NC-SA 4.0 (non-commercial; see repository LICENSE). "
        "Publication of this technical report documents a verified formal proof and preserves primary author, "
        "inventor, and creator standing per <code>AGENTS.txt</code> §8.</li>"
    )
    return (
        abstract_html
        + "\n<h3>Verification &amp; Provenance</h3>\n<ul>\n"
        + "\n".join(items)
        + "\n</ul>"
    )


def load_field_maps() -> tuple[dict[str, str], dict[str, tuple[str, str]]]:
    """Return (problem_id -> field_key, field_key -> (field_en, area_en))."""
    prob_field: dict[str, str] = {}
    field_info: dict[str, tuple[str, str]] = {}
    if INDEX_JSON.is_file():
        idx = json.loads(INDEX_JSON.read_text(encoding="utf-8"))
        if isinstance(idx, list):
            for rec in idx:
                if isinstance(rec, dict) and rec.get("id") and rec.get("field"):
                    prob_field[str(rec["id"])] = str(rec["field"])
    if TAXONOMY_JSON.is_file():
        tax = json.loads(TAXONOMY_JSON.read_text(encoding="utf-8"))
        if isinstance(tax, list):
            for area in tax:
                if not isinstance(area, dict):
                    continue
                area_en = str(area.get("en", "")).strip()
                for f in area.get("fields") or []:
                    if isinstance(f, dict) and f.get("key"):
                        field_info[str(f["key"])] = (str(f.get("en", "")).strip(), area_en)
    return prob_field, field_info


def find_proof_record(
    solved_data: dict[str, Any], entry: dict[str, Any]
) -> dict[str, Any] | None:
    proofs = solved_data.get("proofs")
    if not isinstance(proofs, list):
        return None
    pdf = str(entry.get("pdf", "")).strip()
    pid = str(entry.get("problem", "")).strip()
    track = str(entry.get("track", "whole")).strip()
    if pdf:
        for pr in proofs:
            if isinstance(pr, dict) and pr.get("preprint") == pdf:
                return pr
    for pr in proofs:
        if isinstance(pr, dict) and pr.get("problem") == pid and pr.get("track", "whole") == track:
            return pr
    return None


def build_creators(entry: dict[str, Any]) -> list[dict[str, str]]:
    creators: list[dict[str, str]] = []
    seen_names: set[str] = set()

    raw_authors = entry.get("authors") if isinstance(entry.get("authors"), list) else []
    candidates: list[dict[str, Any]] = []
    for a in raw_authors:
        if isinstance(a, dict):
            candidates.append(a)
        elif isinstance(a, str):
            candidates.append({"handle": a})
    if not candidates and entry.get("handle"):
        candidates.append({"handle": str(entry["handle"])})

    for cand in candidates:
        handle = str(cand.get("handle") or cand.get("name") or "").strip()
        if handle.lower() in PLACEHOLDER_HANDLES:
            continue
        if handle in seen_names:
            continue
        seen_names.add(handle)
        affs = cand.get("affiliations")
        if isinstance(affs, list) and affs:
            affiliation = ", ".join(str(x).strip() for x in affs if str(x).strip())
        elif isinstance(affs, str) and affs.strip():
            affiliation = affs.strip()
        else:
            affiliation = "Boundless Research Contributor"
        item: dict[str, str] = {"name": handle, "affiliation": affiliation}
        orcid = str(cand.get("orcid") or "").strip()
        if orcid:
            item["orcid"] = orcid
        creators.append(item)

    if "Boundless Research Team" not in seen_names:
        creators.append({"name": "Boundless Research Team", "affiliation": "Boundless Research"})
    return creators


def build_metadata(
    entry: dict[str, Any],
    proof_rec: dict[str, Any] | None,
    abstract_html: str,
    community_slug: str,
    prob_field: dict[str, str],
    field_info: dict[str, tuple[str, str]],
) -> dict[str, Any]:
    pid = str(entry.get("problem", "")).strip()
    track = str(entry.get("track", "whole")).strip()
    pdf_path = str(entry.get("pdf", "")).strip()
    comp_url = str(entry.get("comparatorUrl", "")).strip()
    proof_file = str(proof_rec.get("file", "")).strip() if proof_rec else ""

    keywords_raw = [
        "Boundless Research",
        "OpenProblems",
        "Lean 4",
        "Formal Verification",
        pid,
        track,
    ]
    fkey = prob_field.get(pid)
    if fkey and fkey in field_info:
        fen, _area_en = field_info[fkey]
        if fen:
            keywords_raw.append(fen)
    keywords: list[str] = []
    seen_kw: set[str] = set()
    for kw in keywords_raw:
        k = kw.strip()
        if k and k.lower() not in seen_kw:
            seen_kw.add(k.lower())
            keywords.append(k)

    related: list[dict[str, str]] = []
    if pdf_path:
        related.append(
            {
                "identifier": f"{REPO_BLOB_BASE}/{pdf_path}",
                "relation": "isIdenticalTo",
            }
        )
    if proof_file and (REPO_ROOT / proof_file).is_file():
        related.append(
            {
                "identifier": f"{REPO_BLOB_BASE}/{proof_file}",
                "relation": "isSupplementedBy",
                "resource_type": "software",
            }
        )
    if comp_url.startswith("https://"):
        related.append(
            {
                "identifier": comp_url,
                "relation": "references",
            }
        )

    provenance = str(entry.get("provenance", "")).strip()
    sponsor = str(entry.get("sponsorSummary", "")).strip()
    notes_parts = [
        f"Boundless Research OpenProblems technical report for {pid} ({track}).",
    ]
    if provenance:
        notes_parts.append(f"Provenance / AI disclosure: {provenance}.")
    if sponsor:
        notes_parts.append(f"Sponsor: {sponsor}.")
    notes_parts.append(
        "Licensed under CC BY-NC-SA 4.0 with additional non-commercial restrictions (see repository LICENSE). "
        "Primary author, inventor, and creator standing is preserved per AGENTS.txt section 8."
    )

    meta: dict[str, Any] = {
        "title": clean_preprint_title(str(entry.get("title", pid)).strip()),
        "upload_type": "publication",
        "publication_type": "preprint",
        "publication_date": normalize_date(
            str(entry.get("publishedAt", "")), str(entry.get("date", ""))
        ),
        "description": build_description_html(entry, proof_rec, abstract_html),
        "creators": build_creators(entry),
        "access_right": "open",
        "license": "cc-by-nc-sa-4.0",
        "prereserve_doi": True,
        "keywords": keywords,
        "related_identifiers": related,
        "notes": " ".join(notes_parts),
    }
    if community_slug:
        meta["communities"] = [{"identifier": community_slug}]
    return meta


class ZenodoClient:
    def __init__(self, base_url: str, token: str, timeout: int = 120) -> None:
        self.base_url = base_url.rstrip("/")
        self.token = token
        self.timeout = timeout

    def _request(
        self,
        method: str,
        url: str,
        *,
        data: bytes | None = None,
        json_body: dict[str, Any] | None = None,
        content_type: str | None = None,
        auth: bool = True,
        accept: str = "application/json",
        max_retries: int = 4,
        timeout: int | None = None,
    ) -> tuple[int, Any]:
        full_url = url if url.startswith("http") else f"{self.base_url}{url}"
        body = data
        headers = {
            "User-Agent": USER_AGENT,
            "Accept": accept,
        }
        if auth:
            headers["Authorization"] = f"Bearer {self.token}"
        if json_body is not None:
            body = json.dumps(json_body).encode("utf-8")
            headers["Content-Type"] = "application/json"
        elif content_type:
            headers["Content-Type"] = content_type

        req_timeout = timeout if timeout is not None else self.timeout
        last_err: Exception | None = None
        for attempt in range(max_retries + 1):
            req = urllib.request.Request(full_url, data=body, headers=headers, method=method)
            try:
                with urllib.request.urlopen(req, timeout=req_timeout) as resp:
                    raw = resp.read()
                    if not raw:
                        return resp.status, {}
                    try:
                        return resp.status, json.loads(raw.decode("utf-8"))
                    except json.JSONDecodeError:
                        return resp.status, {"raw": raw.decode("utf-8", errors="replace")}
            except urllib.error.HTTPError as exc:
                raw_err = exc.read().decode("utf-8", errors="replace")
                if exc.code in RETRYABLE_HTTP_CODES and attempt < max_retries:
                    retry_after = exc.headers.get("Retry-After") if exc.headers else None
                    try:
                        sleep_s = float(retry_after) if retry_after else min(30.0, 2.0 ** (attempt + 1))
                    except ValueError:
                        sleep_s = min(30.0, 2.0 ** (attempt + 1))
                    print(
                        f"  [retry] HTTP {exc.code} on {method} {full_url}; sleeping {sleep_s:.1f}s (attempt {attempt + 1}/{max_retries})",
                        file=sys.stderr,
                    )
                    time.sleep(sleep_s)
                    last_err = exc
                    continue
                raise RuntimeError(f"Zenodo HTTP {exc.code} on {method} {full_url}: {raw_err[:1200]}") from exc
            except (urllib.error.URLError, TimeoutError, OSError, http.client.HTTPException) as exc:
                if attempt < max_retries:
                    sleep_s = min(30.0, 2.0 ** (attempt + 1))
                    print(
                        f"  [retry] {type(exc).__name__} on {method} {full_url}: {exc}; sleeping {sleep_s:.1f}s (attempt {attempt + 1}/{max_retries})",
                        file=sys.stderr,
                    )
                    time.sleep(sleep_s)
                    last_err = exc
                    continue
                raise RuntimeError(f"Zenodo {type(exc).__name__} on {method} {full_url}: {exc}") from exc
        raise RuntimeError(f"Zenodo request exhausted retries on {method} {full_url}: {last_err}")

    def resolve_community_uuid(self, slug: str) -> str:
        _, payload = self._request("GET", f"/api/communities/{urllib.parse.quote(slug)}", auth=False)
        cid = str(payload.get("id", "")).strip()
        if not cid:
            raise RuntimeError(f"Community '{slug}' did not return an id: {payload}")
        return cid

    def upload_to_bucket(self, bucket_url: str, filename: str, file_path: Path) -> dict[str, Any]:
        safe_name = urllib.parse.quote(filename)
        url = f"{bucket_url.rstrip('/')}/{safe_name}"
        raw = file_path.read_bytes()
        _, payload = self._request(
            "PUT",
            url,
            data=raw,
            content_type="application/octet-stream",
            auth=True,
            timeout=180,
            max_retries=4,
        )
        return payload

    def publish_new_record(
        self,
        metadata: dict[str, Any],
        pdf_path: Path,
        pdf_upload_name: str,
        lean_path: Path | None,
        existing_draft_id: int | None = None,
    ) -> dict[str, Any]:
        existing_files: dict[str, int] = {}
        if existing_draft_id is not None:
            _, dep = self._request("GET", f"/api/deposit/depositions/{existing_draft_id}")
            dep_id = dep["id"]
            bucket_url = dep["links"]["bucket"]
            for ef in dep.get("files") or []:
                fname = str(ef.get("filename") or ef.get("name") or "")
                if fname:
                    existing_files[fname] = int(ef.get("filesize") or ef.get("size") or 0)
            print(f"  Resuming draft deposition id={dep_id} (existing files: {list(existing_files.keys())})")
        else:
            _, dep = self._request("POST", "/api/deposit/depositions", json_body={})
            dep_id = dep["id"]
            bucket_url = dep["links"]["bucket"]
            prereserved = (
                dep.get("metadata", {}).get("prereserve_doi", {}).get("doi")
                if isinstance(dep.get("metadata"), dict)
                else None
            )
            print(f"  Created draft deposition id={dep_id} (prereserve_doi={prereserved})")

        pdf_size = pdf_path.stat().st_size
        if existing_files.get(pdf_upload_name) == pdf_size:
            print(f"  PDF already uploaded in draft: {pdf_upload_name} ({pdf_size} bytes)")
        else:
            self.upload_to_bucket(bucket_url, pdf_upload_name, pdf_path)
            print(f"  Uploaded PDF: {pdf_upload_name} ({pdf_size} bytes)")

        if lean_path and lean_path.is_file():
            lean_size = lean_path.stat().st_size
            if existing_files.get(lean_path.name) == lean_size:
                print(f"  Lean proof already uploaded in draft: {lean_path.name} ({lean_size} bytes)")
            else:
                self.upload_to_bucket(bucket_url, lean_path.name, lean_path)
                print(f"  Uploaded Lean proof: {lean_path.name} ({lean_size} bytes)")

        self._request("PUT", f"/api/deposit/depositions/{dep_id}", json_body={"metadata": metadata})
        print(f"  Updated metadata for draft {dep_id}")

        _, pub = self._request("POST", f"/api/deposit/depositions/{dep_id}/actions/publish")
        return pub

    def publish_new_version(
        self,
        old_record_id: int,
        metadata: dict[str, Any],
        pdf_path: Path,
        pdf_upload_name: str,
        lean_path: Path | None,
    ) -> dict[str, Any]:
        _, resp = self._request("POST", f"/api/deposit/depositions/{old_record_id}/actions/newversion")
        latest_draft = resp.get("links", {}).get("latest_draft", "")
        if latest_draft:
            new_draft_id = int(latest_draft.rstrip("/").split("/")[-1])
        else:
            new_draft_id = int(resp["id"])
        print(f"  Created new version draft id={new_draft_id} from record {old_record_id}")

        _, draft = self._request("GET", f"/api/deposit/depositions/{new_draft_id}")
        bucket_url = draft["links"]["bucket"]

        for existing in draft.get("files") or []:
            fid = existing.get("id")
            if fid:
                self._request("DELETE", f"/api/deposit/depositions/{new_draft_id}/files/{fid}")
        print(f"  Cleared previous draft files on {new_draft_id}")

        self.upload_to_bucket(bucket_url, pdf_upload_name, pdf_path)
        print(f"  Uploaded updated PDF: {pdf_upload_name} ({pdf_path.stat().st_size} bytes)")
        if lean_path and lean_path.is_file():
            self.upload_to_bucket(bucket_url, lean_path.name, lean_path)
            print(f"  Uploaded Lean proof: {lean_path.name} ({lean_path.stat().st_size} bytes)")

        meta_copy = dict(metadata)
        # Preserve version DOI allocation on new version drafts
        meta_copy.pop("prereserve_doi", None)
        self._request("PUT", f"/api/deposit/depositions/{new_draft_id}", json_body={"metadata": meta_copy})
        _, pub = self._request("POST", f"/api/deposit/depositions/{new_draft_id}/actions/publish")
        return pub

    def ensure_community_attached(
        self, record_id: int, community_uuid: str, community_slug: str = ""
    ) -> str:
        def _is_member(rec_obj: dict[str, Any]) -> bool:
            parent_comm = (rec_obj.get("parent") or {}).get("communities") or {}
            ids = set(str(x) for x in (parent_comm.get("ids") or []))
            slugs: set[str] = set()
            for ent in parent_comm.get("entries") or []:
                if isinstance(ent, dict):
                    if ent.get("id"):
                        ids.add(str(ent["id"]))
                    if ent.get("slug"):
                        slugs.add(str(ent["slug"]))
            meta_comm = (rec_obj.get("metadata") or {}).get("communities") or []
            for mc in meta_comm:
                if isinstance(mc, dict) and mc.get("id"):
                    slugs.add(str(mc["id"]))
                    ids.add(str(mc["id"]))
            if community_uuid in ids:
                return True
            if community_slug and community_slug in slugs:
                return True
            return False

        _, rec = self._request(
            "GET",
            f"/api/records/{record_id}",
            auth=True,
            accept="application/vnd.inveniordm.v1+json",
        )
        if _is_member(rec):
            return "already_attached"

        try:
            _, resp = self._request(
                "POST",
                f"/api/records/{record_id}/communities",
                json_body={"communities": [{"id": community_uuid}]},
                auth=True,
            )
        except RuntimeError as exc:
            if "HTTP 400" in str(exc) and "already included in this community" in str(exc).lower():
                return "already_attached"
            raise

        # Inspect returned entries/requests for any pending inclusion request
        req_ids: list[tuple[str, str]] = []
        if isinstance(resp, dict):
            for item in resp.get("processed") or []:
                if isinstance(item, dict) and item.get("request_id"):
                    req_ids.append((str(item["request_id"]), str(item.get("status", ""))))
            if not req_ids and resp.get("request_id"):
                req_ids.append((str(resp["request_id"]), str(resp.get("status", ""))))
            for hit in resp.get("hits", {}).get("hits") or []:
                if isinstance(hit, dict) and hit.get("id") and hit.get("type") == "community-inclusion":
                    req_ids.append((str(hit["id"]), str(hit.get("status", ""))))

        accepted_any = False
        for req_id, status in req_ids:
            if status.lower() != "accepted":
                self._request(
                    "POST",
                    f"/api/requests/{req_id}/actions/accept",
                    json_body={
                        "payload": {
                            "content": "Auto-accepted by Boundless Research OpenProblems.",
                            "format": "html",
                        }
                    },
                    auth=True,
                )
                accepted_any = True

        # Re-verify membership
        _, rec2 = self._request(
            "GET",
            f"/api/records/{record_id}",
            auth=True,
            accept="application/vnd.inveniordm.v1+json",
        )
        if _is_member(rec2):
            return "attached_and_accepted" if accepted_any else "attached"
        return f"requested_pending({resp})"

    def update_record_title(self, record_id: int, new_title: str, expected_doi: str = "") -> dict[str, Any]:
        """Update title on an already-published Zenodo record in place without changing its DOI."""
        _, rec = self._request("GET", f"/api/records/{record_id}", auth=True)
        cur_title = str((rec.get("metadata") or {}).get("title", "")).strip()
        if cur_title == new_title:
            return {"status": "unchanged", "record_id": record_id, "doi": rec.get("doi", expected_doi), "title": cur_title}

        _, dep = self._request("GET", f"/api/deposit/depositions/{record_id}", auth=True)
        if dep.get("state") == "done" or dep.get("submitted") is True:
            _, dep = self._request("POST", f"/api/deposit/depositions/{record_id}/actions/edit", auth=True)

        meta = dict(dep.get("metadata") or {})
        meta["title"] = new_title
        meta.pop("prereserve_doi", None)
        self._request("PUT", f"/api/deposit/depositions/{record_id}", json_body={"metadata": meta}, auth=True)
        _, pub = self._request("POST", f"/api/deposit/depositions/{record_id}/actions/publish", auth=True)

        new_doi = str(pub.get("doi") or (pub.get("metadata") or {}).get("doi") or "").strip()
        if expected_doi and new_doi and new_doi != expected_doi:
            raise RuntimeError(f"SAFETY STOP: DOI changed for record {record_id}: {expected_doi} -> {new_doi}")
        return {
            "status": "updated",
            "record_id": record_id,
            "doi": new_doi or expected_doi,
            "old_title": cur_title,
            "new_title": new_title,
        }


def update_single_preprint_readme(readme_path: Path, doi: str, doi_url: str) -> bool:
    if not readme_path.is_file():
        return False
    orig = readme_path.read_text(encoding="utf-8")
    text = orig

    doi_line = f"**DOI:** [{doi}]({doi_url})"
    if re.search(r"^\*\*DOI:\*\*.*$", text, flags=re.MULTILINE):
        text = re.sub(r"^\*\*DOI:\*\*.*$", doi_line, text, count=1, flags=re.MULTILINE)
    elif "\n> " in text:
        text = text.replace("\n> ", f"\n{doi_line}\n\n> ", 1)
    else:
        lines = text.splitlines()
        if lines:
            lines.insert(1, "")
            lines.insert(2, doi_line)
            text = "\n".join(lines) + ("\n" if orig.endswith("\n") else "")

    def patch_bibtex(match: re.Match[str]) -> str:
        block = match.group(0)
        lines = block.splitlines()
        new_lines: list[str] = []
        replaced_doi = False
        replaced_url = False
        for line in lines:
            if re.match(r"^\s*doi\s*=", line):
                new_lines.append(f"  doi = {{{doi}}},")
                replaced_doi = True
            elif re.match(r"^\s*url\s*=", line):
                new_lines.append(f"  url = {{{doi_url}}},")
                replaced_url = True
            elif line.strip() == "}" and not (replaced_doi and replaced_url):
                # Ensure previous metadata line ends with a comma
                if new_lines and new_lines[-1].strip() and not new_lines[-1].rstrip().endswith((",", "{")):
                    new_lines[-1] = new_lines[-1].rstrip() + ","
                if not replaced_doi:
                    new_lines.append(f"  doi = {{{doi}}},")
                if not replaced_url:
                    new_lines.append(f"  url = {{{doi_url}}}")
                new_lines.append(line)
            else:
                new_lines.append(line)
        return "\n".join(new_lines)

    text = re.sub(r"```bibtex\s*\n.*?\n```", patch_bibtex, text, count=1, flags=re.DOTALL)

    if text != orig:
        readme_path.write_text(text, encoding="utf-8")
        return True
    return False


def update_preprints_index_readme(dir_basename: str, doi_url: str) -> bool:
    if not PREPRINTS_README.is_file():
        return False
    orig = PREPRINTS_README.read_text(encoding="utf-8")
    target_token = f"({dir_basename}/article.pdf)"
    lines = orig.splitlines()
    changed = False
    doi_md = f" · [DOI]({doi_url})"
    for i, line in enumerate(lines):
        if target_token in line and line.startswith("|"):
            # Replace existing DOI link inside Title & PDF cell, or append right after target_token
            cleaned = re.sub(r"\s*·\s*\[DOI\]\(https://doi\.org/[^)]+\)", "", line)
            new_line = cleaned.replace(target_token, f"{target_token}{doi_md}", 1)
            if new_line != line:
                lines[i] = new_line
                changed = True
            break
    if changed:
        PREPRINTS_README.write_text("\n".join(lines) + ("\n" if orig.endswith("\n") else ""), encoding="utf-8")
    return changed


def update_readme_title(readme_path: Path, old_title: str, new_title: str) -> bool:
    if not readme_path.is_file() or not old_title or old_title == new_title:
        return False
    orig = readme_path.read_text(encoding="utf-8")
    text = orig
    text = re.sub(
        r"^(#\s+\[)" + re.escape(old_title) + r"(\]\(article\.pdf\))",
        lambda m: f"{m.group(1)}{new_title}{m.group(2)}",
        text,
        count=1,
        flags=re.MULTILINE,
    )
    text = re.sub(
        r"(title\s*=\s*\{\{)" + re.escape(old_title) + r"(\}\})",
        lambda m: f"{m.group(1)}{new_title}{m.group(2)}",
        text,
        count=1,
    )
    if text != orig:
        readme_path.write_text(text, encoding="utf-8")
        return True
    return False


def update_index_readme_title(dir_basename: str, old_title: str, new_title: str) -> bool:
    if not PREPRINTS_README.is_file() or not old_title or old_title == new_title:
        return False
    orig = PREPRINTS_README.read_text(encoding="utf-8")
    target = f"[{old_title}]({dir_basename}/article.pdf)"
    replacement = f"[{new_title}]({dir_basename}/article.pdf)"
    if target not in orig:
        return False
    text = orig.replace(target, replacement, 1)
    if text != orig:
        PREPRINTS_README.write_text(text, encoding="utf-8")
        return True
    return False


def clean_catalog_titles() -> int:
    """Clean redundant verification/formalization prefixes across preprints.json and READMEs."""
    preprints_data = json.loads(PREPRINTS_JSON.read_text(encoding="utf-8"))
    cleaned_count = 0
    for entry in preprints_data:
        if not isinstance(entry, dict):
            continue
        old_title = str(entry.get("title", "")).strip()
        new_title = clean_preprint_title(old_title)
        if not old_title or new_title == old_title:
            continue
        entry["title"] = new_title
        pdf = str(entry.get("pdf", "")).strip()
        dir_rel = str(entry.get("dir", "")).strip() or (str(Path(pdf).parent) if pdf else "")
        if dir_rel:
            update_readme_title(REPO_ROOT / dir_rel / "README.md", old_title, new_title)
            update_index_readme_title(Path(dir_rel).name, old_title, new_title)
        cleaned_count += 1
        tag = "DOI" if entry.get("doi") else "   "
        print(f"[{tag}] {entry.get('problem', '?')}:")
        print(f"   OLD: {old_title}")
        print(f"   NEW: {new_title}")
    if cleaned_count:
        PREPRINTS_JSON.write_text(
            json.dumps(preprints_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
    print(f"\nCleaned {cleaned_count} preprint title(s).")
    return 0


def write_back_metadata(
    preprints_data: list[dict[str, Any]],
    entry: dict[str, Any],
    solved_data: dict[str, Any],
    *,
    doi: str,
    concept_doi: str,
    record_id: int,
    doi_url: str,
    pdf_sha256: str,
) -> list[str]:
    modified: list[str] = []

    old_title = str(entry.get("title", "")).strip()
    new_title = clean_preprint_title(old_title)
    if old_title and new_title != old_title:
        entry["title"] = new_title

    entry["doi"] = doi
    if concept_doi:
        entry["conceptDoi"] = concept_doi
    entry["zenodoRecordId"] = int(record_id)
    entry["zenodoUrl"] = doi_url
    entry["pdfSha256"] = pdf_sha256
    PREPRINTS_JSON.write_text(json.dumps(preprints_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    modified.append(str(PREPRINTS_JSON.relative_to(REPO_ROOT)))

    pdf = str(entry.get("pdf", "")).strip()
    pid = str(entry.get("problem", "")).strip()
    track = str(entry.get("track", "whole")).strip()

    # Mirror onto solved.json
    solved_changed = False
    proofs = solved_data.get("proofs")
    if isinstance(proofs, list):
        for pr in proofs:
            if not isinstance(pr, dict):
                continue
            if (pdf and pr.get("preprint") == pdf) or (
                pr.get("problem") == pid and pr.get("track", "whole") == track
            ):
                if pr.get("doi") != doi or pr.get("zenodoUrl") != doi_url:
                    pr["doi"] = doi
                    pr["zenodoUrl"] = doi_url
                    solved_changed = True
                break
    if solved_changed:
        SOLVED_JSON.write_text(json.dumps(solved_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        modified.append(str(SOLVED_JSON.relative_to(REPO_ROOT)))

    # Mirror onto site/data/p/<PROBLEM_ID>.json
    p_json_path = PROBLEM_DATA_DIR / f"{pid}.json"
    if pid and p_json_path.is_file():
        p_data = json.loads(p_json_path.read_text(encoding="utf-8"))
        p_changed = False
        p_proofs = p_data.get("proofs")
        if isinstance(p_proofs, list):
            for pr in p_proofs:
                if not isinstance(pr, dict):
                    continue
                if (pdf and pr.get("preprint") == pdf) or pr.get("track", "whole") == track:
                    if pr.get("doi") != doi or pr.get("zenodoUrl") != doi_url:
                        pr["doi"] = doi
                        pr["zenodoUrl"] = doi_url
                        p_changed = True
                    break
        if p_changed:
            p_json_path.write_text(json.dumps(p_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            modified.append(str(p_json_path.relative_to(REPO_ROOT)))

    # Update single preprint README and preprints/README.md
    dir_rel = str(entry.get("dir", "")).strip() or str(Path(pdf).parent)
    preprint_dir = REPO_ROOT / dir_rel
    readme_changed = False
    if old_title and new_title != old_title:
        readme_changed = update_readme_title(preprint_dir / "README.md", old_title, new_title)
    if update_single_preprint_readme(preprint_dir / "README.md", doi, doi_url) or readme_changed:
        modified.append(f"{dir_rel}/README.md")
    idx_changed = False
    if old_title and new_title != old_title:
        idx_changed = update_index_readme_title(Path(dir_rel).name, old_title, new_title)
    if update_preprints_index_readme(Path(dir_rel).name, doi_url) or idx_changed:
        modified.append(str(PREPRINTS_README.relative_to(REPO_ROOT)))

    return modified


def parse_file_filter(raw_files: list[str] | None) -> set[str] | None:
    if not raw_files:
        return None
    out: set[str] = set()
    for chunk in raw_files:
        for tok in re.split(r"[\s\r\n]+", chunk.strip()):
            if tok:
                out.add(tok.lstrip("./"))
    return out or None


def apply_results_file(results_path: Path) -> int:
    """Offline idempotent re-application of minted Zenodo DOI records onto current repo files."""
    items = json.loads(results_path.read_text(encoding="utf-8"))
    if not isinstance(items, list):
        raise RuntimeError(f"Expected a JSON list in {results_path}")
    if not items:
        print(f"No records to apply from {results_path}.")
        return 0

    preprints_data = json.loads(PREPRINTS_JSON.read_text(encoding="utf-8"))
    solved_data = json.loads(SOLVED_JSON.read_text(encoding="utf-8")) if SOLVED_JSON.is_file() else {}
    applied = 0

    for item in items:
        if not isinstance(item, dict) or item.get("dry_run"):
            continue
        doi = str(item.get("doi", "")).strip()
        record_id = item.get("record_id")
        if not doi or not record_id:
            print(f"[skip] Incomplete result entry: {item}", file=sys.stderr)
            continue
        pdf_rel = str(item.get("pdf", "")).strip()
        pid = str(item.get("problem", "")).strip()
        track = str(item.get("track", "whole")).strip()
        concept_doi = str(item.get("concept_doi", "")).strip()
        doi_url = str(item.get("doi_url", "")).strip() or f"https://doi.org/{doi}"

        target_entry: dict[str, Any] | None = None
        if pdf_rel:
            for e in preprints_data:
                if isinstance(e, dict) and str(e.get("pdf", "")).strip() == pdf_rel:
                    target_entry = e
                    break
        if target_entry is None and pid:
            for e in preprints_data:
                if (
                    isinstance(e, dict)
                    and str(e.get("problem", "")).strip() == pid
                    and str(e.get("track", "whole")).strip() == track
                ):
                    target_entry = e
                    break
        if target_entry is None:
            print(f"[warn] No matching preprints.json entry for {pid} ({track}) pdf={pdf_rel}", file=sys.stderr)
            continue

        cur_sha = str(item.get("pdf_sha256", "")).strip()
        if not cur_sha:
            p = REPO_ROOT / str(target_entry.get("pdf", ""))
            if p.is_file():
                cur_sha = sha256_file(p)

        modified = write_back_metadata(
            preprints_data,
            target_entry,
            solved_data,
            doi=doi,
            concept_doi=concept_doi,
            record_id=int(record_id),
            doi_url=doi_url,
            pdf_sha256=cur_sha,
        )
        print(f"Applied {doi} -> {target_entry.get('problem')} ({target_entry.get('track', 'whole')}); updated={modified}")
        applied += 1

    print(f"Applied {applied} Zenodo DOI record(s) from {results_path}.")
    return 0


def sync_zenodo_titles(
    *,
    base_url: str,
    token_env: str,
    problem_filter: str,
    max_count: int,
    delay: float,
    dry_run: bool,
    continue_on_error: bool,
) -> int:
    """Update titles in place on already-published Zenodo records without changing DOIs."""
    preprints_data = json.loads(PREPRINTS_JSON.read_text(encoding="utf-8"))
    targets: list[dict[str, Any]] = []
    for entry in preprints_data:
        if not isinstance(entry, dict):
            continue
        rid = entry.get("zenodoRecordId")
        if not rid:
            continue
        pid = str(entry.get("problem", "")).strip()
        if problem_filter and pid != problem_filter:
            continue
        targets.append(entry)
        if len(targets) >= max(0, max_count):
            break

    if not targets:
        print("No published Zenodo records matched for title sync.")
        return 0

    token = os.environ.get(token_env, "").strip()
    if not dry_run and not token:
        print(f"ERROR: Environment variable {token_env} is empty or not set.", file=sys.stderr)
        return 2

    client = None if dry_run else ZenodoClient(base_url, token)
    updated = 0
    unchanged = 0
    errors: list[dict[str, Any]] = []

    for idx, entry in enumerate(targets):
        pid = str(entry.get("problem", "")).strip()
        track = str(entry.get("track", "whole")).strip()
        rid = int(entry["zenodoRecordId"])
        doi = str(entry.get("doi", "")).strip()
        new_title = clean_preprint_title(str(entry.get("title", "")).strip())
        if dry_run:
            print(f"[{idx + 1}/{len(targets)}] DRY_RUN {pid} ({track}) record={rid} doi={doi} -> {new_title}")
            continue
        assert client is not None
        try:
            res = client.update_record_title(rid, new_title, expected_doi=doi)
            if res["status"] == "updated":
                updated += 1
                print(f"[{idx + 1}/{len(targets)}] UPDATED {pid} ({track}) doi={res['doi']}: {res['old_title']!r} -> {res['new_title']!r}")
            else:
                unchanged += 1
                print(f"[{idx + 1}/{len(targets)}] UNCHANGED {pid} ({track}) doi={res['doi']}")
        except Exception as exc:
            errors.append({"problem": pid, "track": track, "record_id": rid, "doi": doi, "error": str(exc)})
            print(f"[error] Failed title sync for {pid} ({track}) record={rid}: {exc}", file=sys.stderr)
            if not continue_on_error:
                raise
        if idx + 1 < len(targets) and delay > 0:
            time.sleep(delay)

    print(f"\nTitle sync summary: checked={len(targets)} updated={updated} unchanged={unchanged} errors={len(errors)}")
    if errors:
        print(json.dumps(errors, indent=2, ensure_ascii=False), file=sys.stderr)
        if updated == 0 and unchanged == 0:
            return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Publish OpenProblems preprints to Zenodo with DOIs.")
    parser.add_argument("--base-url", default="https://zenodo.org", help="Zenodo base URL")
    parser.add_argument(
        "--community",
        default="boundless-research-openproblems",
        help="Zenodo community slug (empty string to skip)",
    )
    parser.add_argument("--problem", default="", help="Only process entries matching this problem ID")
    parser.add_argument(
        "--files",
        nargs="*",
        default=None,
        help="Optional list of changed preprints/*/article.pdf paths to process",
    )
    parser.add_argument("--max-count", type=int, default=1, help="Max preprints to publish in one run")
    parser.add_argument("--draft-id", type=int, default=None, help="Resume an existing unpublished draft ID")
    parser.add_argument("--delay", type=float, default=2.5, help="Delay in seconds between records")
    parser.add_argument("--dry-run", action="store_true", help="Print payload without calling Zenodo write APIs")
    parser.add_argument(
        "--continue-on-error",
        action="store_true",
        help="Continue batch publishing remaining preprints if an individual deposit fails",
    )
    parser.add_argument("--token-env", default="ZENODO_TOKEN", help="Environment variable holding Zenodo token")
    parser.add_argument("--results-out", default="", help="Write JSON list of minted DOI results to this path")
    parser.add_argument(
        "--apply-results",
        default="",
        help="Offline mode: re-apply minted DOI results JSON onto current repo files without calling Zenodo",
    )
    parser.add_argument(
        "--clean-catalog-titles",
        action="store_true",
        help="Offline mode: strip redundant verification/formalization title prefixes in preprints.json and READMEs",
    )
    parser.add_argument(
        "--sync-titles",
        action="store_true",
        help="Update titles in place on already-published Zenodo records without changing DOIs",
    )
    args = parser.parse_args()

    if args.clean_catalog_titles:
        return clean_catalog_titles()

    if args.apply_results:
        return apply_results_file(Path(args.apply_results))

    if args.sync_titles:
        return sync_zenodo_titles(
            base_url=args.base_url,
            token_env=args.token_env,
            problem_filter=args.problem.strip(),
            max_count=args.max_count,
            delay=args.delay,
            dry_run=args.dry_run,
            continue_on_error=args.continue_on_error,
        )

    file_filter = parse_file_filter(args.files)
    problem_filter = args.problem.strip()

    preprints_data = json.loads(PREPRINTS_JSON.read_text(encoding="utf-8"))
    solved_data = json.loads(SOLVED_JSON.read_text(encoding="utf-8")) if SOLVED_JSON.is_file() else {}
    prob_field, field_info = load_field_maps()

    candidates: list[tuple[dict[str, Any], str, str]] = []
    for entry in preprints_data:
        if not isinstance(entry, dict):
            continue
        pid = str(entry.get("problem", "")).strip()
        pdf_rel = str(entry.get("pdf", "")).strip()
        if not pdf_rel or not pid:
            continue
        if problem_filter and pid != problem_filter:
            continue
        if file_filter is not None and pdf_rel not in file_filter:
            continue
        pdf_path = REPO_ROOT / pdf_rel
        if not pdf_path.is_file():
            print(f"[skip] Missing PDF on disk: {pdf_rel}", file=sys.stderr)
            continue
        cur_sha = sha256_file(pdf_path)
        has_doi = isinstance(entry.get("doi"), str) and bool(DOI_RE.match(entry["doi"]))
        if entry.get("zenodoRecordId") and has_doi and entry.get("pdfSha256") == cur_sha:
            continue
        action = "new_version" if entry.get("zenodoRecordId") else "new_record"
        candidates.append((entry, cur_sha, action))
        if len(candidates) >= max(0, args.max_count):
            break

    def _flush_results(items: list[dict[str, Any]]) -> None:
        if args.results_out:
            Path(args.results_out).write_text(
                json.dumps(items, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
            )

    if not candidates:
        print("No eligible preprints need Zenodo publishing.")
        _flush_results([])
        gh_out = os.environ.get("GITHUB_OUTPUT")
        if gh_out:
            with open(gh_out, "a", encoding="utf-8") as fh:
                fh.write("published_count=0\n")
        return 0

    token = os.environ.get(args.token_env, "").strip()
    if not args.dry_run and not token:
        print(f"ERROR: Environment variable {args.token_env} is empty or not set.", file=sys.stderr)
        return 2

    client: ZenodoClient | None = None
    community_uuid = ""
    if not args.dry_run:
        client = ZenodoClient(args.base_url, token)
        if args.community:
            community_uuid = client.resolve_community_uuid(args.community)
            print(f"Resolved community '{args.community}' -> {community_uuid}")

    results: list[dict[str, Any]] = []
    errors: list[dict[str, Any]] = []
    published_count = 0

    try:
        for idx, (entry, cur_sha, action) in enumerate(candidates):
            pid = str(entry["problem"])
            track = str(entry.get("track", "whole"))
            pdf_rel = str(entry["pdf"])
            pdf_path = REPO_ROOT / pdf_rel
            dir_rel = str(entry.get("dir", "")).strip() or str(Path(pdf_rel).parent)
            preprint_dir = REPO_ROOT / dir_rel
            proof_rec = find_proof_record(solved_data, entry)
            lean_rel = str(proof_rec.get("file", "")).strip() if proof_rec else ""
            lean_path = (REPO_ROOT / lean_rel) if lean_rel and (REPO_ROOT / lean_rel).is_file() else None
            abstract_html = extract_abstract_html(preprint_dir, entry)
            metadata = build_metadata(entry, proof_rec, abstract_html, args.community, prob_field, field_info)
            pdf_upload_name = f"{Path(dir_rel).name}.pdf"

            print(f"\n[{idx + 1}/{len(candidates)}] {action}: {pid} ({track}) -> {pdf_upload_name}")
            if args.dry_run:
                print(
                    json.dumps(
                        {
                            "action": action,
                            "base_url": args.base_url,
                            "pdf": pdf_rel,
                            "pdf_upload_name": pdf_upload_name,
                            "pdf_sha256": cur_sha,
                            "lean_file": lean_rel if lean_path else None,
                            "metadata": metadata,
                        },
                        indent=2,
                        ensure_ascii=False,
                    )
                )
                results.append({"problem": pid, "action": action, "dry_run": True})
                continue

            assert client is not None
            try:
                if action == "new_version":
                    pub = client.publish_new_version(
                        int(entry["zenodoRecordId"]), metadata, pdf_path, pdf_upload_name, lean_path
                    )
                else:
                    pub = client.publish_new_record(
                        metadata,
                        pdf_path,
                        pdf_upload_name,
                        lean_path,
                        existing_draft_id=args.draft_id,
                    )

                record_id = int(pub.get("record_id") or pub.get("id"))
                doi = str(pub.get("doi") or (pub.get("metadata") or {}).get("doi") or "").strip()
                concept_doi = str(pub.get("conceptdoi") or "").strip()
                doi_url = f"https://doi.org/{doi}" if doi else str(pub.get("doi_url") or "")
                record_html = str(
                    (pub.get("links") or {}).get("record_html")
                    or f"{args.base_url.rstrip('/')}/records/{record_id}"
                )

                if not doi:
                    raise RuntimeError(f"Published record {record_id} did not return a DOI: {pub}")

                modified_files = write_back_metadata(
                    preprints_data,
                    entry,
                    solved_data,
                    doi=doi,
                    concept_doi=concept_doi,
                    record_id=record_id,
                    doi_url=doi_url,
                    pdf_sha256=cur_sha,
                )
                published_count += 1

                comm_status = "skipped"
                if community_uuid:
                    try:
                        comm_status = client.ensure_community_attached(
                            record_id, community_uuid, community_slug=args.community
                        )
                    except Exception as exc:
                        comm_status = f"WARNING_FAILED: {exc}"
                        print(f"  [warning] Community attachment failed for {record_id}: {exc}", file=sys.stderr)

                summary = {
                    "problem": pid,
                    "track": track,
                    "pdf": pdf_rel,
                    "pdf_sha256": cur_sha,
                    "action": action,
                    "record_id": record_id,
                    "doi": doi,
                    "concept_doi": concept_doi,
                    "doi_url": doi_url,
                    "record_url": record_html,
                    "community_status": comm_status,
                    "modified_files": modified_files,
                }
                results.append(summary)
                _flush_results(results)
                print("  PUBLISHED:", json.dumps(summary, ensure_ascii=False))
            except Exception as exc:
                err_rec = {"problem": pid, "track": track, "pdf": pdf_rel, "error": str(exc)}
                errors.append(err_rec)
                print(f"[error] Failed {pid} ({track}): {exc}", file=sys.stderr)
                if not args.continue_on_error:
                    raise

            if idx + 1 < len(candidates) and args.delay > 0:
                time.sleep(args.delay)
    finally:
        _flush_results(results)

    print("\n=== Zenodo Publish Summary ===")
    print(json.dumps(results, indent=2, ensure_ascii=False))
    if errors:
        print("\n=== Zenodo Publish Errors ===", file=sys.stderr)
        print(json.dumps(errors, indent=2, ensure_ascii=False), file=sys.stderr)

    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a", encoding="utf-8") as fh:
            fh.write(f"published_count={published_count}\n")

    if errors and published_count == 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

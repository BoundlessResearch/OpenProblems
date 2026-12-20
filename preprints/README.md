# Boundless Research Technical Reports (`preprints/`)

This directory archives formal OpenAI-Math-style PDF technical reports and LaTeX source bundles automatically compiled for solved and partially solved open problems verified after the repository's public release.

Each report directory follows the naming scheme `<PROBLEM-ID>-<Slug>-<Month-Day-Year>/` and contains:
- `article.pdf`: compiled typeset technical report (`11pt article`, formal theorem statements, complete mathematical proof, authoritative verification log, and references).
- `README.md`: preprint metadata, direct PDF link, and ready-to-use BibTeX entry.
- `build/source/`: LaTeX source (`main.tex`, `references.bib`, and section files).

## Authorship, Footnote Attribution & Verification Standard

- **Uniform byline & footnote attribution (`AGENTS.txt` §8)**: Automated platform verification preprints carry the uniform author line `Boundless Research Team` with a first-page footnote explicitly crediting all parties and roles:
  1. **Proof / Solution Author(s)** (human researcher(s) / operator(s), GitHub handle(s), affiliation/ORCID if supplied),
  2. **Formalization Author(s)** (community contributor, pre-existing Boundless Research platform formalization, or adapted upstream `FormalConjectures` corpus under Apache-2.0),
  3. **AI / Prover / Agent Disclosure**,
  4. **Verification & Report Compilation** by `Boundless Research` (`contact email: boundlessresearchteam@gmail.com`), and
  5. **Problem Sponsor(s)** (when the problem has active or registered sponsor(s) arranged via `boundlessresearchteam@gmail.com`; also shown in the report's README and verification section, without affecting contributors' primary standing).
- **Primary standing preserved**: Publication of an automated verification technical report under `Boundless Research Team` serves strictly as a public verification record and **does not supersede or diminish** contributors' primary author, inventor, or creator standing (first/co-first/corresponding author, primary/co-lead inventor, etc.) in subsequent scholarly papers, patents, software copyrights, benchmarks, or derivative IP under [`AGENTS.txt`](../AGENTS.txt) §8.1–§8.3.
- **Authoritative verification**: Formal Lean 4 solutions are certified in an ephemeral cloud GitHub Actions sandbox via Lean FRO's 6-kernel `lake comparator --paranoid` (`Lean` C++ kernel, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), without running untrusted PR Lean code inside maintainer host environments.

## Preprints Index

| Date | Problem ID | Track / Status | Title & PDF | Formalization Provenance | Comparator Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
<!-- PREPRINTS_INDEX:START -->
<!-- No post-public verified solutions published yet. New technical reports are added here automatically every 20 minutes once public. -->
<!-- PREPRINTS_INDEX:END -->

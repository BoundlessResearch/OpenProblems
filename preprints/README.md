# Boundless Research Technical Reports (`preprints/`)

This directory archives typeset PDF technical reports and LaTeX source bundles for verified solutions, partial results, and refutations in the Boundless Research Open Problems Catalogue.

Each report directory follows the naming scheme `<PROBLEM-ID>-<Slug>-<Month-Day-Year>/` and contains:
- `article.pdf`: compiled typeset technical report (`11pt article`, formal theorem statements, complete mathematical proof, authoritative verification log, and references).
- `README.md`: preprint metadata, direct PDF link, and ready-to-use BibTeX entry.
- `build/source/`: LaTeX source (`main.tex`, `references.bib`, and section files).

## Authorship, Footnote Attribution & Verification Standard

- **Attribution & authorship (`AGENTS.txt` §8)**: Platform technical reports are published under the collective imprint `Boundless Research Team`, with full contributor and role attribution credited clearly on the title page:
  1. **Proof / Solution Author(s)** (human researcher(s) / operator(s), GitHub handle(s), affiliation/ORCID if supplied),
  2. **Formalization Author(s)** (community contributor, pre-existing Boundless Research platform formalization, or adapted upstream `FormalConjectures` corpus under Apache-2.0),
  3. **AI / Prover / Agent Disclosure**,
  4. **Verification & Report Compilation** by `Boundless Research` (`contact email: boundlessresearchteam@gmail.com`), and
  5. **Problem Sponsor(s)** (when the problem has active or registered sponsor(s) arranged via `boundlessresearchteam@gmail.com`; also shown in the report's README and verification section, without affecting contributors' primary standing).
- **Primary standing preserved**: Publication of a verification technical report under `Boundless Research Team` serves strictly as a public verification record and **does not supersede or diminish** contributors' primary author, inventor, or creator standing (first/co-first/corresponding author, primary/co-lead inventor, etc.) in subsequent scholarly papers, patents, software copyrights, benchmarks, or derivative IP under [`AGENTS.txt`](../AGENTS.txt) §8.1–§8.3.
- **Authoritative verification**: Formal Lean 4 solutions are certified in an ephemeral cloud GitHub Actions sandbox via Lean FRO's 6-kernel `lake comparator --paranoid` (`Lean` C++ kernel, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), without running untrusted PR Lean code inside maintainer host environments.

## Preprints Index

| Date | Problem ID | Track / Status | Title & PDF | Formalization Provenance | Comparator Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
<!-- PREPRINTS_INDEX:START -->
<!-- New technical reports are indexed here as verified solutions are published. -->
<!-- PREPRINTS_INDEX:END -->

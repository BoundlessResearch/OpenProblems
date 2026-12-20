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
- **Formal verification**: Lean 4 solutions are machine-checked in cloud CI via Lean FRO's `lake comparator --paranoid` (standard axioms only).

## Preprints Index

| Date | Problem ID | Track / Status | Title & PDF | Formalization Provenance | Comparator Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
<!-- PREPRINTS_INDEX:START -->
| December 20, 2026 | `CS-C-PRIV-0147` (`whole`) | refuted | [Non-Existence of Lower-Triangular Toeplitz Factorizations of the Counting Matrix with Bounded Sensitivity and Θ(log² n) Error](CS-C-PRIV-0147-Non-Existence-Of-Lower-Triangular-Toeplitz-Factorizations-December-20-2026/article.pdf) | Disproof by @ShaoweiWangGZHU; Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50625799216) |
| December 20, 2026 | `CS-C-PRIV-0073` (`whole`) | refuted | [Refuting the Unbounded-Epsilon Lower Bound for Pure Edge-Differentially Private Triangle Counting](CS-C-PRIV-0073-Refuting-The-Unbounded-Epsilon-Lower-Bound-December-20-2026/article.pdf) | Disproof by @ShaoweiWangGZHU; Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50625788488) |
| December 20, 2026 | `MATH-NT-NUM-0020` (`regime-n-up-to-40`) | partial (regime-n-up-to-40) | [Powers of two and the digit 2 in base 3 (9 <= n <= 40)](MATH-NT-NUM-0020-Powers-Of-Two-And-The-Digit-2-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU; Formal Conjectures (Apache-2.0) + Boundless Research regime split | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50602839841) |
| December 20, 2026 | `CS-J-FAIR-0048` (`whole`) | solved | [Explicit Pareto frontier for DP + EO + accuracy parity](CS-J-FAIR-0048-Explicit-Pareto-Frontier-For-DP-EO-Accuracy-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU; Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50600897342) |
<!-- PREPRINTS_INDEX:END -->

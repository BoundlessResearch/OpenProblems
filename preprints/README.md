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
| December 21, 2026 | `CS-I-UBI-0011` (`whole`) | solved | [Resolution of the No-Free-Hole Conjecture for Planar Signal-to-Interference-plus-Noise Ratio Reception Zones with Path-Loss Exponent Two](CS-I-UBI-0011-No-Free-Hole-Conjecture-Planar-SINR-Zones-December-21-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50709820360) |
| December 21, 2026 | `CS-B-NET-0069` (`whole`) | refuted | [Refuting the Tightness of the (N − r)/(2d) Communication-Load Lower Bound for All-to-All Coded Distributed Computing on a Ring with Broadcast Distance at Least Two](CS-B-NET-0069-Refuting-Tightness-Ring-All-To-All-Coded-Computing-December-21-2026/article.pdf) | Refutation by @ShaoweiWangGZHU · Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50709831639) |
| December 21, 2026 | `CS-C-PRIV-0151` (`whole`) | refuted | [Refuting the Linear Noise-Multiplier Conjecture Between Example-Level and User-Level Sampling in Differentially Private Stochastic Gradient Descent](CS-C-PRIV-0151-Refuting-Linear-Noise-Multiplier-Conjecture-Sampling-December-21-2026/article.pdf) | Refutation by @ShaoweiWangGZHU · Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50700987950) |
| December 21, 2026 | `CS-J-MECH-0051` (`whole`) | solved | [A Condorcet-Consistent, Monotone, and Pairwise Non-Manipulable Tournament Rule with Selfishness Parameter One for Every Tournament Size](CS-J-MECH-0051-Condorcet-Consistent-Monotone-Pairwise-Non-Manipulable-Tournament-Rule-December-21-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research platform formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50701032393) |
| December 21, 2026 | `CS-J-MECH-0045` (`whole`) | refuted | [Refuting Universal Asynchronous Cycling for Strictly 2-Lipschitz Ordinal Hegselmann–Krause Aggregators](CS-J-MECH-0045-Refuting-Universal-Cycling-Strictly-2-Lipschitz-Aggregators-December-21-2026/article.pdf) | Refutation by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50701062118) |
| December 21, 2026 | `CS-B-NET-0073` (`whole`) | solved | [Linear Edge Overhead for Graphs with Additively Relaxed Telephone Broadcast Time](CS-B-NET-0073-Linear-Edge-Overhead-Relaxed-Broadcast-Graphs-December-21-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50702560421) |
| December 21, 2026 | `CS-E-STRM-0014` (`whole`) | solved | [Baseline Deterministic One-Pass State Bounds for Exact Triangle Counting in Dynamic Graph Streams](CS-E-STRM-0014-Baseline-Deterministic-One-Pass-State-Bounds-December-21-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50689345262) |
| December 20, 2026 | `CS-H-OL-0086` (`whole`) | solved | [The Oblivious-Side Tight Bound for a Switch-Budget Adversary: Static Short-Horizon Minimax Bounds](CS-H-OL-0086-The-Oblivious-Side-Tight-Bound-For-A-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50606431537) |
| December 20, 2026 | `CS-H-FL-0002` (`whole`) | solved | [Privacy and Compression Trade-offs in Differentially Private Quantised Mean Estimation: Exact Asymptotic Gap of Poisson Private Representation](CS-H-FL-0002-Privacy-And-Compression-Trade-Offs-In-Differentially-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50615930203) |
| December 20, 2026 | `MATH-NT-NUM-0020` (`regime-n-up-to-40`) | partial | [Every Power of Two 2ⁿ (9 ≤ n ≤ 40) Contains the Digit 2 in Base 3](MATH-NT-NUM-0020-Powers-Of-Two-And-The-Digit-2-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Adapted from Formal Conjectures (Apache-2.0) and Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50602839841) |
| December 20, 2026 | `CS-J-FAIR-0048` (`whole`) | solved | [Explicit Pareto Frontier for Demographic Parity, Equalized Odds, and Accuracy Parity](CS-J-FAIR-0048-Explicit-Pareto-Frontier-For-DP-EO-Accuracy-December-20-2026/article.pdf) | Proof by @ShaoweiWangGZHU · Boundless Research formalization | [Verification log](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50600897342) |
<!-- PREPRINTS_INDEX:END -->

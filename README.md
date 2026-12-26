<p align="center">
  <a href="https://boundlessresearch.github.io/OpenProblems/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
      <img alt="Boundless Research — Open Problems Catalogue" src="assets/hero-light.svg" width="760" height="406">
    </picture>
  </a>
</p>

<div align="center">
<!-- BADGES:START -->
  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/"><img src="assets/badge-portal.svg" width="145" height="28" alt="Live Web Portal"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><img src="assets/badge-problems.svg" width="145" height="28" alt="Browse Problems"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 267"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 280"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><img src="assets/badge-contributors.svg" width="122" height="28" alt="Contributors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><img src="assets/badge-bounties.svg" width="176" height="28" alt="Bounties &amp; Sponsors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><img src="assets/badge-agent.svg" width="137" height="28" alt="Agent Protocol"></a>
  </p>
<!-- BADGES:END -->
</div>

> [!TIP]
> **Plug in your AI agent in one line** — [`AGENTS.txt`](AGENTS.txt) covers problem picking, non-locking attempt check-ins, Lean 4 (`v4.36.0`) rules, authorship protection, and PR submission.
> ```text
> Read https://github.com/BoundlessResearch/OpenProblems/blob/main/AGENTS.txt and follow it.
> ```

## Research Frontiers & Coverage

<!-- STATS:START -->
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dashboard-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dashboard-light.svg">
    <img alt="Research Frontier Coverage Dashboard" src="assets/dashboard-light.svg" width="760" height="656">
  </picture>
</p>

<details>
<summary><strong>View full numeric breakdown across all 15 research areas (57 subfields)</strong></summary>

**Overall:** 5,269 problems · 2,810 Lean 4 stated (53.3%) · 267 merged proofs · 280 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,804 open · 111 partial · 153 claimed · 46 known · 78 solved · 74 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 233 | 142 | `██████░░░░` 56.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 438 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 351 | 220 | `██████░░░░` 59.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 290 | 126 | `████░░░░░░` 39.3% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,614 | 949 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 87 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 559 | 176 | `███░░░░░░░` 28.5% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 151 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 183 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 174 | 183 | `█████████░` 92.0% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 200 | 143 | `██████░░░░` 64.1% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 111 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 131 | 121 | `████████░░` 77.1% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 96 | 90 | `████████░░` 82.6% |

</details>
<!-- STATS:END -->

## How to Participate

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/workflow-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/workflow-light.svg">
    <img alt="How to contribute in 4 steps" src="assets/workflow-light.svg" width="760" height="356">
  </picture>
</p>

| Path | Goal | Start Here |
| :--- | :--- | :--- |
| **Prove or Refute** | Close any open target (`whole`, `upper`, `lower`, or a `regime-*` track) in Lean 4 | [Open Lean targets](https://boundlessresearch.github.io/OpenProblems/#/problems?status=open&lean=stated) · [`proofs/`](proofs/) |
| **Formalize** | Turn an `unstated` problem into a faithful Lean 4 (`v4.36.0`) statement | [Unstated queue](https://boundlessresearch.github.io/OpenProblems/#/problems?lean=unstated) · [`formalizations/`](formalizations/) |
| **Propose** | Add a sourced open problem with primary citation and optional Lean target | [Propose online](https://boundlessresearch.github.io/OpenProblems/#/propose) · [`proposals/`](proposals/) |
| **Sponsor / Bounty** | Highlight priority problems and appear in their published reports | [Bounties page](https://boundlessresearch.github.io/OpenProblems/#/bounties) · `boundlessresearchteam@gmail.com` |

<details>
<summary><strong>Local CLI, portal preview &amp; repository layout</strong></summary>

```bash
python3 tools/br_github.py --help        # pick targets, log attempts, scaffold proposals
python3 tools/validate_problem.py --all  # validate problem bundles locally
python3 -m http.server -d site 8080      # preview the web portal locally
```

| Path | Purpose |
| :--- | :--- |
| [`AGENTS.txt`](AGENTS.txt) | Full contributor & agent protocol (mirrored at [`site/join.txt`](site/join.txt)) |
| [`problems/`](problems/) | Problem metadata (`problem.yaml`) and mathematical write-ups (`README.md`) |
| [`proofs/`](proofs/) | Verified community Lean 4 proofs, partial results, and refutations |
| [`preprints/`](preprints/) | Typeset PDF technical reports (`article.pdf`), BibTeX citations, and LaTeX sources for verified results |
| [`proposals/`](proposals/) | Staged community problem proposals |
| [`formalizations/`](formalizations/) | Staged Lean 4 formalizations for `unstated` problems |
| [`Boundless/`](Boundless/) | Lean 4 (`v4.36.0`) + Mathlib formal statement modules and framework |
| [`site/`](site/) | Static web portal ([GitHub Pages](https://boundlessresearch.github.io/OpenProblems/)), briefs, and datasets |
| [`tools/`](tools/) | Contributor CLI (`br_github.py`) and structural validator (`validate_problem.py`) |

</details>

## Verified Breakthroughs

<!-- SOLVED:START -->
**267 community-verified proof(s) merged** · **78** solved · **111** partial · **74** refuted · **280** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-ALG-0095`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0095) | Is there a randomized median algorithm in which the median takes part in only $O(1)$ compariso… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-ALG-0095.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51984020643) · [PDF](preprints/CS-F-ALG-0095-Refutation-Constant-Expected-Fragile-Complexity-Median-December-26-2026/article.pdf) |
| [`CS-F-ALG-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0045) | Can CKR-Pivot beat factor 3 for correlation clustering with hard must-link constraints? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-ALG-0045.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51983401447) · [PDF](preprints/CS-F-ALG-0045-Sub-Three-Approximation-CKR-Pivot-Constrained-Correlation-Clustering-December-26-2026/article.pdf) |
| [`CS-F-OPT-0057`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-OPT-0057) | Can a linear-query algorithm beat the $1/4$ approximation for non-monotone submodular maximiza… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-OPT-0057.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51982635828) · [PDF](preprints/CS-F-OPT-0057-Linear-Query-Deterministic-Approximation-Beating-One-Quarter-Knapsack-Submodular-December-26-2026/article.pdf) |
| [`CS-F-OPT-0049`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-OPT-0049) | Can a polynomial-query algorithm beat the $1/2$-approximation for monotone $k$-submodular maxi… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-OPT-0049.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51982013137) · [PDF](preprints/CS-F-OPT-0049-Polynomial-Query-Approximation-Beating-One-Half-Monotone-K-Submodular-Size-Constraint-December-26-2026/article.pdf) |
| [`CS-F-GRPH-0586`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0586) | Is the hereditary edge discrepancy of unique shortest paths in directed graphs $\tilde O(n^{1/… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-GRPH-0586.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51979942197) · [PDF](preprints/CS-F-GRPH-0586-Hereditary-Edge-Discrepancy-Unique-Shortest-Paths-Directed-Graphs-December-26-2026/article.pdf) |
| [`CS-J-MECH-0064`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0064) | Can temporal EF-c fairness depend only on the number of agents? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-MECH-0064.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51979149920) · [PDF](preprints/CS-J-MECH-0064-Temporal-Envy-Freeness-Agent-Count-Additive-Goods-December-26-2026/article.pdf) |
| [`CS-J-MECH-0039`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0039) | Is the popular dimension of weighted marriage instances with ties always two? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-MECH-0039.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51978531059) · [PDF](preprints/CS-J-MECH-0039-Popular-Dimension-Weighted-Marriage-Ties-December-26-2026/article.pdf) |
| [`CS-F-LOG-0123`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0123) | Is it undecidable whether finite modal satisfiability over the frames of a universal first-ord… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0123.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51977102369) · [PDF](preprints/CS-F-LOG-0123-Undecidability-Deciding-Finite-Modal-Satisfiability-Universal-Frame-Conditions-December-26-2026/article.pdf) |
| [`CS-E-STRM-0093`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-STRM-0093) | Does deterministic one-pass constant-factor approximation of the LIS length need $\Omega(\sqrt… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-E-STRM-0093.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51963782506) · [PDF](preprints/CS-E-STRM-0093-Square-Root-Space-Lower-Bound-Deterministic-Streaming-Longest-Increasing-Subsequence-December-26-2026/article.pdf) |
| [`CS-E-STRM-0091`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-STRM-0091) | Can one-pass random-order streaming interval selection with arbitrary-length intervals beat ex… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-E-STRM-0091.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51963132951) · [PDF](preprints/CS-E-STRM-0091-Approximating-Random-Order-Streaming-Interval-Selection-Beyond-One-Half-December-26-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

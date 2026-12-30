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
    <a href="https://boundlessresearch.github.io/OpenProblems/"><img src="https://img.shields.io/badge/Live%20Web%20Portal-6251cb?style=for-the-badge" alt="Live Web Portal"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><img src="https://img.shields.io/badge/Browse%20Problems-4a569c?style=for-the-badge" alt="Browse Problems"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%20378-1d7a47?style=for-the-badge" alt="Verified Proofs: 378"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%20369-1c4169?style=for-the-badge" alt="Preprints: 369"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><img src="https://img.shields.io/badge/Contributors-0f766e?style=for-the-badge" alt="Contributors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><img src="https://img.shields.io/badge/Bounties%20%26%20Sponsors-b7791f?style=for-the-badge" alt="Bounties & Sponsors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><img src="https://img.shields.io/badge/Agent%20Protocol-334155?style=for-the-badge" alt="Agent Protocol"></a>
  </p>
<!-- BADGES:END -->
</div>

> [!TIP]
> **Plug in your AI agent in one line** — [`AGENTS.txt`](AGENTS.txt) covers problem picking, PR-only submission rules, Lean 4 (`v4.36.0`) rules, authorship protection, and PR submission.
> ```text
> Read https://github.com/BoundlessResearch/OpenProblems/blob/main/AGENTS.txt and follow it.
> ```

## Research Frontiers & Coverage

<!-- STATS:START -->
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/dashboard-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/dashboard-light.svg">
    <img alt="Research Frontier Coverage Dashboard" src="assets/dashboard-light.svg" width="100%">
  </picture>
</p>

<details>
<summary><strong>View full numeric breakdown across all 15 research areas (57 subfields)</strong></summary>

**Overall:** 5,591 problems · 3,065 Lean 4 stated (54.8%) · 378 merged proofs · 369 preprints · 591 curated bundles · 456 `.lean` modules

**Status breakdown:** 5,017 open · 112 partial · 153 claimed · 46 known · 148 solved · 111 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 255 | 229 | 144 | `██████░░░░` 56.5% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 470 | 447 | 217 | `█████░░░░░` 46.2% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 401 | 376 | 238 | `██████░░░░` 59.4% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 346 | 311 | 137 | `████░░░░░░` 39.6% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,873 | 1,727 | 1,037 | `██████░░░░` 55.4% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 624 | 529 | 227 | `████░░░░░░` 36.4% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 260 | 189 | 149 | `██████░░░░` 57.3% |
| `math.NT` Number theory | Mathematics | 2 | 207 | 182 | 187 | `█████████░` 90.3% |
| `math.CO` Combinatorics | Mathematics | 2 | 240 | 212 | 157 | `███████░░░` 65.4% |
| `math.GE` Geometry | Mathematics | 1 | 135 | 120 | 107 | `████████░░` 79.3% |
| `math.AN` Analysis & probability | Mathematics | 2 | 181 | 154 | 139 | `████████░░` 76.8% |
| `math.AL` Algebra | Mathematics | 1 | 133 | 116 | 99 | `███████░░░` 74.4% |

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
python3 tools/br_github.py --help        # pick targets, scaffold proposals/formalizations, check Lean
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
**378 community-verified proof(s) merged** · **148** solved · **112** partial · **111** refuted · **369** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-CG-0086`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CG-0086) | Is the simplexwise distance distribution $\mathrm{SDD}(C;h)$, for some $2\le h\le n$, a comple… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CG-0086/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52751681601) · [PDF](preprints/CS-F-CG-0086-Simplexwise-Distance-Distribution-Completeness-December-30-2026/article.pdf) |
| [`CS-F-INFO-0074`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0074) | Does the second-order Reed–Muller code $\mathrm{RM}(2,m)$ contain minimal linear codes of dime… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0074/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52751283490) · [PDF](preprints/CS-F-INFO-0074-Minimal-Subcodes-Second-Order-Reed-Muller-Refutation-December-30-2026/article.pdf) |
| [`CS-F-GRPH-0084`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0084) | TxGraffiti Conjecture 3: independent domination versus saturation in regular graphs | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0084/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52691172461) · [PDF](preprints/CS-F-GRPH-0084-Refutation-TxGraffiti-Conjecture-3-Independent-Domination-Saturation-Regular-Graphs-December-30-2026/article.pdf) |
| [`CS-E-IR-0047`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-IR-0047) | Can every MaxSim late-interaction similarity be closely approximated by a sparse infinite-dime… | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-E-IR-0047.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52684083201) · [PDF](preprints/CS-E-IR-0047-Uniform-Sparse-Inner-Product-Approximation-MaxSim-Retrieval-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0045) | Minimal extra regret of online fairness over batch | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0045.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52683362620) · [PDF](preprints/CS-J-FAIR-0045-Exact-Finite-Horizon-Extra-Regret-Online-Fairness-Over-Batch-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0043`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0043) | Minimax characterization of the multi-task fairness frontier | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0043.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52683033695) · [PDF](preprints/CS-J-FAIR-0043-Minimax-Helly-Characterization-Multi-Task-Fairness-Pareto-Frontier-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0042`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0042) | Largest simultaneously satisfiable subset of fairness definitions | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0042.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52682753921) · [PDF](preprints/CS-J-FAIR-0042-Maximal-Satisfiable-Fairness-Subsets-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0041`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0041) | Compatibility region of individual and group fairness | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0041.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52682459492) · [PDF](preprints/CS-J-FAIR-0041-Individual-Group-Fairness-Compatibility-Pareto-Frontier-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0029`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0029) | Optimal randomization for multi-group and overlapping groups | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0029.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52682162145) · [PDF](preprints/CS-J-FAIR-0029-Optimal-Randomization-Multi-Group-Overlapping-Parity-December-30-2026/article.pdf) |
| [`CS-J-FAIR-0019`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0019) | Finite-sample correction to the DP accuracy trade-off | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-J-FAIR-0019.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52681887330) · [PDF](preprints/CS-J-FAIR-0019-Finite-Sample-Demographic-Parity-Accuracy-Tradeoff-December-30-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

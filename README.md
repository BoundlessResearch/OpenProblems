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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 378"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 374"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><img src="assets/badge-contributors.svg" width="122" height="28" alt="Contributors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><img src="assets/badge-bounties.svg" width="176" height="28" alt="Bounties &amp; Sponsors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><img src="assets/badge-agent.svg" width="137" height="28" alt="Agent Protocol"></a>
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
    <img alt="Research Frontier Coverage Dashboard" src="assets/dashboard-light.svg" width="760" height="656">
  </picture>
</p>

<details>
<summary><strong>View full numeric breakdown across all 15 research areas (57 subfields)</strong></summary>

**Overall:** 5,761 problems · 3,137 Lean 4 stated (54.5%) · 378 merged proofs · 374 preprints · 761 curated bundles · 528 `.lean` modules

**Status breakdown:** 5,187 open · 112 partial · 153 claimed · 46 known · 148 solved · 111 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 261 | 235 | 148 | `██████░░░░` 56.7% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 475 | 452 | 219 | `█████░░░░░` 46.1% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 426 | 401 | 251 | `██████░░░░` 58.9% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 359 | 324 | 143 | `████░░░░░░` 39.8% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,939 | 1,793 | 1,075 | `██████░░░░` 55.4% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 625 | 530 | 227 | `████░░░░░░` 36.3% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 263 | 192 | 151 | `██████░░░░` 57.4% |
| `math.NT` Number theory | Mathematics | 2 | 209 | 184 | 188 | `█████████░` 90.0% |
| `math.CO` Combinatorics | Mathematics | 2 | 246 | 218 | 160 | `███████░░░` 65.0% |
| `math.GE` Geometry | Mathematics | 1 | 143 | 128 | 108 | `████████░░` 75.5% |
| `math.AN` Analysis & probability | Mathematics | 2 | 203 | 176 | 140 | `███████░░░` 69.0% |
| `math.AL` Algebra | Mathematics | 1 | 146 | 129 | 100 | `███████░░░` 68.5% |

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
**378 community-verified proof(s) merged** · **148** solved · **112** partial · **111** refuted · **374** PDF preprint(s)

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

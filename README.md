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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 402"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 418"></a>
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

**Overall:** 6,063 problems · 3,292 Lean 4 stated (54.3%) · 402 merged proofs · 418 preprints · 1,063 curated bundles · 683 `.lean` modules

**Status breakdown:** 5,462 open · 112 partial · 155 claimed · 46 known · 168 solved · 116 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 262 | 236 | 148 | `██████░░░░` 56.5% |
| `cs.B` Computer Networks | Computer Science | 3 | 210 | 187 | 141 | `███████░░░` 67.1% |
| `cs.C` Network & Information Security | Computer Science | 3 | 480 | 456 | 219 | `█████░░░░░` 45.6% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 451 | 425 | 263 | `██████░░░░` 58.3% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 389 | 354 | 154 | `████░░░░░░` 39.6% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 2,078 | 1,926 | 1,159 | `██████░░░░` 55.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 630 | 518 | 229 | `████░░░░░░` 36.3% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 271 | 198 | 157 | `██████░░░░` 57.9% |
| `math.NT` Number theory | Mathematics | 2 | 228 | 203 | 202 | `█████████░` 88.6% |
| `math.CO` Combinatorics | Mathematics | 2 | 264 | 236 | 172 | `███████░░░` 65.2% |
| `math.GE` Geometry | Mathematics | 1 | 159 | 144 | 113 | `███████░░░` 71.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 226 | 199 | 147 | `███████░░░` 65.0% |
| `math.AL` Algebra | Mathematics | 1 | 158 | 141 | 102 | `██████░░░░` 64.6% |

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
**402 community-verified proof(s) merged** · **168** solved · **112** partial · **116** refuted · **418** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-INFO-0102`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0102) | Can the incidence-multiplicity bound be attainable for repair bandwidth but not repair I/O in… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0102/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52938215458) · [PDF](preprints/CS-F-INFO-0102-Separating-Repair-Bandwidth-Repair-IO-MDS-Array-Codes-December-31-2026/article.pdf) |
| [`CS-H-AI-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-AI-0009) | Do the wheel and the star have the same God number in the transposition puzzle? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-AI-0009/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52938036226) · [PDF](preprints/CS-H-AI-0009-Equality-Wheel-Star-God-Numbers-Transposition-Puzzle-December-31-2026/article.pdf) |
| [`CS-D-VER-0103`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-VER-0103) | Completeness of the Ben-Amram et al. (2019) Algorithm for Monotone Polyhedral Recurrent Sets | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-VER-0103/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52938139953) · [PDF](preprints/CS-D-VER-0103-Refuting-Completeness-Ben-Amram-Algorithm-Monotone-Polyhedral-Recurrent-Sets-December-31-2026/article.pdf) |
| [`CS-F-GRPH-0655`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0655) | Main Degree-(k+1) Lower Bound Conjecture for Minimal k-Extendable Bipartite Graphs | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0655/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52937914112) · [PDF](preprints/CS-F-GRPH-0655-Refuting-Degree-Lower-Bound-Conjecture-Minimal-k-Extendable-Bipartite-Graphs-December-31-2026/article.pdf) |
| [`CS-J-MECH-0166`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0166) | Bid Monotonicity (MID <= 1) for Vickrey-Nearest Core-Selecting Auctions | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0166/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52937855055) · [PDF](preprints/CS-J-MECH-0166-Refuting-Bid-Monotonicity-Vickrey-Nearest-Core-Selecting-Auctions-December-31-2026/article.pdf) |
| [`CS-C-CRYP-0049`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-CRYP-0049) | Is the distance of a vectorial Boolean function to affine maps a CCZ invariant? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-CRYP-0049/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52915523351) · [PDF](preprints/CS-C-CRYP-0049-Refuting-CCZ-Invariance-Affine-Distance-Vectorial-Boolean-Functions-December-31-2026/article.pdf) |
| [`CS-H-CI-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0018) | Finite-sample sharp bounds for the ATE in the unconditional framework | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0018.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52912312079) · [PDF](preprints/CS-H-CI-0018-Finite-Sample-Sharp-Bounds-Unconditional-Average-Treatment-Effect-December-31-2026/article.pdf) |
| [`CS-H-CI-0007`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0007) | Minimax rate of marginal (unconditional) distributional treatment effects | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0007.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52912334081) · [PDF](preprints/CS-H-CI-0007-Minimax-Rates-Marginal-Distributional-Treatment-Effects-December-31-2026/article.pdf) |
| [`CS-H-CI-0076`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0076) | Width minimisation of sharp bounds for distributional effects | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0076.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52912220866) · [PDF](preprints/CS-H-CI-0076-Width-Minimization-Sharp-Bounds-Distributional-Treatment-Effects-December-31-2026/article.pdf) |
| [`CS-H-CI-0040`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0040) | Minimax rate of the ATE with mismeasured covariates and no validation data | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0040.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52912275974) · [PDF](preprints/CS-H-CI-0040-Minimax-Rate-Average-Treatment-Effect-Mismeasured-Covariates-December-31-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 452"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 470"></a>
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

**Overall:** 6,422 problems · 3,317 Lean 4 stated (51.7%) · 452 merged proofs · 470 preprints · 1,422 curated bundles · 711 `.lean` modules

**Status breakdown:** 5,771 open · 112 partial · 155 claimed · 46 known · 211 solved · 123 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 312 | 270 | 164 | `█████░░░░░` 52.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 252 | 229 | 141 | `██████░░░░` 56.0% |
| `cs.C` Network & Information Security | Computer Science | 3 | 525 | 498 | 219 | `████░░░░░░` 41.7% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 475 | 446 | 267 | `██████░░░░` 56.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 408 | 370 | 157 | `████░░░░░░` 38.5% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 2,127 | 1,964 | 1,159 | `█████░░░░░` 54.5% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 117 | 106 | 49 | `████░░░░░░` 41.9% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 674 | 554 | 232 | `███░░░░░░░` 34.4% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 169 | 162 | 37 | `██░░░░░░░░` 21.9% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 284 | 208 | 157 | `██████░░░░` 55.3% |
| `math.NT` Number theory | Mathematics | 2 | 237 | 212 | 202 | `█████████░` 85.2% |
| `math.CO` Combinatorics | Mathematics | 2 | 273 | 243 | 171 | `██████░░░░` 62.6% |
| `math.GE` Geometry | Mathematics | 1 | 166 | 151 | 113 | `███████░░░` 68.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 240 | 212 | 147 | `██████░░░░` 61.2% |
| `math.AL` Algebra | Mathematics | 1 | 163 | 146 | 102 | `██████░░░░` 62.6% |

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
**452 community-verified proof(s) merged** · **211** solved · **112** partial · **123** refuted · **470** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-A-SYS-0047`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-SYS-0047) | Optimal Experimental Design and Sample Complexity for Multi-Budget Mixed-Precision Allocation… | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-A-SYS-0047/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53307999918) · [PDF](preprints/CS-A-SYS-0047-Optimal-Experimental-Design-Sample-Complexity-Mixed-Precision-VLA-Calibration-January-2-2027/article.pdf) |
| [`CS-H-CR-0032`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0032) | Can the expected regret against the best robust classifier be bounded by O(sqrt((L_U+1) T)), e… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0032/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53301303874) · [PDF](preprints/CS-H-CR-0032-Optimal-Square-Root-Regret-Without-Logarithmic-Overhead-Agnostic-Robust-Online-Learning-January-2-2027/article.pdf) |
| [`CS-H-CR-0025`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0025) | Can labeled samples alone identify a reweighting with near-optimal disagreement guarantees for… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0025/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53300919385) · [PDF](preprints/CS-H-CR-0025-Certifying-Test-Time-Labels-Labeled-Sample-Only-Distribution-Reweighting-January-2-2027/article.pdf) |
| [`CS-H-CR-0043`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0043) | Does a specified two-channel, 3×3 orthogonality-penalty problem have a positive-loss local min… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0043/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53299883579) · [PDF](preprints/CS-H-CR-0043-Existence-Positive-Loss-Spurious-Local-Minimum-Two-Channel-3x3-Square-Convolution-January-2-2027/article.pdf) |
| [`CS-H-CR-0042`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0042) | For arbitrary three-class Borel data on that torus, does finite robust cross-entropy attain it… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0042/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53299029493) · [PDF](preprints/CS-H-CR-0042-Existence-Borel-Attainment-Finite-Robust-Cross-Entropy-Minimizers-Three-Class-Flat-Two-Torus-January-2-2027/article.pdf) |
| [`CS-F-CPLX-0387`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CPLX-0387) | Does the Smarandache primitive number $S_2(k)$ equal the maximum full-clause count $FCH(k)$ of… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CPLX-0387/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53299043752) · [PDF](preprints/CS-F-CPLX-0387-Equality-Smarandache-Primitive-Number-Maximum-Full-Clause-Count-Unsatisfiable-Hitting-Clause-Sets-January-2-2027/article.pdf) |
| [`CS-H-CR-0037`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0037) | Can a spectrally constrained GroupSort2 network exactly reproduce a spectrally constrained thr… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0037/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53298895359) · [PDF](preprints/CS-H-CR-0037-Impossibility-Exact-Reproduction-Three-Piece-Spline-By-Spectral-GroupSort2-January-2-2027/article.pdf) |
| [`CS-H-CR-0039`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0039) | Do interval classifiers attain the population-optimal Euclidean robust risk for three collinea… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0039/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53298180971) · [PDF](preprints/CS-H-CR-0039-Optimality-Interval-Classifiers-Population-Euclidean-Robust-Risk-Three-Collinear-Gaussians-January-2-2027/article.pdf) |
| [`CS-C-PRIV-0170`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0170) | Is there a pure $\varepsilon$-DP continual histogram algorithm with decoupled $\tilde O(d+\log… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0170/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53297659241) · [PDF](preprints/CS-C-PRIV-0170-Impossibility-Decoupled-Additive-Error-Pure-DP-Continual-Histograms-January-2-2027/article.pdf) |
| [`MATH-CO-COMB-0180`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0180) | Do infinitely many connected graphs satisfy $\chi_{la}(G[H])=\chi_{la}(G)\chi_{la}(H)=\chi(G)\… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-COMB-0180/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53297012409) · [PDF](preprints/MATH-CO-COMB-0180-Infinitely-Many-Connected-Graphs-Local-Antimagic-Chromatic-Lexicographic-Product-January-2-2027/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

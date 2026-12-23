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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%2065-1d7a47?style=for-the-badge" alt="Verified Proofs: 65"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%2064-1c4169?style=for-the-badge" alt="Preprints: 64"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><img src="https://img.shields.io/badge/Contributors-0f766e?style=for-the-badge" alt="Contributors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><img src="https://img.shields.io/badge/Bounties%20%26%20Sponsors-b7791f?style=for-the-badge" alt="Bounties & Sponsors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><img src="https://img.shields.io/badge/Agent%20Protocol-334155?style=for-the-badge" alt="Agent Protocol"></a>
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
    <img alt="Research Frontier Coverage Dashboard" src="assets/dashboard-light.svg" width="100%">
  </picture>
</p>

<details>
<summary><strong>View full numeric breakdown across all 15 research areas (57 subfields)</strong></summary>

**Overall:** 5,186 problems · 2,760 Lean 4 stated (53.2%) · 65 merged proofs · 64 preprints · 186 curated bundles · 122 `.lean` modules

**Status breakdown:** 4,922 open · 2 partial · 165 claimed · 30 known · 38 solved · 26 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 145 | `██████░░░░` 57.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 195 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 444 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 364 | 353 | 214 | `██████░░░░` 58.8% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 311 | 291 | 123 | `████░░░░░░` 39.5% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,706 | 1,637 | 913 | `█████░░░░░` 53.5% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 612 | 573 | 174 | `███░░░░░░░` 28.4% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 226 | 201 | 121 | `█████░░░░░` 53.5% |
| `math.NT` Number theory | Mathematics | 2 | 197 | 181 | 182 | `█████████░` 92.4% |
| `math.CO` Combinatorics | Mathematics | 2 | 219 | 212 | 145 | `███████░░░` 66.2% |
| `math.GE` Geometry | Mathematics | 1 | 122 | 119 | 96 | `████████░░` 78.7% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 117 | `████████░░` 79.1% |
| `math.AL` Algebra | Mathematics | 1 | 105 | 95 | 87 | `████████░░` 82.9% |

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
**65 community-verified proof(s) merged** · **38** solved · **2** partial · **26** refuted · **64** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-FL-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0018) | The Noise Floor of Delayed, Partially Participating Minibatch SGD under Heterogeneous Compute | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0018/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51287010087) · [PDF](preprints/CS-H-FL-0018-Exact-H2-Noise-Floor-Finiteness-Threshold-Delayed-Minibatch-SGD-December-23-2026/article.pdf) |
| [`CS-F-CPLX-0362`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CPLX-0362) | Is there a $2n$ probabilistic algebraic communication lower bound for the inner-product proble… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-CPLX-0362.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51250742229) · [PDF](preprints/CS-F-CPLX-0362-Exact-2n-Algebraic-Communication-Lower-Bounds-Inner-Product-December-23-2026/article.pdf) |
| [`CS-J-MECH-0134`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0134) | Are weighted envy-freeability and $\mathrm{WEF}(1,1)$ compatible for $n\ge 3$ additive agents? | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-MECH-0134.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51217021582) · [PDF](preprints/CS-J-MECH-0134-Incompatibility-Weighted-Envy-Freeability-WEF11-Three-Agents-December-23-2026/article.pdf) |
| [`CS-F-LOG-0157`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0157) | Does van Benthem's preservation theorem for surjective bounded morphisms fail over finite fram… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0157.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51216349165) · [PDF](preprints/CS-F-LOG-0157-Failure-van-Benthem-Preservation-Surjective-Bounded-Morphisms-Finite-Frames-December-23-2026/article.pdf) |
| [`CS-H-FL-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0009) | Delayed Gradient Descent: Exact Spectral Characterisation, Optimal Stepsize, and the Cost of S… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0009/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51203096449) · [PDF](preprints/CS-H-FL-0009-Exact-Stability-Threshold-Delayed-Gradient-Descent-December-23-2026/article.pdf) |
| [`CS-B-NET-0071`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-NET-0071) | Does a constant speedup make multirate Clos networks with unboundedly many stages rearrangeabl… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-NET-0071.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51140869838) · [PDF](preprints/CS-B-NET-0071-Constant-Speedup-Rearrangeably-Nonblocking-Multirate-Clos-Networks-December-22-2026/article.pdf) |
| [`CS-J-FAIR-0044`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0044) | Fair conformal prediction beyond coverage | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0044/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51108570818) · [PDF](preprints/CS-J-FAIR-0044-Optimal-Level-Set-Predictors-Equalized-Coverage-Fair-Conformal-Prediction-December-22-2026/article.pdf) |
| [`CS-J-FAIR-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0009) | Adversarial robustness for structured and sequential fairness | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0009/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51028413460) · [PDF](preprints/CS-J-FAIR-0009-Invariance-Constrained-Fair-Regressors-Additive-Label-Noise-December-22-2026/article.pdf) |
| [`CS-H-FL-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0013) | Wall-Clock Complexity under Heterogeneous Compute: the Order Statistic Replaces the Slowest Wo… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0013/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51020224141) · [PDF](preprints/CS-H-FL-0013-Exact-Order-Statistic-Wall-Clock-Complexity-Heterogeneous-Workers-December-22-2026/article.pdf) |
| [`CS-J-FAIR-0023`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0023) | Multi-group and overlapping-group fairness: rates and structure | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0023/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51000341122) · [PDF](preprints/CS-J-FAIR-0023-Convex-Piecewise-Linear-Optimization-Multi-Group-Demographic-Parity-December-22-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

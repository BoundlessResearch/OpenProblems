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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="184" height="28" alt="Verified Proofs: 73"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="137" height="28" alt="Preprints: 72"></a>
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

**Overall:** 5,226 problems · 2,791 Lean 4 stated (53.4%) · 73 merged proofs · 72 preprints · 226 curated bundles · 153 `.lean` modules

**Status breakdown:** 4,954 open · 5 partial · 165 claimed · 31 known · 40 solved · 28 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 145 | `██████░░░░` 57.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 195 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 444 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 368 | 357 | 215 | `██████░░░░` 58.4% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 318 | 298 | 127 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,720 | 1,651 | 929 | `█████░░░░░` 54.0% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 615 | 573 | 177 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 229 | 200 | 123 | `█████░░░░░` 53.7% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 182 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 221 | 214 | 146 | `███████░░░` 66.1% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 120 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 151 | 135 | 118 | `████████░░` 78.1% |
| `math.AL` Algebra | Mathematics | 1 | 106 | 96 | 87 | `████████░░` 82.1% |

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
**73 community-verified proof(s) merged** · **40** solved · **5** partial · **28** refuted · **72** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-CR-0033`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CR-0033) | If the family of possible perturbation graphs has Littlestone dimension l, and every member gi… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-CR-0033/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51495201853) · [PDF](preprints/CS-H-CR-0033-Refutation-Polynomial-Mistake-Bounds-Perturbation-Graph-Littlestone-Dimension-December-24-2026/article.pdf) |
| [`CS-J-MECH-0102`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0102) | Is there a 2-balanced sequence of permutations for every $n$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0102/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51495164686) · [PDF](preprints/CS-J-MECH-0102-Refutation-Two-Balanced-Permutation-Sequences-Riesz-Product-Discrepancy-December-24-2026/article.pdf) |
| [`MATH-NT-AC-0039`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-AC-0039) | The smallest set in $\mathbb Z/p\mathbb Z$ with no unique sum: is $m(p)\gg(\log p)^2$? (Green'… | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-NT-AC-0039.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51493609717) · [PDF](preprints/MATH-NT-AC-0039-Logarithmic-Lower-Bound-No-Unique-Sums-Prime-Cyclic-Groups-December-24-2026/article.pdf) |
| [`CS-H-OL-0017`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0017) | The optimal swap regret for experts and finite-arm learners | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-OL-0017.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51487523186) · [PDF](preprints/CS-H-OL-0017-Hidden-Arm-Lower-Bound-Swap-Regret-Bandit-Feedback-December-24-2026/article.pdf) |
| [`CS-H-RS-0004`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-RS-0004) | The ε-Floor: Separating Information-Theoretic Impossibility from Statistical-Computational Obs… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-RS-0004/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51346560074) · [PDF](preprints/CS-H-RS-0004-Exact-Huber-Contamination-Indistinguishability-Threshold-Gaussian-Mean-December-23-2026/article.pdf) |
| [`CS-J-FAIR-0026`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0026) | Lower bounds for federated fairness | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0026/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51341703200) · [PDF](preprints/CS-J-FAIR-0026-Sub-Gaussian-Upper-Bound-Plug-In-Worst-Client-Risk-Bias-Federated-Fairness-December-23-2026/article.pdf) |
| [`CS-J-FAIR-0017`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0017) | The general-$\Delta$ cost function of demographic parity | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0017/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51336467735) · [PDF](preprints/CS-J-FAIR-0017-Exact-Closed-Form-Cost-Demographic-Parity-Two-Point-Populations-December-23-2026/article.pdf) |
| [`CS-J-FAIR-0015`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0015) | Joint minimax rate for fairness and differential privacy | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0015/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51336449202) · [PDF](preprints/CS-J-FAIR-0015-Posterior-Shrinkage-Monotonicity-Demographic-Parity-Cost-Randomized-Response-December-23-2026/article.pdf) |
| [`CS-H-FL-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0018) | The Noise Floor of Delayed, Partially Participating Minibatch SGD under Heterogeneous Compute | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0018/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51287010087) · [PDF](preprints/CS-H-FL-0018-Exact-H2-Noise-Floor-Finiteness-Threshold-Delayed-Minibatch-SGD-December-23-2026/article.pdf) |
| [`CS-F-CPLX-0362`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CPLX-0362) | Is there a $2n$ probabilistic algebraic communication lower bound for the inner-product proble… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-CPLX-0362.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51250742229) · [PDF](preprints/CS-F-CPLX-0362-Exact-2n-Algebraic-Communication-Lower-Bounds-Inner-Product-December-23-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

<p align="center">
  <a href="https://boundlessresearch.github.io/OpenProblems/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
      <img alt="Boundless Research — Open Problems Catalogue" src="assets/hero-light.svg" width="100%">
    </picture>
  </a>
</p>

<div align="center">
<!-- BADGES:START -->
  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/"><img src="https://img.shields.io/badge/Live%20Web%20Portal-6251cb?style=for-the-badge" alt="Live Web Portal"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><img src="https://img.shields.io/badge/Browse%20Problems-4a569c?style=for-the-badge" alt="Browse Problems"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%2042-1d7a47?style=for-the-badge" alt="Verified Proofs: 42"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%2037-1c4169?style=for-the-badge" alt="Preprints: 37"></a>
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

**Overall:** 5,068 problems · 2,682 Lean 4 stated (52.9%) · 42 merged proofs · 37 preprints · 68 curated bundles · 44 `.lean` modules

**Status breakdown:** 4,827 open · 2 partial · 165 claimed · 30 known · 21 solved · 20 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 144 | `██████░░░░` 57.4% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 196 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 448 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 336 | 325 | 209 | `██████░░░░` 62.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 292 | 272 | 114 | `████░░░░░░` 39.0% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,658 | 1,592 | 862 | `█████░░░░░` 52.0% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 608 | 574 | 170 | `███░░░░░░░` 28.0% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 225 | 209 | 120 | `█████░░░░░` 53.3% |
| `math.NT` Number theory | Mathematics | 2 | 191 | 175 | 181 | `█████████░` 94.8% |
| `math.CO` Combinatorics | Mathematics | 2 | 213 | 207 | 140 | `███████░░░` 65.7% |
| `math.GE` Geometry | Mathematics | 1 | 117 | 114 | 96 | `████████░░` 82.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 116 | `████████░░` 78.4% |
| `math.AL` Algebra | Mathematics | 1 | 104 | 94 | 87 | `████████░░` 83.7% |

</details>
<!-- STATS:END -->

## How to Participate

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/workflow-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/workflow-light.svg">
    <img alt="How to contribute in 4 steps" src="assets/workflow-light.svg" width="100%">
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
**42 community-verified proof(s) merged** · **21** solved · **2** partial · **20** refuted · **37** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-J-FAIR-0014`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0014) | Exact cost of demographic parity and the descriptive power of alignment | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0014/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50783349177) · [PDF](preprints/CS-J-FAIR-0014-Exact-Extremal-Cost-Of-Demographic-Parity-December-21-2026/article.pdf) |
| [`CS-H-FL-0011`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0011) | Error Feedback, Delay, and Exact Residual Floors in Scalar Quadratic Models | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0011/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50782447396) · [PDF](preprints/CS-H-FL-0011-Exact-Endpoint-Telescoping-Identity-For-Error-Feedback-Iterates-December-21-2026/article.pdf) |
| [`CS-E-DB-0087`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DB-0087) | Are the finite and unrestricted implication problems for functional dependencies together with… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-DB-0087.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50782128677) · [PDF](preprints/CS-E-DB-0087-Undecidability-Of-Unrestricted-Implication-Functional-Dependencies-Independence-December-21-2026/article.pdf) |
| [`CS-J-MECH-0133`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0133) | Is there an $\Omega(\sqrt n)$ lower bound for randomized strategyproof minimum-utility obnoxio… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0133.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50773594366) · [PDF](preprints/CS-J-MECH-0133-Refuting-Square-Root-Lower-Bound-Obnoxious-Facility-Location-December-21-2026/article.pdf) |
| [`CS-J-FAIR-0004`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0004) | Risk--utility Pareto frontier for Fair Risk Control | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0004/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50768580254) · [PDF](preprints/CS-J-FAIR-0004-Product-Box-Risk-Utility-Frontier-Multi-Group-Fair-Risk-Control-December-21-2026/article.pdf) |
| [`CS-E-DM-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DM-0013) | Does Greedy++ find a $(1+O(1/\sqrt T))$-approximate densest subgraph after $T$ passes? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-DM-0013.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50761300858) · [PDF](preprints/CS-E-DM-0013-Refutation-Of-Graph-Independent-Iterative-Peeling-Convergence-December-21-2026/article.pdf) |
| [`CS-H-LT-0033`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-LT-0033) | Is the noiseless query complexity of geometric sorting from counterexamples $O(d\log n)$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-LT-0033.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50752955321) · [PDF](preprints/CS-H-LT-0033-Refuting-Geometric-Sorting-Counterexamples-Bound-December-21-2026/article.pdf) |
| [`CS-A-SYS-0039`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-SYS-0039) | Random access in DNA storage: are the optimal expected sample complexities $T_{\max}(q,n,k)$ a… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-SYS-0039.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50752196684) · [PDF](preprints/CS-A-SYS-0039-Refuting-DNA-Random-Access-Monotonicity-December-21-2026/article.pdf) |
| [`CS-F-ALG-0091`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0091) | Salamon–Galpin conjecture: is the workload-dependent series-parallel slowdown at most $4/3$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0091.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50752151086) · [PDF](preprints/CS-F-ALG-0091-Refuting-Four-Thirds-Series-Parallel-Slowdown-Conjecture-December-21-2026/article.pdf) |
| [`CS-B-WIRE-0019`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-WIRE-0019) | Channel-hopping sequences with maximum rendezvous diversity and period $(1+o(1))N^2$ | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-B-WIRE-0019.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50733831364) · [PDF](preprints/CS-B-WIRE-0019-Channel-Hopping-Sequences-With-Maximum-Rendezvous-Diversity-December-21-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

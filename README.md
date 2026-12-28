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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 294"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 313"></a>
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

**Overall:** 5,389 problems · 2,895 Lean 4 stated (53.7%) · 294 merged proofs · 313 preprints · 389 curated bundles · 285 `.lean` modules

**Status breakdown:** 4,898 open · 112 partial · 153 claimed · 46 known · 91 solved · 86 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 227 | 140 | `██████░░░░` 55.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 464 | 441 | 216 | `█████░░░░░` 46.6% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 379 | 356 | 224 | `██████░░░░` 59.1% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 325 | 294 | 126 | `████░░░░░░` 38.8% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,796 | 1,667 | 984 | `█████░░░░░` 54.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 50 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 557 | 187 | `███░░░░░░░` 30.0% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 237 | 186 | 129 | `█████░░░░░` 54.4% |
| `math.NT` Number theory | Mathematics | 2 | 201 | 176 | 184 | `█████████░` 91.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 230 | 206 | 149 | `██████░░░░` 64.8% |
| `math.GE` Geometry | Mathematics | 1 | 128 | 116 | 100 | `████████░░` 78.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 173 | 146 | 132 | `████████░░` 76.3% |
| `math.AL` Algebra | Mathematics | 1 | 116 | 101 | 96 | `████████░░` 82.8% |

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
**294 community-verified proof(s) merged** · **91** solved · **112** partial · **86** refuted · **313** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-CI-0089`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0089) | Joint rate for text-based effects with error-prone treatment representation and outcome annota… | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0089.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207941544) · [PDF](preprints/CS-H-CI-0089-Joint-Minimax-Rates-Text-Effects-Representation-Annotation-Errors-December-28-2026/article.pdf) |
| [`CS-H-CI-0086`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0086) | Minimax rate for a latent text treatment feature | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0086.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207952108) · [PDF](preprints/CS-H-CI-0086-Minimax-Risk-Rate-Latent-Text-Treatment-Feature-December-28-2026/article.pdf) |
| [`CS-H-CI-0100`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0100) | Transportability of causal effects estimated on synthetic data | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0100.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207924162) · [PDF](preprints/CS-H-CI-0100-Sharp-Duality-Bounds-Vertex-Attainment-Transporting-Causal-Effects-Synthetic-Data-December-28-2026/article.pdf) |
| [`CS-H-CI-0098`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0098) | Deciding the knowledge / reasoning / prior decomposition of LLM causal ability | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0098.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207899639) · [PDF](preprints/CS-H-CI-0098-Exact-Audit-Complexity-Factor-Decomposition-Confounder-Judgments-Causal-Evaluations-December-28-2026/article.pdf) |
| [`MATH-AL-ALGB-0090`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0090) | Do multiranks determine the linearization of a persistence set over a finite poset (Thomas's m… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AL-ALGB-0090/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52203879710) · [PDF](preprints/MATH-AL-ALGB-0090-Refutation-Thomas-Multirank-Conjecture-Star-Poset-December-28-2026/article.pdf) |
| [`MATH-AN-AN-0083`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-AN-0083) | For $r>2$, do the Grafakos–Park Sobolev conditions suffice for multilinear Hörmander multiplie… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AN-AN-0083/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52203898639) · [PDF](preprints/MATH-AN-AN-0083-Refutation-Grafakos-Park-Sobolev-Conditions-Large-R-December-28-2026/article.pdf) |
| [`CS-H-CI-0099`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0099) | Quantifying LLM causal capability: knowledge, reasoning and prior | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0099.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52200439017) · [PDF](preprints/CS-H-CI-0099-Separating-Knowledge-Reasoning-Prior-Causal-Question-Answering-December-28-2026/article.pdf) |
| [`CS-A-DIST-0020`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0020) | Constant-round short ID generation by anonymous broadcast near the threshold, unknown p | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0020/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52198003934) · [PDF](preprints/CS-A-DIST-0020-Impossibility-Constant-Round-Short-Anonymous-Identifiers-Unknown-Density-December-28-2026/article.pdf) |
| [`CS-J-CB-0033`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-CB-0033) | Is the singular locus of the $n$-compartment catenary model given by $a_{12}^{n-1}\prod_{j=2}^… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-CB-0033/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52193909092) · [PDF](preprints/CS-J-CB-0033-Exact-Monomial-Formula-Singular-Locus-Catenary-Model-December-28-2026/article.pdf) |
| [`MATH-AL-ALGB-0025`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0025) | Kourovka 21.31: are regular subgroups of the holomorph of a finite soluble group soluble? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AL-ALGB-0025/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52180346372) · [PDF](preprints/MATH-AL-ALGB-0025-Refutation-Byott-Conjecture-Holomorph-Regular-Subgroups-December-28-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

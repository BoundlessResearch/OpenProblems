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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%20300-1d7a47?style=for-the-badge" alt="Verified Proofs: 300"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%20321-1c4169?style=for-the-badge" alt="Preprints: 321"></a>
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

**Overall:** 5,396 problems · 2,898 Lean 4 stated (53.7%) · 300 merged proofs · 321 preprints · 396 curated bundles · 288 `.lean` modules

**Status breakdown:** 4,900 open · 112 partial · 153 claimed · 46 known · 95 solved · 87 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 253 | 229 | 142 | `██████░░░░` 56.1% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 466 | 443 | 216 | `█████░░░░░` 46.4% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 379 | 356 | 224 | `██████░░░░` 59.1% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 326 | 295 | 126 | `████░░░░░░` 38.7% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,797 | 1,667 | 984 | `█████░░░░░` 54.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 50 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 554 | 187 | `███░░░░░░░` 30.0% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 237 | 186 | 129 | `█████░░░░░` 54.4% |
| `math.NT` Number theory | Mathematics | 2 | 201 | 176 | 184 | `█████████░` 91.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 230 | 206 | 149 | `██████░░░░` 64.8% |
| `math.GE` Geometry | Mathematics | 1 | 128 | 116 | 100 | `████████░░` 78.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 174 | 147 | 133 | `████████░░` 76.4% |
| `math.AL` Algebra | Mathematics | 1 | 116 | 100 | 96 | `████████░░` 82.8% |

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
**300 community-verified proof(s) merged** · **95** solved · **112** partial · **87** refuted · **321** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-INFO-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0013) | The largest binary code of length 17 and minimum distance 6 | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0013/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52293541355) · [PDF](preprints/CS-F-INFO-0013-Refutation-Sharpness-Bound-Binary-Codes-Length-Seventeen-Distance-Six-December-28-2026/article.pdf) |
| [`CS-H-LT-0041`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-LT-0041) | Does the O(k/n) estimation rate hold for every data-dependent k-heavy-hitter neighborhood even… | `whole` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-H-LT-0041.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52260131232) · [PDF](preprints/CS-H-LT-0041-Linear-Multiplicity-Estimation-Rate-Heavy-Hitter-Neighborhood-Events-December-28-2026/article.pdf) |
| [`MATH-AL-ALGB-0019`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0019) | Do numerical semigroups with four generators and multiplicity $m$ have at most $\lfloor2+2\sqr… | `regime-small-m` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AL-ALGB-0019.regime-small-m.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52256659002) · [PDF](preprints/MATH-AL-ALGB-0019-Minimal-Relations-Four-Generated-Numerical-Semigroups-Small-Multiplicities-December-28-2026/article.pdf) |
| [`CS-D-LANG-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0018) | Do Szykuła's automata $A_k$ need words of length $4n/3$ to compress a state with another? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0018/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52256631408) |
| [`CS-H-LT-0042`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-LT-0042) | Can the compactness gap for agnostic transductive learning with improper metric losses exceed… | `whole` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-H-LT-0042.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52240691826) · [PDF](preprints/CS-H-LT-0042-Sample-Size-Compactness-Gap-Agnostic-Transductive-Learning-December-28-2026/article.pdf) |
| [`CS-H-RL-0081`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-RL-0081) | Do $s$-rectangular robust MDPs satisfy subgradient dominance, so that projected subgradient de… | `whole` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-H-RL-0081.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52239657124) · [PDF](preprints/CS-H-RL-0081-Subgradient-Dominance-State-Rectangular-Robust-Markov-Decision-Processes-December-28-2026/article.pdf) |
| [`CS-H-CI-0089`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0089) | Joint rate for text-based effects with error-prone treatment representation and outcome annota… | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0089.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207941544) · [PDF](preprints/CS-H-CI-0089-Joint-Minimax-Rates-Text-Effects-Representation-Annotation-Errors-December-28-2026/article.pdf) |
| [`CS-H-CI-0086`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0086) | Minimax rate for a latent text treatment feature | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0086.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207952108) · [PDF](preprints/CS-H-CI-0086-Minimax-Risk-Rate-Latent-Text-Treatment-Feature-December-28-2026/article.pdf) |
| [`CS-H-CI-0100`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0100) | Transportability of causal effects estimated on synthetic data | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0100.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207924162) · [PDF](preprints/CS-H-CI-0100-Sharp-Duality-Bounds-Vertex-Attainment-Transporting-Causal-Effects-Synthetic-Data-December-28-2026/article.pdf) |
| [`CS-H-CI-0098`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0098) | Deciding the knowledge / reasoning / prior decomposition of LLM causal ability | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0098.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52207899639) · [PDF](preprints/CS-H-CI-0098-Exact-Audit-Complexity-Factor-Decomposition-Confounder-Judgments-Causal-Evaluations-December-28-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

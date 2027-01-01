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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 412"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 436"></a>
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

**Overall:** 6,240 problems · 3,293 Lean 4 stated (52.8%) · 412 merged proofs · 436 preprints · 1,240 curated bundles · 684 `.lean` modules

**Status breakdown:** 5,629 open · 112 partial · 155 claimed · 46 known · 174 solved · 120 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 288 | 262 | 148 | `█████░░░░░` 51.4% |
| `cs.B` Computer Networks | Computer Science | 3 | 232 | 209 | 141 | `██████░░░░` 60.8% |
| `cs.C` Network & Information Security | Computer Science | 3 | 505 | 480 | 219 | `████░░░░░░` 43.4% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 461 | 435 | 263 | `██████░░░░` 57.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 396 | 359 | 154 | `████░░░░░░` 38.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 2,100 | 1,943 | 1,160 | `██████░░░░` 55.2% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 107 | 96 | 49 | `█████░░░░░` 45.8% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 652 | 540 | 229 | `████░░░░░░` 35.1% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 163 | 156 | 37 | `██░░░░░░░░` 22.7% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 278 | 205 | 157 | `██████░░░░` 56.5% |
| `math.NT` Number theory | Mathematics | 2 | 233 | 208 | 202 | `█████████░` 86.7% |
| `math.CO` Combinatorics | Mathematics | 2 | 266 | 237 | 172 | `██████░░░░` 64.7% |
| `math.GE` Geometry | Mathematics | 1 | 163 | 148 | 113 | `███████░░░` 69.3% |
| `math.AN` Analysis & probability | Mathematics | 2 | 234 | 206 | 147 | `██████░░░░` 62.8% |
| `math.AL` Algebra | Mathematics | 1 | 162 | 145 | 102 | `██████░░░░` 63.0% |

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
**412 community-verified proof(s) merged** · **174** solved · **112** partial · **120** refuted · **436** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-E-STRM-0114`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-STRM-0114) | Deterministic Streaming Space Lower Bound Omega(k log(n/k)) for Identity-Only Heavy Hitters | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-STRM-0114/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53131319833) · [PDF](preprints/CS-E-STRM-0114-Deterministic-Streaming-Space-Lower-Bound-Identity-Only-Heavy-Hitters-January-1-2027/article.pdf) |
| [`CS-F-CPLX-0450`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CPLX-0450) | Strict Separation NC^2 o MONOTONE Strict Subset of P/poly | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CPLX-0450/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53087438608) · [PDF](preprints/CS-F-CPLX-0450-Equality-Composed-Circuit-Classes-NC2-MONOTONE-P-Poly-January-1-2027/article.pdf) |
| [`MATH-AN-AN-0148`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-AN-0148) | Convex Spaceability of Strict 1-p-Lipschitz Bivariate Copulas | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AN-AN-0148/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53087037246) · [PDF](preprints/MATH-AN-AN-0148-Convex-Spaceability-Strict-1-p-Lipschitz-Bivariate-Copulas-January-1-2027/article.pdf) |
| [`CS-F-ALG-0217`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0217) | Constant-Factor Local Approximation for Bipartite Densest Subgraph with Quadratic Output | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0217/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53087124635) · [PDF](preprints/CS-F-ALG-0217-Constant-Factor-Local-Approximation-Bipartite-Densest-Subgraph-January-1-2027/article.pdf) |
| [`CS-E-IR-0051`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-IR-0051) | Strict Multi-Phrase LZ77 Improvement on Concatenated Substring Samples | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-IR-0051/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53087160721) · [PDF](preprints/CS-E-IR-0051-Strict-Multi-Phrase-Lempel-Ziv-77-Improvement-Concatenated-Substring-Samples-January-1-2027/article.pdf) |
| [`MATH-CO-COMB-0190`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0190) | Is h(X_c) the Minimal Positive Entropy and an Isolated Point in the Entropy Spectrum R_c of Bi… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-COMB-0190/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53086923987) · [PDF](preprints/MATH-CO-COMB-0190-Refutation-Minimal-Positive-Entropy-Binary-Block-Gluing-Subshifts-January-1-2027/article.pdf) |
| [`CS-F-GRPH-0643`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0643) | Existence of a Graph Class with Logarithmic Upper Directed Location-Domination Number | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0643/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53087088163) · [PDF](preprints/CS-F-GRPH-0643-Existence-Graph-Class-Logarithmic-Upper-Directed-Location-Domination-January-1-2027/article.pdf) |
| [`CS-F-GRPH-0630`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0630) | Is every connected Laplacian $\{-1,1\}$-diagonalizable graph regular? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0630/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53086972158) · [PDF](preprints/CS-F-GRPH-0630-Connected-Irregular-Graph-PmOne-Diagonalizable-Combinatorial-Laplacian-January-1-2027/article.pdf) |
| [`CS-F-ALG-0194`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0194) | Strict Factor Bound m < 2z Relating Lyndon Runs and Overlapping LZ77 Factorizations | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0194/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53086971633) · [PDF](preprints/CS-F-ALG-0194-Refutation-Strict-Factor-Two-Bound-Lyndon-Runs-Overlapping-LZ77-January-1-2027/article.pdf) |
| [`CS-C-PRIV-0125`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0125) | Does learning $d$-dimensional parities under fully interactive local differential privacy requ… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0125/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53086819381) · [PDF](preprints/CS-C-PRIV-0125-Exponential-Sample-Complexity-Learning-Parities-Interactive-LDP-January-1-2027/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

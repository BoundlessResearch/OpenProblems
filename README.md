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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 278"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 291"></a>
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

**Overall:** 5,287 problems · 2,820 Lean 4 stated (53.3%) · 278 merged proofs · 291 preprints · 287 curated bundles · 209 `.lean` modules

**Status breakdown:** 4,812 open · 112 partial · 153 claimed · 46 known · 82 solved · 79 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 229 | 140 | `██████░░░░` 55.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 438 | 213 | `█████░░░░░` 46.2% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 374 | 352 | 220 | `██████░░░░` 58.8% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 324 | 293 | 126 | `████░░░░░░` 38.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,745 | 1,619 | 954 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 87 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 620 | 559 | 179 | `███░░░░░░░` 28.9% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 183 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 200 | 175 | 183 | `█████████░` 91.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 200 | 143 | `██████░░░░` 64.1% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 111 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 160 | 134 | 124 | `████████░░` 77.5% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 96 | 90 | `████████░░` 82.6% |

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
**278 community-verified proof(s) merged** · **82** solved · **112** partial · **79** refuted · **291** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-INFO-0022`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0022) | Does linear multicast solvability over GF(3) imply solvability over all larger fields? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0022/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52048495834) · [PDF](preprints/CS-F-INFO-0022-Refutation-Finite-Field-Monotonicity-Scalar-Linear-Multicast-Network-Coding-Ternary-Field-December-27-2026/article.pdf) |
| [`CS-H-AI-0006`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-AI-0006) | The $(k,s)$-SAT threshold for $k=5$: is $f(5)=7$? | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-AI-0006.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51712066089) · [PDF](preprints/CS-H-AI-0006-Upper-Bound-Seven-Five-Variable-Clause-Occurrence-Threshold-December-27-2026/article.pdf) |
| [`CS-H-AI-0006`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-AI-0006) | The $(k,s)$-SAT threshold for $k=5$: is $f(5)=7$? | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-AI-0006.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51712051569) · [PDF](preprints/CS-H-AI-0006-Lower-Bound-Five-Five-Variable-Clause-Occurrence-Threshold-December-27-2026/article.pdf) |
| [`CS-H-AI-0050`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-AI-0050) | Does Gaussian-initialized gated linear attention learn drifting tasks globally? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-AI-0050/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032918875) · [PDF](preprints/CS-H-AI-0050-Refuting-Global-Convergence-Gated-Linear-Attention-December-27-2026/article.pdf) |
| [`CS-I-UBI-0008`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-I-UBI-0008) | Is the Delaunay triangulation of points in convex position a $\pi/2$-spanner? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-I-UBI-0008/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032965594) · [PDF](preprints/CS-I-UBI-0008-Refuting-Delaunay-Convex-Position-Half-Pi-Spanner-December-27-2026/article.pdf) |
| [`CS-A-DIST-0092`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0092) | Does local certification of $2$-vertex-connectivity need $\omega(1)$-bit certificates when ver… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0092/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032878596) · [PDF](preprints/CS-A-DIST-0092-Superconstant-Lower-Bound-Local-Certification-Two-Vertex-Connectivity-IDs-December-27-2026/article.pdf) |
| [`CS-F-INFO-0069`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0069) | For multicast networks with two messages, can vector linear network coding need a smaller alph… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0069/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032916110) · [PDF](preprints/CS-F-INFO-0069-Vector-Linear-Network-Coding-Outperforms-Scalar-Two-Message-Multicast-December-27-2026/article.pdf) |
| [`CS-A-DIST-0027`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0027) | Constant-size radius-one certificates with IDs for even node count | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0027/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032907216) · [PDF](preprints/CS-A-DIST-0027-Impossibility-Constant-Size-Radius-One-Certification-Even-Parity-IDs-December-27-2026/article.pdf) |
| [`CS-A-DIST-0087`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0087) | Can an oblivious algorithm solve local $k$-set agreement in fewer than $\mathrm{radius}(G,t,k)… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0087/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032867115) · [PDF](preprints/CS-A-DIST-0087-Beating-Oblivious-Flooding-Radius-Local-k-Set-Agreement-December-27-2026/article.pdf) |
| [`CS-F-INFO-0076`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0076) | Is the rate tuple $(1,\frac1{K-1},\frac1K,1)$ unachievable for hierarchical secure aggregation… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0076/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032893569) · [PDF](preprints/CS-F-INFO-0076-Unachievability-Individual-Key-Rate-Hierarchical-Secure-Aggregation-Full-Association-December-27-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

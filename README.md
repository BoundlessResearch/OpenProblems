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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 316"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 338"></a>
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

**Overall:** 5,417 problems · 2,913 Lean 4 stated (53.8%) · 316 merged proofs · 338 preprints · 417 curated bundles · 304 `.lean` modules

**Status breakdown:** 4,906 open · 112 partial · 153 claimed · 46 known · 100 solved · 97 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 253 | 228 | 142 | `██████░░░░` 56.1% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 467 | 444 | 216 | `█████░░░░░` 46.3% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 383 | 360 | 228 | `██████░░░░` 59.5% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 329 | 297 | 126 | `████░░░░░░` 38.3% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,805 | 1,668 | 989 | `█████░░░░░` 54.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 554 | 189 | `███░░░░░░░` 30.3% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 238 | 186 | 131 | `██████░░░░` 55.0% |
| `math.NT` Number theory | Mathematics | 2 | 201 | 176 | 184 | `█████████░` 91.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 230 | 204 | 149 | `██████░░░░` 64.8% |
| `math.GE` Geometry | Mathematics | 1 | 129 | 115 | 102 | `████████░░` 79.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 176 | 149 | 134 | `████████░░` 76.1% |
| `math.AL` Algebra | Mathematics | 1 | 117 | 100 | 96 | `████████░░` 82.1% |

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
**316 community-verified proof(s) merged** · **100** solved · **112** partial · **97** refuted · **338** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`MATH-GE-DG-0023`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0023) | The Mondrian puzzle: can an integer square be cut into noncongruent integer rectangles of equa… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-GE-DG-0023/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52494967383) · [PDF](preprints/MATH-GE-DG-0023-Perfect-Mondrian-Partition-24-Rectangles-December-29-2026/article.pdf) |
| [`CS-J-FAIR-0034`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0034) | The optimal core approximation in proportionally fair clustering | `lower` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-J-FAIR-0034.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52447746844) · [PDF](preprints/CS-J-FAIR-0034-Empty-Core-Lower-Bound-Proportionally-Fair-Clustering-December-29-2026/article.pdf) |
| [`CS-F-GRPH-0072`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0072) | The ACK conjecture: is there always a new $(0,1)$-vector in the row space of an adjacency matr… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0072/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52430862457) · [PDF](preprints/CS-F-GRPH-0072-Counterexample-Akbari-Cameron-Khosrovshahi-Boolean-Row-Space-Conjecture-December-29-2026/article.pdf) |
| [`MATH-CO-RAM-0050`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0050) | Owings' problem: does every 2-colouring of $\mathbb N$ have an infinite $A$ with $A+A$ monochr… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-RAM-0050/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52430696893) · [PDF](preprints/MATH-CO-RAM-0050-Affirmative-Answer-Owings-Sumset-Coloring-Problem-Erdos-1199-December-29-2026/article.pdf) |
| [`MATH-AL-ALGB-0084`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0084) | Multiplier conjecture: can the hypothesis $n_1>\lambda$ be dropped from Menon's multiplier the… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-AL-ALGB-0084/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52427856677) · [PDF](preprints/MATH-AL-ALGB-0084-Counterexample-Multiplier-Conjecture-Abelian-Difference-Sets-December-29-2026/article.pdf) |
| [`MATH-CO-RAM-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0010) | Do Schur numbers grow at most exponentially? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-RAM-0010/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52424759119) · [PDF](preprints/MATH-CO-RAM-0010-Refutation-Exponential-Upper-Bounds-Schur-Numbers-December-29-2026/article.pdf) |
| [`CS-F-QC-0105`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-QC-0105) | Is there an odd-dimensional linear constraint system with a finite-dimensional quantum but no… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-QC-0105/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52424632978) · [PDF](preprints/CS-F-QC-0105-Odd-Dimensional-Linear-Constraint-System-Quantum-Advantage-December-29-2026/article.pdf) |
| [`MATH-GE-DG-0015`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0015) | The first unknown Hadwiger–Debrunner number: can planar convex families with the $(4,3)$-prope… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-GE-DG-0015/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52423177553) · [PDF](preprints/MATH-GE-DG-0015-Eleven-Polygon-Counterexample-Planar-Hadwiger-Debrunner-Four-Three-December-29-2026/article.pdf) |
| [`CS-F-GRPH-0050`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0050) | Erdős Problem 573: the extremal number of $\{C_3, C_4\}$ | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0050/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52419901222) · [PDF](preprints/CS-F-GRPH-0050-Refutation-Erdos-Simonovits-Triangle-Four-Cycle-Asymptotic-December-29-2026/article.pdf) |
| [`CS-F-CG-0011`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CG-0011) | Carbery's rectangle problem (Green's problem 85) | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CG-0011/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52418596390) · [PDF](preprints/CS-F-CG-0011-Refutation-Carbery-Rectangle-Problem-Quadratic-Field-Towers-December-29-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

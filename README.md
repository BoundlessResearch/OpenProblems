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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 308"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 325"></a>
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

**Overall:** 5,396 problems · 2,898 Lean 4 stated (53.7%) · 308 merged proofs · 325 preprints · 396 curated bundles · 288 `.lean` modules

**Status breakdown:** 4,892 open · 112 partial · 153 claimed · 46 known · 98 solved · 92 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 253 | 228 | 142 | `██████░░░░` 56.1% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 466 | 443 | 216 | `█████░░░░░` 46.4% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 379 | 356 | 224 | `██████░░░░` 59.1% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 326 | 294 | 126 | `████░░░░░░` 38.7% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,797 | 1,662 | 984 | `█████░░░░░` 54.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 50 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 554 | 187 | `███░░░░░░░` 30.0% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 237 | 185 | 129 | `█████░░░░░` 54.4% |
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
**308 community-verified proof(s) merged** · **98** solved · **112** partial · **92** refuted · **325** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-GRPH-0050`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0050) | Erdős Problem 573: the extremal number of $\{C_3, C_4\}$ | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0050/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52419901222) · [PDF](preprints/CS-F-GRPH-0050-Refutation-Erdos-Simonovits-Triangle-Four-Cycle-Asymptotic-December-29-2026/article.pdf) |
| [`CS-F-CG-0011`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CG-0011) | Carbery's rectangle problem (Green's problem 85) | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CG-0011/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52418596390) · [PDF](preprints/CS-F-CG-0011-Refutation-Carbery-Rectangle-Problem-Quadratic-Field-Towers-December-29-2026/article.pdf) |
| [`CS-A-ARCH-0002`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-ARCH-0002) | Is the maximum coil-in-the-box length at most $\lambda2^{n-1}$ for a constant $\lambda<1$? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-ARCH-0002/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52418681107) |
| [`CS-F-GRPH-0044`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0044) | Erdős Problem 1032: 4-critical graphs with linear minimum degree | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0044/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52418550825) |
| [`CS-F-GRPH-0041`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0041) | Does every countable graph have an unfriendly partition? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0041/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52418495061) |
| [`CS-J-MECH-0100`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0100) | Do exact pure Nash equilibria exist in undirected greedy routing reachability games? | `whole` (disproof) | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-J-MECH-0100.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52414695367) |
| [`CS-E-DB-0052`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DB-0052) | Complexity of set resilience for the fixed path query $abc$ or $bcd$ | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-DB-0052.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52319198457) · [PDF](preprints/CS-E-DB-0052-Polynomial-Time-Set-Resilience-Regular-Path-Query-abc-or-bcd-December-28-2026/article.pdf) |
| [`CS-F-GRPH-0081`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0081) | Written on the Wall II, Conjecture 84: largest induced trees, radius and minimum degree | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0081/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52302440803) · [PDF](preprints/CS-F-GRPH-0081-Largest-Induced-Trees-Radius-Minimum-Degree-December-28-2026/article.pdf) |
| [`CS-F-INFO-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0013) | The largest binary code of length 17 and minimum distance 6 | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0013/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52293541355) · [PDF](preprints/CS-F-INFO-0013-Refutation-Sharpness-Bound-Binary-Codes-Length-Seventeen-Distance-Six-December-28-2026/article.pdf) |
| [`CS-H-LT-0041`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-LT-0041) | Does the O(k/n) estimation rate hold for every data-dependent k-heavy-hitter neighborhood even… | `whole` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/CS-H-LT-0041.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52260131232) · [PDF](preprints/CS-H-LT-0041-Linear-Multiplicity-Estimation-Rate-Heavy-Hitter-Neighborhood-Events-December-28-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

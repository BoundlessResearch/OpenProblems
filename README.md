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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%20141-1d7a47?style=for-the-badge" alt="Verified Proofs: 141"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%20100-1c4169?style=for-the-badge" alt="Preprints: 100"></a>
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

**Overall:** 5,269 problems · 2,826 Lean 4 stated (53.6%) · 141 merged proofs · 100 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,930 open · 50 partial · 166 claimed · 30 known · 51 solved · 39 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 237 | 143 | `██████░░░░` 57.0% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 193 | 143 | `███████░░░` 68.4% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 443 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 359 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 299 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,653 | 950 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 90 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 568 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 195 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 179 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 206 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 117 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 140 | 122 | `████████░░` 77.7% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 97 | 90 | `████████░░` 82.6% |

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
**141 community-verified proof(s) merged** · **51** solved · **50** partial · **39** refuted · **100** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-SCI-0011`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-SCI-0011) | The Goreinov–Tyrtyshnikov–Zamarashkin conjecture: square submatrices with inverse norm at most… | `regime-small-or-large-rank` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-SCI-0011.regime-small-or-large-rank.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51780524303) |
| [`MATH-GE-DG-0005`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0005) | The Levi–Hadwiger covering conjecture | `regime-dim-up-to-2` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0005.regime-dim-up-to-2.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51780539359) |
| [`MATH-GE-DG-0055`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0055) | Sierksma's conjecture: do $(r-1)(d+1)+1$ points in $\mathbb R^d$ always have at least $((r-1)!… | `regime-radon-case` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0055.regime-radon-case.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51780520299) |
| [`CS-D-VER-0003`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-VER-0003) | Cardoso's conjecture on synchronizing a given subset of states | `regime-subsets-up-to-2` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-VER-0003.regime-subsets-up-to-2.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51780510781) |
| [`MATH-CO-RAM-0037`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0037) | Is $R(B_{n-1},B_n)=4n-1$ for every $n\ge2$? | `regime-n-up-to-21` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-RAM-0037.regime-n-up-to-21.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51777247986) |
| [`CS-F-CG-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CG-0009) | Are there eight points in the plane, no three collinear and no four concyclic, with all distan… | `regime-n-up-to-7` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-CG-0009.regime-n-up-to-7.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51777256286) |
| [`CS-F-ALG-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0018) | Sorting nine wires | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-ALG-0018.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51777265142) |
| [`CS-D-LANG-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0018) | Do Szykuła's automata $A_k$ need words of length $4n/3$ to compress a state with another? | `regime-k-up-to-5` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-LANG-0018.regime-k-up-to-5.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51777259842) |
| [`CS-B-ROUT-0027`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0027) | The Bertsimas–Grigni conjecture: does every universal TSP order on the unit square have compet… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-ROUT-0027.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51776503994) |
| [`MATH-AL-ALGB-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0045) | Is Kedlaya's exponent $11/14$ for product-free subsets of finite groups best possible? (Green'… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-AL-ALGB-0045.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51776472399) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

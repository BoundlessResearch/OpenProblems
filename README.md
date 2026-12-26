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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 234"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 219"></a>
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

**Overall:** 5,269 problems · 2,811 Lean 4 stated (53.3%) · 234 merged proofs · 219 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,835 open · 106 partial · 155 claimed · 46 known · 60 solved · 64 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 234 | 142 | `██████░░░░` 56.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 142 | `███████░░░` 67.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 439 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 352 | 220 | `██████░░░░` 59.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 295 | 126 | `████░░░░░░` 39.3% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,625 | 949 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 87 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 560 | 176 | `███░░░░░░░` 28.5% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 152 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 187 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 174 | 183 | `█████████░` 92.0% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 202 | 143 | `██████░░░░` 64.1% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 111 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 135 | 121 | `████████░░` 77.1% |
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
**234 community-verified proof(s) merged** · **60** solved · **106** partial · **64** refuted · **219** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-D-LANG-0078`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0078) | With a single action, do possible futures, $n$-nested trace and $n$-nested simulation equivale… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-LANG-0078.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51929797923) |
| [`CS-F-LOG-0084`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0084) | Is every relational connector between finitary set functors Kantorovich? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0084.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51929324090) |
| [`CS-A-ARCH-0006`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-ARCH-0006) | The degree/diameter problem for degree 4 and diameter 3: is 41 the maximum order? | `lower` | [@keziqicoze09-del](https://boundlessresearch.github.io/OpenProblems/#/a/keziqicoze09-del) | [Lean](proofs/CS-A-ARCH-0006.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51927778775) |
| [`CS-F-LOG-0129`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0129) | Does the base relevant logic $\mathsf B$ have the Craig interpolation property? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0129.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51926444360) |
| [`CS-F-LOG-0101`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0101) | Does the lattice of subvarieties of Girard algebras have any splitting pair? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0101.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51925910488) |
| [`MATH-CO-COMB-0097`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0097) | Simonyi's sandglass conjecture: does every recovering pair satisfy $/\mathcal A//\mathcal B/\l… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-COMB-0097.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51918398707) · [PDF](preprints/MATH-CO-COMB-0097-Mond-Souza-Versteegen-Upper-Bound-Recovering-Pairs-December-26-2026/article.pdf) |
| [`CS-B-ROUT-0031`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0031) | Is the integrality gap of the natural LP for weighted multicommodity flow (capacitated path pa… | `lower` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-ROUT-0031.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51916636900) · [PDF](preprints/CS-B-ROUT-0031-Two-Fifths-Lower-Bound-Tree-Multicommodity-Flow-Integrality-Gap-December-26-2026/article.pdf) |
| [`CS-D-LANG-0101`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0101) | Do the language-model equational theories $\mathsf{LANG}_n$ of Kleene algebra with variable an… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-LANG-0101.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51915870785) · [PDF](preprints/CS-D-LANG-0101-Refutation-Alphabet-Stabilization-Kleene-Algebra-Variable-Constant-Complements-December-26-2026/article.pdf) |
| [`MATH-AN-AN-0029`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-AN-0029) | Do regular polygons maximise the product of pairwise distances of $n$ points of diameter $2$ w… | `regime-small-odd` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-AN-AN-0029.regime-small-odd.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51914862182) · [PDF](preprints/MATH-AN-AN-0029-Regular-Polygons-Maximize-Distance-Product-Three-Five-Points-December-26-2026/article.pdf) |
| [`CS-H-KR-0002`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-KR-0002) | Is the Frame–Stewart algorithm optimal for the Tower of Hanoi with five or more pegs? | `regime-four-pegs` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-KR-0002.regime-four-pegs.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51914193945) · [PDF](preprints/CS-H-KR-0002-Optimality-Frame-Stewart-Algorithm-Four-Peg-Tower-of-Hanoi-December-26-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

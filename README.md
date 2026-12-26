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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 244"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 233"></a>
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

**Overall:** 5,269 problems · 2,810 Lean 4 stated (53.3%) · 244 merged proofs · 233 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,825 open · 107 partial · 155 claimed · 46 known · 65 solved · 68 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 233 | 142 | `██████░░░░` 56.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 438 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 352 | 220 | `██████░░░░` 59.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 294 | 126 | `████░░░░░░` 39.3% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,622 | 949 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 87 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 559 | 176 | `███░░░░░░░` 28.5% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 152 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 187 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 174 | 183 | `█████████░` 92.0% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 200 | 143 | `██████░░░░` 64.1% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 111 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 134 | 121 | `████████░░` 77.1% |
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
**244 community-verified proof(s) merged** · **65** solved · **107** partial · **68** refuted · **233** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`MATH-AN-PR-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-PR-0045) | Can a concave, nonnegative, measurable uncertainty functional on distributions over $\mathbb N… | `whole` | [@mimaowang](https://boundlessresearch.github.io/OpenProblems/#/a/mimaowang) | [Lean](proofs/MATH-AN-PR-0045.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51944132581) · [PDF](preprints/MATH-AN-PR-0045-Failure-Of-Jensens-Inequality-For-Concave-Uncertainty-Functionals-On-Countable-Spaces-December-26-2026/article.pdf) |
| [`MATH-CO-COMB-0129`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0129) | Is the generating function of nondeterministic excursions algebraic for every N-step set? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-COMB-0129.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51942350987) · [PDF](preprints/MATH-CO-COMB-0129-Algebraicity-Of-Nondeterministic-Excursion-Generating-Functions-December-26-2026/article.pdf) |
| [`CS-F-LOG-0122`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0122) | Do the modal logics $\mathsf{GL}$ and $\mathsf{Grz}$ have uniform interpolants of single-expon… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0122.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51940826339) |
| [`CS-F-LOG-0131`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0131) | Is every CSP in hereditary first-order logic $\mathrm{HerFO}$ of the form $\mathrm{Her}(\psi)$… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0131.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51940386896) |
| [`CS-E-STRM-0100`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-STRM-0100) | Can Reed–Solomon codeword testing with $k=\tau_1=\sqrt n$ be done in one pass with $o(\sqrt n)… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-E-STRM-0100.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51936905309) · [PDF](preprints/CS-E-STRM-0100-Refutation-One-Pass-Sublinear-Space-Reed-Solomon-Codeword-Testing-December-26-2026/article.pdf) |
| [`CS-H-ROB-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-ROB-0013) | Online search for a hyperplane in $\mathbb R^d$: is the optimal competitive ratio $\Theta(d^{3… | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-ROB-0013.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790875921) · [PDF](preprints/CS-H-ROB-0013-Cross-Polytope-Upper-Bound-High-Dimensional-Sphere-Inspection-December-25-2026/article.pdf) |
| [`CS-C-CRYP-0222`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-CRYP-0222) | Is the DDT-equivalence class of a permutation with pairwise distinct DDT rows trivial (Boura–C… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-CRYP-0222/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51931095285) · [PDF](preprints/CS-C-CRYP-0222-Refutation-Boura-Canteaut-Jean-Suder-Conjecture-One-DDT-Equivalence-December-26-2026/article.pdf) |
| [`CS-A-SYS-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-SYS-0010) | Does Reduce-Max achieve backlog 2 in bamboo trimming? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-SYS-0010/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51931089936) · [PDF](preprints/CS-A-SYS-0010-Refuting-Backlog-Two-Reduce-Max-Bamboo-Trimming-December-26-2026/article.pdf) |
| [`CS-F-GRPH-0455`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0455) | Transferring completely independent spanning trees from hypercubes to dual-cubes | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0455/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51931093510) · [PDF](preprints/CS-F-GRPH-0455-Completely-Independent-Spanning-Trees-Hypercubes-To-Dual-Cubes-December-26-2026/article.pdf) |
| [`MATH-CO-COMB-0132`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0132) | Does the alternating word $\wedge\vee\wedge\vee\cdots$ maximise the number of logically distin… | `whole` | [@liucy0417](https://boundlessresearch.github.io/OpenProblems/#/a/liucy0417) | [Lean](proofs/MATH-CO-COMB-0132.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51930524710) · [PDF](preprints/MATH-CO-COMB-0132-Alternating-Connective-Words-Maximize-Logically-Distinct-Bracketings-December-26-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

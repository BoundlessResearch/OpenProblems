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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 174"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 116"></a>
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

**Overall:** 5,269 problems · 2,826 Lean 4 stated (53.6%) · 174 merged proofs · 116 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,901 open · 80 partial · 160 claimed · 33 known · 51 solved · 41 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 235 | 143 | `██████░░░░` 57.0% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 191 | 143 | `███████░░░` 68.4% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 442 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 358 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 297 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,648 | 950 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 89 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 566 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 152 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 191 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 177 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 205 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 114 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 140 | 122 | `████████░░` 77.7% |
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
**174 community-verified proof(s) merged** · **51** solved · **80** partial · **41** refuted · **116** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-SCI-0019`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-SCI-0019) | Is the critical exponent of generalized doubly nonnegative matrices equal to $2(n-2)$? | `regime-dim-three` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-SCI-0019.regime-dim-three.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51807301907) |
| [`MATH-NT-AC-0057`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-AC-0057) | Is there, for every $r\ge2$, a basis of order $r$ with $\sum_{n\le x}f_r(n)^2\ll x$? (Erdős Pr… | `regime-order-two` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-NT-AC-0057.regime-order-two.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51806406623) |
| [`CS-H-RS-0040`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-RS-0040) | Maximum simplicial depth: is the optimal First Selection Lemma constant $(d+1)^{-(d+1)}$ in ev… | `regime-low-dim` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-RS-0040.regime-low-dim.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51805442054) |
| [`CS-B-ROUT-0003`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0003) | Do $p$ demand pairs always admit a distance preserver with $O(n^{2/3}p^{2/3}+n)$ edges? | `regime-few-pairs` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-ROUT-0003.regime-few-pairs.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51804685108) |
| [`CS-F-GRPH-0512`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0512) | The Okrasa–Rzążewski (Larose–Tardif) conjecture: is a connected non-trivial core projective if… | `regime-at-most-seven-vertices` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-GRPH-0512.regime-at-most-seven-vertices.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51803922240) |
| [`CS-J-FAIR-0020`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0020) | Do allocations that are envy-free up to a random good (EFR) always exist? | `regime-small-n` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-FAIR-0020.regime-small-n.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51803314130) |
| [`MATH-GE-DG-0053`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0053) | Bang's affine plank conjecture: do planks covering a convex body have total relative width at… | `regime-symmetric` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0053.regime-symmetric.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51802550110) |
| [`MATH-CO-RAM-0005`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0005) | Hindman's conjecture: monochromatic $\{x,y,x+y,xy\}$ in every finite colouring | `regime-two-colours` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-RAM-0005.regime-two-colours.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51801925828) |
| [`MATH-AL-ALGB-0110`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AL-ALGB-0110) | The Campbell–Shank–Wehlau conjecture: is the ring of invariants of every three-dimensional mod… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-AL-ALGB-0110.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51801100898) |
| [`CS-D-OS-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-OS-0010) | Is every open-shop instance schedulable within $3/2$ of the trivial lower bound? | `regime-few-machines` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-OS-0010.regime-few-machines.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51800476432) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

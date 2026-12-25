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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%20195-1d7a47?style=for-the-badge" alt="Verified Proofs: 195"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%20136-1c4169?style=for-the-badge" alt="Preprints: 136"></a>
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

**Overall:** 5,269 problems · 2,826 Lean 4 stated (53.6%) · 195 merged proofs · 136 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,878 open · 96 partial · 159 claimed · 34 known · 52 solved · 47 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 235 | 143 | `██████░░░░` 57.0% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 189 | 143 | `███████░░░` 68.4% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 440 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 355 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 297 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,639 | 950 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 89 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 565 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 152 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 190 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 175 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 204 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 113 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 139 | 122 | `████████░░` 77.7% |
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
**195 community-verified proof(s) merged** · **52** solved · **96** partial · **47** refuted · **136** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-C-CRYP-0014`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-CRYP-0014) | Maximum nonlinearity of balanced Boolean functions in an even number of variables | `lower` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-C-CRYP-0014.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51832919854) |
| [`MATH-NT-AC-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-AC-0009) | The lonely runner conjecture | `regime-n-up-to-6` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-NT-AC-0009.regime-n-up-to-6.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51831540785) |
| [`CS-B-ROUT-0028`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0028) | Is the integrality ratio of the standard LP relaxation for metric $s$-$t$ path TSP equal to $3… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-ROUT-0028.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51830686705) |
| [`MATH-GE-DG-0066`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0066) | Does some vertex of every convex $n$-gon have at least $\lfloor n/2\rfloor$ distinct distances… | `lower` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0066.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51829883260) |
| [`CS-F-ALGC-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALGC-0018) | Gaussian type-2 bounds for symmetric tensors in the injective norm | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-ALGC-0018.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51825373944) |
| [`MATH-AN-PR-0034`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-PR-0034) | Sylvester's problem in dimension $d\ge3$: do simplices maximise the expected volume of a rando… | `regime-low-dimension` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-AN-PR-0034.regime-low-dimension.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51824474120) |
| [`CS-F-CG-0006`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CG-0006) | What is the sharp asymptotic order of planar unit distances? | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-CG-0006.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51823789498) |
| [`CS-C-CRYP-0198`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-CRYP-0198) | Stănică's conjecture: does the swapped inverse function on $\mathbb F_{2^n}$, $n\ge4$, have $c… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-C-CRYP-0198.disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51823151158) |
| [`CS-D-LANG-0148`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0148) | Is every fixed-point combinator in the pure $\lambda$-calculus a least fixed-point combinator? | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-D-LANG-0148.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51818647469) |
| [`CS-B-ROUT-0016`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-ROUT-0016) | Li–Lu–Yang conjecture: only rotations need $n-1$ matching steps on a cycle | `regime-even-n` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-ROUT-0016.regime-even-n.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51817568612) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

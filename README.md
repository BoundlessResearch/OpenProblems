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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 114"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="137" height="28" alt="Preprints: 76"></a>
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

**Overall:** 5,269 problems · 2,826 Lean 4 stated (53.6%) · 114 merged proofs · 76 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,956 open · 23 partial · 166 claimed · 31 known · 51 solved · 39 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 243 | 143 | `██████░░░░` 57.0% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 195 | 143 | `███████░░░` 68.4% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 443 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 361 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 300 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,658 | 950 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 90 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 569 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 196 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 179 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 211 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 119 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 140 | 122 | `████████░░` 77.7% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 98 | 90 | `████████░░` 82.6% |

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
**114 community-verified proof(s) merged** · **51** solved · **23** partial · **39** refuted · **76** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`MATH-CO-RAM-0021`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0021) | The four-colour triangle Ramsey number $R(3,3,3,3)$ | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-RAM-0021.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51729636931) |
| [`MATH-CO-COMB-0154`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0154) | Hanusa–Nath monotonicity conjectures: is $sc_{s+2}(n)>sc_s(n)$ for self-conjugate core partiti… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-COMB-0154.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51729237651) |
| [`CS-F-ALGC-0052`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALGC-0052) | Is there an explicit Runge–Kutta method that is conditionally energy stable for all non-autono… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-ALGC-0052.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51729215984) |
| [`CS-F-QC-0124`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-QC-0124) | Pironio's conjecture: is CHSH the only non-trivial facet of every Bell polytope with two setti… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-QC-0124.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51729208378) |
| [`CS-H-AI-0024`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-AI-0024) | Is finite selected ordered disagreement dimension necessary for regularized learning? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-AI-0024/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51727060111) |
| [`CS-J-CB-0040`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-CB-0040) | Telek–Feliu conjecture: if the multistationarity-allowing region of a reaction network is conn… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-CB-0040.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51722582388) |
| [`CS-F-LOG-0170`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0170) | Does intuitionistic modal logic with the master modality ($\mathsf{IM}$) have Craig interpolat… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0170.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51722587913) |
| [`MATH-AN-AN-0042`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-AN-AN-0042) | The Strong Littlewood Conjecture: is $\/\widehat{1_A}\/_1\ge(4/\pi^2-o(1))\log/A/$ for every f… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-AN-AN-0042.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51719996346) |
| [`CS-A-ARCH-0006`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-ARCH-0006) | The degree/diameter problem for degree 4 and diameter 3: is 41 the maximum order? | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-A-ARCH-0006.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51720019800) |
| [`CS-F-LOG-0163`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0163) | Is the Hilbert-style infinitary Gödel–Löb calculus $\mathsf{HGL}_{\omega_1}$ complete for tran… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0163.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51718189644) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

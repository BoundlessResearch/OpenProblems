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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="184" height="28" alt="Verified Proofs: 97"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="137" height="28" alt="Preprints: 72"></a>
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

**Overall:** 5,268 problems · 2,832 Lean 4 stated (53.8%) · 97 merged proofs · 72 preprints · 268 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,973 open · 15 partial · 165 claimed · 31 known · 47 solved · 34 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 145 | `██████░░░░` 57.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 195 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 443 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 361 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 300 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,736 | 1,662 | 952 | `█████░░░░░` 54.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 570 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 198 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 181 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 215 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 119 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 141 | 122 | `████████░░` 77.7% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 99 | 90 | `████████░░` 82.6% |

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
**97 community-verified proof(s) merged** · **47** solved · **15** partial · **34** refuted · **72** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-OL-0062`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0062) | Best-of-both worlds for linear bandits: two-armed bounds | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-OL-0062.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51710968295) |
| [`MATH-NT-NUM-0053`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-NUM-0053) | Is there always a sum of two squares between $X-\frac1{10}X^{1/4}$ and $X$? (Green's Problem 6… | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-NT-NUM-0053.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51711002891) |
| [`CS-H-OL-0118`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0118) | Can a randomized online MAX-SAT algorithm with full clause information beat competitive ratio… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-OL-0118.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51709522963) |
| [`CS-C-PRIV-0105`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0105) | Differentially Private Continual Counting: Factorization Bounds and Constants | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-C-PRIV-0105.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51708777550) |
| [`CS-H-OL-0062`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0062) | Best-of-both worlds for linear bandits: two-armed bounds | `lower` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-OL-0062.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51708805581) |
| [`CS-J-FAIR-0037`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0037) | Fair matching: statistical rates and group-blind guarantees | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-FAIR-0037.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51708788804) |
| [`CS-H-OL-0057`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0057) | High-probability and anytime guarantees for the finite-arm row | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-H-OL-0057.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51708792456) |
| [`CS-F-INFO-0052`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0052) | Linear Boolean classification: does avoiding an annulus of weights asymptotically reduce to co… | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0052.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51699141459) |
| [`CS-D-LANG-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0010) | Worst-case state complexity of separating two binary words | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0010.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51692800066) |
| [`CS-E-DB-0127`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DB-0127) | Meyer–Starke conjecture: is a digraph strictly above st-Con exactly when its CSP is solved by… | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-E-DB-0127.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51687493682) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

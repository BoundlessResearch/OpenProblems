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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 442"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 460"></a>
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

**Overall:** 6,402 problems · 3,308 Lean 4 stated (51.7%) · 442 merged proofs · 460 preprints · 1,402 curated bundles · 699 `.lean` modules

**Status breakdown:** 5,761 open · 112 partial · 155 claimed · 46 known · 203 solved · 121 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 312 | 271 | 164 | `█████░░░░░` 52.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 252 | 229 | 141 | `██████░░░░` 56.0% |
| `cs.C` Network & Information Security | Computer Science | 3 | 525 | 499 | 219 | `████░░░░░░` 41.7% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 470 | 441 | 263 | `██████░░░░` 56.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 404 | 366 | 154 | `████░░░░░░` 38.1% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 2,118 | 1,956 | 1,156 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 116 | 105 | 49 | `████░░░░░░` 42.2% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 674 | 560 | 232 | `███░░░░░░░` 34.4% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 168 | 161 | 37 | `██░░░░░░░░` 22.0% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 284 | 208 | 157 | `██████░░░░` 55.3% |
| `math.NT` Number theory | Mathematics | 2 | 237 | 212 | 202 | `█████████░` 85.2% |
| `math.CO` Combinatorics | Mathematics | 2 | 273 | 244 | 172 | `██████░░░░` 63.0% |
| `math.GE` Geometry | Mathematics | 1 | 166 | 151 | 113 | `███████░░░` 68.1% |
| `math.AN` Analysis & probability | Mathematics | 2 | 240 | 212 | 147 | `██████░░░░` 61.2% |
| `math.AL` Algebra | Mathematics | 1 | 163 | 146 | 102 | `██████░░░░` 62.6% |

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
**442 community-verified proof(s) merged** · **203** solved · **112** partial · **121** refuted · **460** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-J-MECH-0168`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0168) | Nash-Solvability of Finite n-Person Deterministic Graphical Games on Bidirected Digraphs | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0168/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53287609755) · [PDF](preprints/CS-J-MECH-0168-Nash-Solvability-Finite-n-Person-Deterministic-Graphical-Games-Bidirected-Digraphs-January-2-2027/article.pdf) |
| [`CS-F-OPT-0082`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-OPT-0082) | Asymptotically Tight Leading Coefficient for Inexactly Smooth Convex Minimization | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-OPT-0082/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53287429750) · [PDF](preprints/CS-F-OPT-0082-Asymptotically-Tight-Leading-Coefficient-Inexactly-Smooth-Convex-Minimization-January-2-2027/article.pdf) |
| [`CS-F-GRPH-0607`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0607) | Thatte's conjecture: is every bijection of unlabelled graphs that preserves all homomorphism c… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0607/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53287238977) |
| [`CS-F-GRPH-0672`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0672) | Size-Independent Fault-Tolerant Reachability Subgraphs FTR(S, S) on P_alpha-Free Undirected Gr… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0672/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53286706663) |
| [`CS-F-ALG-0209`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0209) | Log-Linearity of alpha-Weight-Balanced Binary Trees for Hypersuccinct Tree Compression | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0209/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273921138) · [PDF](preprints/CS-F-ALG-0209-Log-Linearity-of-Rational-Alpha-Weight-Balanced-Binary-Trees-January-2-2027/article.pdf) |
| [`CS-D-VER-0101`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-VER-0101) | Existence of a Terminating Yet Unbounded Single-Path Linear-Constraint (SLC) Loop | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-VER-0101/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273952427) · [PDF](preprints/CS-D-VER-0101-Existence-of-a-Terminating-Yet-Unbounded-Single-Path-Linear-Constraint-Loop-January-2-2027/article.pdf) |
| [`CS-A-DIST-0136`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0136) | Expressiveness Equivalence Between Immediate-Observation and General Mediated Population Proto… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0136/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273893000) · [PDF](preprints/CS-A-DIST-0136-Expressiveness-Equivalence-Between-Immediate-Observation-and-General-Mediated-Population-Protocols-January-2-2027/article.pdf) |
| [`CS-J-CB-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-CB-0045) | Are all cycle-plus-chord linear compartmental models generically locally identifiable (Conject… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-CB-0045/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273834453) · [PDF](preprints/CS-J-CB-0045-Generic-Local-Identifiability-Cycle-Plus-Chord-Linear-Compartmental-Models-January-2-2027/article.pdf) |
| [`CS-C-PRIV-0064`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0064) | Exact Instance Testing for Two-Class Hypotheses under Local Privacy | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0064/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244922117) · [PDF](preprints/CS-C-PRIV-0064-Exact-Two-Class-Hypothesis-Testing-Sequential-Local-Privacy-January-2-2027/article.pdf) |
| [`CS-F-ALG-0235`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0235) | Tightness of the Cubic Upper Bound on Maximal Repeats in LZ77-Compressed Strings Without High… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0235/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244898830) · [PDF](preprints/CS-F-ALG-0235-Tightness-Cubic-Upper-Bound-Maximal-Repeats-LZ77-Low-Powers-January-2-2027/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 438"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 456"></a>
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

**Overall:** 6,372 problems · 3,312 Lean 4 stated (52.0%) · 438 merged proofs · 456 preprints · 1,372 curated bundles · 703 `.lean` modules

**Status breakdown:** 5,735 open · 112 partial · 155 claimed · 46 known · 199 solved · 121 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 306 | 265 | 164 | `█████░░░░░` 53.6% |
| `cs.B` Computer Networks | Computer Science | 3 | 249 | 226 | 141 | `██████░░░░` 56.6% |
| `cs.C` Network & Information Security | Computer Science | 3 | 520 | 494 | 219 | `████░░░░░░` 42.1% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 469 | 440 | 263 | `██████░░░░` 56.1% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 404 | 366 | 154 | `████░░░░░░` 38.1% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 2,114 | 1,955 | 1,160 | `█████░░░░░` 54.9% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 114 | 103 | 49 | `████░░░░░░` 43.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 672 | 558 | 232 | `███░░░░░░░` 34.5% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 166 | 159 | 37 | `██░░░░░░░░` 22.3% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 282 | 207 | 157 | `██████░░░░` 55.7% |
| `math.NT` Number theory | Mathematics | 2 | 237 | 212 | 202 | `█████████░` 85.2% |
| `math.CO` Combinatorics | Mathematics | 2 | 271 | 242 | 172 | `██████░░░░` 63.5% |
| `math.GE` Geometry | Mathematics | 1 | 165 | 150 | 113 | `███████░░░` 68.5% |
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
**438 community-verified proof(s) merged** · **199** solved · **112** partial · **121** refuted · **456** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-F-ALG-0209`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0209) | Log-Linearity of alpha-Weight-Balanced Binary Trees for Hypersuccinct Tree Compression | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0209/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273921138) · [PDF](preprints/CS-F-ALG-0209-Log-Linearity-of-Rational-Alpha-Weight-Balanced-Binary-Trees-January-2-2027/article.pdf) |
| [`CS-D-VER-0101`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-VER-0101) | Existence of a Terminating Yet Unbounded Single-Path Linear-Constraint (SLC) Loop | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-VER-0101/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273952427) · [PDF](preprints/CS-D-VER-0101-Existence-of-a-Terminating-Yet-Unbounded-Single-Path-Linear-Constraint-Loop-January-2-2027/article.pdf) |
| [`CS-A-DIST-0136`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-DIST-0136) | Expressiveness Equivalence Between Immediate-Observation and General Mediated Population Proto… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-DIST-0136/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273893000) · [PDF](preprints/CS-A-DIST-0136-Expressiveness-Equivalence-Between-Immediate-Observation-and-General-Mediated-Population-Protocols-January-2-2027/article.pdf) |
| [`CS-J-CB-0045`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-CB-0045) | Are all cycle-plus-chord linear compartmental models generically locally identifiable (Conject… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-CB-0045/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53273834453) · [PDF](preprints/CS-J-CB-0045-Generic-Local-Identifiability-Cycle-Plus-Chord-Linear-Compartmental-Models-January-2-2027/article.pdf) |
| [`CS-C-PRIV-0064`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0064) | Exact Instance Testing for Two-Class Hypotheses under Local Privacy | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0064/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244922117) · [PDF](preprints/CS-C-PRIV-0064-Exact-Two-Class-Hypothesis-Testing-Sequential-Local-Privacy-January-2-2027/article.pdf) |
| [`CS-F-ALG-0235`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-ALG-0235) | Tightness of the Cubic Upper Bound on Maximal Repeats in LZ77-Compressed Strings Without High… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-ALG-0235/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244898830) · [PDF](preprints/CS-F-ALG-0235-Tightness-Cubic-Upper-Bound-Maximal-Repeats-LZ77-Low-Powers-January-2-2027/article.pdf) |
| [`CS-E-IR-0052`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-IR-0052) | Tight Asymptotic Maximum Number of Maximal 2-String Runs in a Double String | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-IR-0052/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244851758) · [PDF](preprints/CS-E-IR-0052-Linear-Upper-Bound-Maximal-Two-String-Runs-Double-Strings-January-2-2027/article.pdf) |
| [`CS-D-LANG-0223`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0223) | Cantor-Bendixson Pattern Rank Upper Bound for Graph Products G x K_n | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0223/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244897978) · [PDF](preprints/CS-D-LANG-0223-Refutation-Cantor-Bendixson-Pattern-Rank-Graph-Products-January-2-2027/article.pdf) |
| [`CS-D-LANG-0213`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0213) | Do Rational Recursive Sequences (ratrec) and Simple Rational Recursive Sequences (simple ratre… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0213/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53244139813) · [PDF](preprints/CS-D-LANG-0213-Coincidence-Rational-Recursive-Simple-Rational-Recursive-Sequences-January-2-2027/article.pdf) |
| [`CS-J-MECH-0164`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0164) | No-Tree Conjecture for Swap Equilibria under Extreme Vertex Destruction | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0164/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/53242219314) · [PDF](preprints/CS-J-MECH-0164-Proof-No-Tree-Conjecture-Swap-Equilibria-Extreme-Vertex-Destruction-January-2-2027/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

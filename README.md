<p align="center">
  <a href="https://boundlessresearch.github.io/OpenProblems/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
      <img alt="Boundless Research — Open Problems Catalogue" src="assets/hero-light.svg" width="100%">
    </picture>
  </a>
</p>

<div align="center">
<!-- BADGES:START -->
  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/"><img src="https://img.shields.io/badge/Live%20Web%20Portal-6251cb?style=for-the-badge" alt="Live Web Portal"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><img src="https://img.shields.io/badge/Browse%20Problems-4a569c?style=for-the-badge" alt="Browse Problems"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%2010-1d7a47?style=for-the-badge" alt="Verified Proofs: 10"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%205-1c4169?style=for-the-badge" alt="Preprints: 5"></a>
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

**Overall:** 5,037 problems · 2,657 Lean 4 stated (52.7%) · 10 merged proofs · 5 preprints · 37 curated bundles · 19 `.lean` modules

**Status breakdown:** 4,828 open · 2 partial · 165 claimed · 30 known · 5 solved · 4 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 245 | 144 | `██████░░░░` 57.4% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 201 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 451 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 329 | 319 | 207 | `██████░░░░` 62.9% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 287 | 271 | 112 | `████░░░░░░` 39.0% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,651 | 1,588 | 852 | `█████░░░░░` 51.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 606 | 577 | 168 | `███░░░░░░░` 27.7% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 155 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 221 | 214 | 117 | `█████░░░░░` 52.9% |
| `math.NT` Number theory | Mathematics | 2 | 189 | 173 | 179 | `█████████░` 94.7% |
| `math.CO` Combinatorics | Mathematics | 2 | 212 | 206 | 139 | `███████░░░` 65.6% |
| `math.GE` Geometry | Mathematics | 1 | 115 | 112 | 96 | `████████░░` 83.5% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 116 | `████████░░` 78.4% |
| `math.AL` Algebra | Mathematics | 1 | 103 | 93 | 85 | `████████░░` 82.5% |

</details>
<!-- STATS:END -->

## How to Participate

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/workflow-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/workflow-light.svg">
    <img alt="How to contribute in 4 steps" src="assets/workflow-light.svg" width="100%">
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
**10 community-verified proof(s) merged** · **5** solved · **2** partial · **4** refuted · **5** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-E-STRM-0014`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-STRM-0014) | Memory for triangles in a dynamic graph stream | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-STRM-0014/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50689345262) · [PDF](preprints/CS-E-STRM-0014-Baseline-Deterministic-One-Pass-State-Bounds-December-21-2026/article.pdf) |
| [`CS-C-PRIV-0147`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0147) | Is there a lower-triangular Toeplitz factorization of the counting matrix with bounded sensiti… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0147/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50625799216) |
| [`CS-C-PRIV-0073`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0073) | Edge-private triangle counting: does the lower bound hold for every privacy level? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0073/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50625788488) |
| [`CS-H-OL-0038`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0038) | Regret with a single revealing action | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-OL-0038/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50679119940) |
| [`CS-J-MECH-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0010) | The revenue gap of a single posted price | `upper` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0010/upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50676866007) |
| [`CS-J-MECH-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0010) | The revenue gap of a single posted price | `lower` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-MECH-0010/lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50676856069) |
| [`CS-H-FL-0002`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0002) | Privacy and Compression Trade-offs in Differentially Private Quantised Mean Estimation | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0002/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50615930203) · [PDF](preprints/CS-H-FL-0002-Privacy-And-Compression-Trade-Offs-In-Differentially-December-20-2026/article.pdf) |
| [`CS-H-OL-0086`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0086) | The Oblivious-Side Tight Bound for a Switch-Budget Adversary | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-OL-0086/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50606431537) · [PDF](preprints/CS-H-OL-0086-The-Oblivious-Side-Tight-Bound-For-A-December-20-2026/article.pdf) |
| [`MATH-NT-NUM-0020`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-NUM-0020) | Powers of two and the digit 2 in base 3 | `regime-n-up-to-40` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-NT-NUM-0020/Partial.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50602839841) · [PDF](preprints/MATH-NT-NUM-0020-Powers-Of-Two-And-The-Digit-2-December-20-2026/article.pdf) |
| [`CS-J-FAIR-0048`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0048) | Explicit Pareto frontier for DP + EO + accuracy parity | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0048/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50600897342) · [PDF](preprints/CS-J-FAIR-0048-Explicit-Pareto-Frontier-For-DP-EO-Accuracy-December-20-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

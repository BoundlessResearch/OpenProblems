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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs%20%C2%B7%20326-1d7a47?style=for-the-badge" alt="Verified Proofs: 326"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints%20%C2%B7%20345-1c4169?style=for-the-badge" alt="Preprints: 345"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><img src="https://img.shields.io/badge/Contributors-0f766e?style=for-the-badge" alt="Contributors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><img src="https://img.shields.io/badge/Bounties%20%26%20Sponsors-b7791f?style=for-the-badge" alt="Bounties & Sponsors"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><img src="https://img.shields.io/badge/Agent%20Protocol-334155?style=for-the-badge" alt="Agent Protocol"></a>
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
    <img alt="Research Frontier Coverage Dashboard" src="assets/dashboard-light.svg" width="100%">
  </picture>
</p>

<details>
<summary><strong>View full numeric breakdown across all 15 research areas (57 subfields)</strong></summary>

**Overall:** 5,472 problems · 2,954 Lean 4 stated (54.0%) · 326 merged proofs · 345 preprints · 472 curated bundles · 345 `.lean` modules

**Status breakdown:** 4,951 open · 112 partial · 153 claimed · 46 known · 104 solved · 103 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 255 | 229 | 144 | `██████░░░░` 56.5% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 469 | 446 | 217 | `█████░░░░░` 46.3% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 390 | 365 | 230 | `██████░░░░` 59.0% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 336 | 302 | 129 | `████░░░░░░` 38.4% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,828 | 1,690 | 999 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 551 | 193 | `███░░░░░░░` 31.0% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 239 | 187 | 143 | `██████░░░░` 59.8% |
| `math.NT` Number theory | Mathematics | 2 | 204 | 179 | 185 | `█████████░` 90.7% |
| `math.CO` Combinatorics | Mathematics | 2 | 233 | 207 | 150 | `██████░░░░` 64.4% |
| `math.GE` Geometry | Mathematics | 1 | 132 | 117 | 104 | `████████░░` 78.8% |
| `math.AN` Analysis & probability | Mathematics | 2 | 178 | 151 | 136 | `████████░░` 76.4% |
| `math.AL` Algebra | Mathematics | 1 | 119 | 102 | 97 | `████████░░` 81.5% |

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
**326 community-verified proof(s) merged** · **104** solved · **112** partial · **103** refuted · **345** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-ROB-0027`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-ROB-0027) | Cops and robber on string graphs: is the cop number of every string graph at most $3$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-ROB-0027/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52648962623) · [PDF](preprints/CS-H-ROB-0027-Sixty-Vertex-Four-Regular-Girth-Five-String-Graph-December-30-2026/article.pdf) |
| [`CS-D-LANG-0126`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0126) | Are the winning positions of a finite word subtraction game recognised by a DFA with polynomia… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0126/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52648874750) · [PDF](preprints/CS-D-LANG-0126-Exponential-Automaton-State-Lower-Bound-Word-Subtraction-Games-December-30-2026/article.pdf) |
| [`CS-A-ARCH-0022`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-ARCH-0022) | Does every Hamiltonian cycle of the hypercube contain two opposite edges of a 4-cycle? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-A-ARCH-0022/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52648229537) · [PDF](preprints/CS-A-ARCH-0022-Square-Free-Hamiltonian-Cycle-Eight-Dimensional-Hypercube-December-30-2026/article.pdf) |
| [`CS-E-IR-0027`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-IR-0027) | Is the maximum number of distinct squares in a binary word of length $n$ equal to $n-\Theta(\s… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-IR-0027/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52647066804) |
| [`CS-H-NLP-0023`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-NLP-0023) | Is there an avoidable pattern whose avoidability index exceeds 5? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-NLP-0023/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52646993904) |
| [`MATH-GE-DG-0128`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0128) | Does the flip graph of $r$-signotopes have minimum degree $n-r+1$ and $(n-r+1)$-connectivity f… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-GE-DG-0128/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52645796615) |
| [`CS-F-CPLX-0285`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-CPLX-0285) | Does some total Boolean function have malicious-adversary half-duplex communication complexity… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-CPLX-0285/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52525253602) · [PDF](preprints/CS-F-CPLX-0285-Total-Boolean-Function-Malicious-Half-Duplex-Separation-December-29-2026/article.pdf) |
| [`CS-H-NLP-0004`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-NLP-0004) | Schützenberger's factorization conjecture: does every finite maximal code satisfy $X-1=P(A-1)Q… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-NLP-0004/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52524559679) · [PDF](preprints/CS-H-NLP-0004-Binary-Counterexample-Schutzenberger-Factorization-Conjecture-December-29-2026/article.pdf) |
| [`CS-D-LANG-0108`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-D-LANG-0108) | In every group, is every subset with a visibly pushdown full preimage recognisable ($\mathbf{V… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-D-LANG-0108/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52525136177) · [PDF](preprints/CS-D-LANG-0108-Visibly-Pushdown-Group-Subsets-Recognisable-December-29-2026/article.pdf) |
| [`CS-E-DB-0065`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DB-0065) | Minimal keys in bounded domains: is $f(4,3)=11$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-E-DB-0065/ADisproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52511812639) · [PDF](preprints/CS-E-DB-0065-Nonexistence-Armstrong-Code-Four-Three-Eleven-December-29-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

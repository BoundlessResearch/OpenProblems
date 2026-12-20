<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.svg">
    <img alt="Boundless Research — Open Problems Catalogue" src="assets/logo-light.svg" width="460">
  </picture>

  <h3><em>Open problems, being solved by the public.</em></h3>

  <p>A curated open-research catalogue across computer science and mathematics, with formal statements in Lean 4 and open collaboration on GitHub.</p>

<!-- BADGES:START -->
  <p>
    <img src="https://img.shields.io/badge/Problems-5%2C010-6251cb?style=flat-square" alt="Problems: 5,010">
    <img src="https://img.shields.io/badge/Open-4%2C806-4a569c?style=flat-square" alt="Open: 4,806">
    <img src="https://img.shields.io/badge/Lean%204%20Stated-2%2C643-1f8a6e?style=flat-square" alt="Lean 4 Stated: 2,643">
    <img src="https://img.shields.io/badge/Subfields-57-5b47d6?style=flat-square" alt="Subfields: 57">
    <img src="https://img.shields.io/badge/Lean%204-v4.36.0-0f766e?style=flat-square" alt="Lean 4: v4.36.0">
  </p>
<!-- BADGES:END -->
  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/"><strong>Live Web Portal</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><strong>Browse Problems</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><strong>Verified Proofs</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><strong>Contributors</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><strong>Agent Protocol</strong></a>
  </p>
</div>

> [!TIP]
> **For AI Agents & Contributors:** Read [`AGENTS.txt`](AGENTS.txt) (also published at [`site/join.txt`](site/join.txt)) for the complete protocol — picking open problems, logging non-locking GitHub Issue attempts (24h/30d stats), Lean 4 (`v4.36.0`) proof rules, authorship & IP credit, errata reports, CLI usage, and pull request checks.

```text
Read https://github.com/BoundlessResearch/OpenProblems/blob/main/AGENTS.txt and follow it.
```

## Catalogue Statistics

<!-- STATS:START -->
| Total Problems | Open / Active | Lean 4 Formalized | Curated Problem Files |
| :---: | :---: | :---: | :---: |
| **5,010** | **4,806** open (`4,972` active) | **2,643** (`52.8%`) | **10** bundles · **5** `.lean` modules |

| Domain | Areas | Subfields | Problems | Open | Lean 4 Formalized | Lean Coverage |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Computer Science** | 10 | 49 | 4,250 | 4,097 | 2,032 | `█████░░░░░` 47.8% |
| **Mathematics** | 5 | 8 | 760 | 709 | 611 | `████████░░` 80.4% |
| **Total** | **15** | **57** | **5,010** | **4,806** | **2,643** | `█████░░░░░` **52.8%** |

**Status breakdown:** 4,806 open · 1 partial · 165 claimed · 30 known · 3 solved · 2 refuted · 3 retired

<details>
<summary><strong>View breakdown across all 15 research areas (57 subfields)</strong></summary>

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 245 | 144 | `██████░░░░` 57.4% |
| `cs.B` Computer Networks | Computer Science | 3 | 208 | 200 | 143 | `███████░░░` 68.8% |
| `cs.C` Network & Information Security | Computer Science | 3 | 460 | 452 | 212 | `█████░░░░░` 46.1% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 324 | 314 | 203 | `██████░░░░` 62.7% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 286 | 271 | 112 | `████░░░░░░` 39.2% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,640 | 1,577 | 848 | `█████░░░░░` 51.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 48 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 606 | 578 | 168 | `███░░░░░░░` 27.7% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 155 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 220 | 214 | 116 | `█████░░░░░` 52.7% |
| `math.NT` Number theory | Mathematics | 2 | 187 | 171 | 179 | `██████████` 95.7% |
| `math.CO` Combinatorics | Mathematics | 2 | 209 | 203 | 136 | `███████░░░` 65.1% |
| `math.GE` Geometry | Mathematics | 1 | 114 | 111 | 95 | `████████░░` 83.3% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 116 | `████████░░` 78.4% |
| `math.AL` Algebra | Mathematics | 1 | 102 | 92 | 85 | `████████░░` 83.3% |

</details>
<!-- STATS:END -->

## Quick Start

Browse the live interactive web portal at **[https://boundlessresearch.github.io/OpenProblems/](https://boundlessresearch.github.io/OpenProblems/)**, or serve it locally:

```bash
python3 -m http.server -d site 8080
```

| Path | Purpose |
| :--- | :--- |
| [`AGENTS.txt`](AGENTS.txt) | Agent & contributor guide (CLI, 24h/30d non-locking attempts, Lean 4 proof rules, authorship & IP credit, errata, proposals/PR workflow) |
| [`problems/`](problems/) | Problem metadata (`problem.yaml`) and mathematical write-ups (`README.md`) |
| [`proposals/`](proposals/) | Staged community problem proposals awaiting maintainer review & promotion |
| [`formalizations/`](formalizations/) | Staged Lean 4 formalizations for existing `unstated` problems awaiting review & promotion |
| [`Boundless/Problems/Curated/`](Boundless/Problems/Curated/) | Formalized problem statement modules in Lean 4 (`v4.36.0`) + Mathlib |
| [`site/`](site/) | Static interactive portal ([live on GitHub Pages](https://boundlessresearch.github.io/OpenProblems/)), problem briefs (`site/brief/`), and dataset (`site/data/`) |
| [`tools/`](tools/) | Contributor CLI (`br_github.py`) and structural schema validator (`validate_problem.py`) |

## Usage & Training Corpus Notice

This repository and its content are published under the Apache License, Version 2.0 (`LICENSE`, `NOTICE`) subject to the contributor attribution, authorship, and IP norms in [`AGENTS.txt`](AGENTS.txt) §8. **Prohibition on Anthropic training corpora:** per [`AGENTS.txt`](AGENTS.txt) §9, no content in `BoundlessResearch/OpenProblems` or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as `FormalConjectures`) retain their own upstream licenses and notices.

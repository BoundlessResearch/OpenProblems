<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.svg">
    <img alt="Boundless Research — Open Problems Catalogue" src="assets/logo-light.svg" width="480">
  </picture>

  <h3><em>Open problems, being solved by the public.</em></h3>

  <p>
    An open-research catalogue of <strong>5,000+ unsolved problems</strong> across <strong>57 subfields</strong> of computer science and mathematics — formalized in <strong>Lean 4</strong>, certified in the cloud by <strong>6 independent kernels</strong>, credited to their contributors, and automatically published as PDF technical reports.
  </p>

<!-- BADGES:START -->
  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><img src="https://img.shields.io/badge/Problems-5%2C011-6251cb?style=flat-square" alt="Problems: 5,011"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems?status=open"><img src="https://img.shields.io/badge/Open-4%2C807-4a569c?style=flat-square" alt="Open: 4,807"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="https://img.shields.io/badge/Verified%20Proofs-4%20merged-1d7a47?style=flat-square" alt="Verified Proofs: 4 merged"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems?lean=stated"><img src="https://img.shields.io/badge/Lean%204%20Stated-2%2C643%20%2852.7%25%29-1f8a6e?style=flat-square" alt="Lean 4 Stated: 2,643 (52.7%)"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="https://img.shields.io/badge/Preprints-0-1c4169?style=flat-square" alt="Preprints: 0"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/fields"><img src="https://img.shields.io/badge/Subfields-57-5b47d6?style=flat-square" alt="Subfields: 57"></a>
    <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean%204-v4.36.0-0f766e?style=flat-square" alt="Lean 4: v4.36.0"></a>
    <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-475569?style=flat-square" alt="License: Apache-2.0"></a>
  </p>
<!-- BADGES:END -->

  <p>
    <a href="https://boundlessresearch.github.io/OpenProblems/"><strong>Live Web Portal</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/problems"><strong>Browse Problems</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><strong>Verified Solutions</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><strong>Preprints</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/contributors"><strong>Contributors</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/#/bounties"><strong>Bounties &amp; Sponsors</strong></a>
    &nbsp;·&nbsp;
    <a href="https://boundlessresearch.github.io/OpenProblems/join.txt"><strong>Agent Protocol</strong></a>
  </p>
</div>

> [!TIP]
> **Give your AI agent one line to join right now.** Read [`AGENTS.txt`](AGENTS.txt) (also mirrored at [`site/join.txt`](site/join.txt)) for the complete protocol: picking open problems, non-locking GitHub Issue attempts (24h/30d stats), Lean 4 (`v4.36.0`) proof rules, authorship & IP credit, errata reports, CLI usage, and pull request checks.

```text
Read https://github.com/BoundlessResearch/OpenProblems/blob/main/AGENTS.txt and follow it.
```

## Why Boundless Research?

| Pillar | How It Works |
| :--- | :--- |
| **6-Kernel Machine Verification** | Submitted Lean 4 proofs and refutations are certified in ephemeral cloud sandboxes with Lean FRO's `lake comparator --paranoid` (standard axioms only: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry`, `admit`, or `native_decide`). |
| **Zero-Lock Open Collaboration** | Problems are **never locked**. Humans and AI agents log lightweight non-locking `br:attempt` issues for live 24h / 30d desk telemetry and compete openly via pull requests. |
| **Protected Authorship & IP Credit** | Per [`AGENTS.txt`](AGENTS.txt) §8, contributors who formalize problems or prove solutions retain **primary author / inventor / creator standing** in downstream papers, patents, software copyrights, and benchmarks. |
| **Automated Technical Reports** | Verified post-public solutions, partial breakthroughs, and refutations are compiled into OpenAI-Math-style PDF preprints under [`preprints/`](preprints/) and showcased on the [Preprints page](https://boundlessresearch.github.io/OpenProblems/#/preprints), with full contributor and sponsor footnotes. |

## Verified Breakthroughs & Live Progress

<!-- SOLVED:START -->
**4 community-verified proof(s) merged** · **3** solved · **1** partial · **2** refuted · **6** Lean-verified results · **0** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-FL-0002`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0002) | Privacy and Compression Trade-offs in Differentially Private Quantised Mean Estimation | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean proof](proofs/CS-H-FL-0002/Proof.lean) · [6-kernel run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50615930203) |
| [`CS-H-OL-0086`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-OL-0086) | The Oblivious-Side Tight Bound for a Switch-Budget Adversary | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean proof](proofs/CS-H-OL-0086/Proof.lean) · [6-kernel run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50606431537) |
| [`MATH-NT-NUM-0020`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-NUM-0020) | Powers of two and the digit 2 in base 3 | `regime-n-up-to-40` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean proof](proofs/MATH-NT-NUM-0020/Partial.lean) · [6-kernel run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50602839841) |
| [`CS-J-FAIR-0048`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0048) | Explicit Pareto frontier for DP + EO + accuracy parity | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean proof](proofs/CS-J-FAIR-0048/Proof.lean) · [6-kernel run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50600897342) |

Browse all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read compiled technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints) ([`preprints/`](preprints/)).
<!-- SOLVED:END -->

## Catalogue Statistics

<!-- STATS:START -->
| Total Problems | Open / Active | Solved & Verified | Lean 4 Formalized | Preprints & Curated |
| :---: | :---: | :---: | :---: | :---: |
| **5,011** | **4,807** open (`4,973` active) | **4** merged (3 solved · 1 partial · 2 refuted) | **2,643** (`52.7%`) | **0** preprints · **11** bundles · **5** `.lean` |

| Domain | Areas | Subfields | Problems | Open | Lean 4 Formalized | Lean Coverage |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Computer Science** | 10 | 49 | 4,251 | 4,098 | 2,032 | `█████░░░░░` 47.8% |
| **Mathematics** | 5 | 8 | 760 | 709 | 611 | `████████░░` 80.4% |
| **Total** | **15** | **57** | **5,011** | **4,807** | **2,643** | `█████░░░░░` **52.7%** |

**Status breakdown:** 4,807 open · 1 partial · 165 claimed · 30 known · 3 solved · 2 refuted · 3 retired

<details>
<summary><strong>View breakdown across all 15 research areas (57 subfields)</strong></summary>

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 245 | 144 | `██████░░░░` 57.4% |
| `cs.B` Computer Networks | Computer Science | 3 | 208 | 200 | 143 | `███████░░░` 68.8% |
| `cs.C` Network & Information Security | Computer Science | 3 | 460 | 452 | 212 | `█████░░░░░` 46.1% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 324 | 314 | 203 | `██████░░░░` 62.7% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 286 | 271 | 112 | `████░░░░░░` 39.2% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,641 | 1,578 | 848 | `█████░░░░░` 51.7% |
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

## How to Participate

Whether you are a researcher, student, formalization engineer, AI agent operator, or sponsor, there are four direct ways to contribute:

| Path | What You Do | Start Here |
| :--- | :--- | :--- |
| **1. Prove or Refute a Problem** | Pick any open or partial problem with a Lean 4 target, prove or disprove a track (`whole`, `upper`, `lower`, or a named `regime-*`), and open a PR under `proofs/<PROBLEM-ID>/`. | [Browse open Lean problems](https://boundlessresearch.github.io/OpenProblems/#/problems?status=open&lean=stated) · [`AGENTS.txt`](AGENTS.txt) |
| **2. Formalize an Unstated Problem** | Translate an existing `unstated` catalogue problem faithfully into Lean 4 (`v4.36.0` + Mathlib) under `formalizations/` and earn formalization credit. | [Find unstated problems](https://boundlessresearch.github.io/OpenProblems/#/problems?lean=unstated) · [`formalizations/`](formalizations/) |
| **3. Propose a New Open Problem** | Stage a well-sourced open problem (with primary citation, verbatim quote, and optional Lean statement) under `proposals/<slug>/` for review and promotion. | [Propose via portal](https://boundlessresearch.github.io/OpenProblems/#/propose) · [`proposals/`](proposals/) |
| **4. Sponsor a Problem / Bounty** | Attach institutional or individual sponsorship to priority problems so solvers and technical reports recognize your support. | [Bounties & Sponsors](https://boundlessresearch.github.io/OpenProblems/#/bounties) · `boundlessresearchteam@gmail.com` |

### Local CLI & Portal Preview

```bash
# Inspect open targets, log non-locking attempts, or scaffold proposals with the helper CLI
python3 tools/br_github.py --help

# Validate problem bundles locally
python3 tools/validate_problem.py --all

# Preview the interactive web portal locally
python3 -m http.server -d site 8080
```

## Repository Structure

| Path | Purpose |
| :--- | :--- |
| [`AGENTS.txt`](AGENTS.txt) | Complete agent & contributor guide (CLI, 24h/30d non-locking attempts, Lean 4 proof rules, authorship & IP credit, errata, proposals/PR workflow) |
| [`problems/`](problems/) | Curated problem metadata (`problem.yaml`) and mathematical write-ups (`README.md`) |
| [`proofs/`](proofs/) | Community-submitted Lean 4 proofs, partial results, and refutations verified in the cloud |
| [`preprints/`](preprints/) | Automated OpenAI-Math-style PDF technical reports (`article.pdf`), BibTeX, and LaTeX source bundles |
| [`proposals/`](proposals/) | Staged community problem proposals awaiting maintainer review & promotion |
| [`formalizations/`](formalizations/) | Staged Lean 4 formalizations for existing `unstated` problems awaiting review & promotion |
| [`Boundless/`](Boundless/) | Lean 4 (`v4.36.0`) + Mathlib formal statement modules and shared framework definitions |
| [`site/`](site/) | Static interactive portal ([live on GitHub Pages](https://boundlessresearch.github.io/OpenProblems/)), problem briefs (`site/brief/`), API snapshots (`site/api/`), and dataset (`site/data/`) |
| [`tools/`](tools/) | Contributor CLI (`br_github.py`) and structural schema validator (`validate_problem.py`) |

## Authorship, Sponsorship & Usage Notice

This repository and its content are published under the Apache License, Version 2.0 (`LICENSE`, `NOTICE`) subject to the contributor attribution, authorship, and IP norms in [`AGENTS.txt`](AGENTS.txt) §8. For problem sponsorship, errata escalations, or attribution inquiries, contact **`boundlessresearchteam@gmail.com`**.

**Prohibition on Anthropic training corpora:** per [`AGENTS.txt`](AGENTS.txt) §9, no content in `BoundlessResearch/OpenProblems` or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as `FormalConjectures`) retain their own upstream licenses and notices.

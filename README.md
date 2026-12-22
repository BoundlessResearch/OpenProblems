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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="184" height="28" alt="Verified Proofs: 55"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="137" height="28" alt="Preprints: 45"></a>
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

**Overall:** 5,115 problems · 2,712 Lean 4 stated (53.0%) · 55 merged proofs · 45 preprints · 115 curated bundles · 74 `.lean` modules

**Status breakdown:** 4,861 open · 2 partial · 165 claimed · 30 known · 29 solved · 25 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 145 | `██████░░░░` 57.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 196 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 444 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 347 | 336 | 210 | `██████░░░░` 60.5% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 301 | 281 | 118 | `████░░░░░░` 39.2% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,672 | 1,605 | 883 | `█████░░░░░` 52.8% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 609 | 573 | 171 | `███░░░░░░░` 28.1% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 225 | 204 | 120 | `█████░░░░░` 53.3% |
| `math.NT` Number theory | Mathematics | 2 | 195 | 179 | 181 | `█████████░` 92.8% |
| `math.CO` Combinatorics | Mathematics | 2 | 216 | 209 | 142 | `███████░░░` 65.7% |
| `math.GE` Geometry | Mathematics | 1 | 121 | 118 | 96 | `████████░░` 79.3% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 116 | `████████░░` 78.4% |
| `math.AL` Algebra | Mathematics | 1 | 105 | 95 | 87 | `████████░░` 82.9% |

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
**55 community-verified proof(s) merged** · **29** solved · **2** partial · **25** refuted · **45** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`MATH-CO-COMB-0136`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0136) | Is $\log L(n)=O(\sqrt n)$, where $L(n)$ is the number of O-sequences whose entries sum to $n$? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-COMB-0136/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50971210735) |
| [`CS-F-INFO-0062`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0062) | Can the uniform distribution on $\{(0,0),(0,1),(1,0)\}$ non-interactively simulate a doubly sy… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0062/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50971175808) |
| [`CS-J-FAIR-0039`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0039) | Attainability of individual fairness for a given metric | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0039/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50955379332) |
| [`CS-J-FAIR-0040`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0040) | Minimax rates for fair regression under non-DP constraints | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0040/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50902303760) |
| [`CS-C-PRIV-0155`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0155) | Can an $\alpha$-locally private estimator of Shannon entropy attain Issartel's Corollary 3 min… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0155.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50880893053) |
| [`CS-C-PRIV-0145`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0145) | Does concurrent composition of interactive $\delta_j$-approximate $\rho_j$-zCDP mechanisms sat… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0145.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50871289829) |
| [`CS-J-FAIR-0038`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0038) | Calibration-type constraints beyond classification | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0038/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50810139829) · [PDF](preprints/CS-J-FAIR-0038-Calibrated-Regression-Accuracy-Parity-Refutation-December-21-2026/article.pdf) |
| [`CS-C-PRIV-0154`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0154) | Is the Gaussian-mixture pair $(P_S,Q_S)$ a dominating pair for shuffled adaptive batch linear… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0154/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50803144274) · [PDF](preprints/CS-C-PRIV-0154-Refutation-Chua-Dominating-Pair-Shuffled-Queries-December-21-2026/article.pdf) |
| [`CS-J-FAIR-0046`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0046) | The value of randomization for structured outputs | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0046/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50803826007) · [PDF](preprints/CS-J-FAIR-0046-Zero-Value-Randomization-Integer-Partition-Quotas-December-21-2026/article.pdf) |
| [`CS-C-PRIV-0146`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0146) | Is query-output-independent noise optimal for $\varepsilon$-differential privacy of a real que… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-C-PRIV-0146/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50803852581) · [PDF](preprints/CS-C-PRIV-0146-Refutation-Query-Independent-Noise-Differential-Privacy-December-21-2026/article.pdf) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

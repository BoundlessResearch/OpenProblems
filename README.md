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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="184" height="28" alt="Verified Proofs: 63"></a>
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

**Overall:** 5,168 problems · 2,749 Lean 4 stated (53.2%) · 63 merged proofs · 45 preprints · 168 curated bundles · 111 `.lean` modules

**Status breakdown:** 4,906 open · 2 partial · 165 claimed · 30 known · 36 solved · 26 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 244 | 145 | `██████░░░░` 57.8% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 195 | 144 | `███████░░░` 68.9% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 444 | 212 | `█████░░░░░` 46.0% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 360 | 349 | 212 | `██████░░░░` 58.9% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 311 | 291 | 123 | `████░░░░░░` 39.5% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,694 | 1,626 | 906 | `█████░░░░░` 53.5% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 91 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 612 | 574 | 174 | `███░░░░░░░` 28.4% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 225 | 200 | 120 | `█████░░░░░` 53.3% |
| `math.NT` Number theory | Mathematics | 2 | 197 | 181 | 182 | `█████████░` 92.4% |
| `math.CO` Combinatorics | Mathematics | 2 | 218 | 211 | 144 | `███████░░░` 66.1% |
| `math.GE` Geometry | Mathematics | 1 | 122 | 119 | 96 | `████████░░` 78.7% |
| `math.AN` Analysis & probability | Mathematics | 2 | 148 | 132 | 117 | `████████░░` 79.1% |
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
**63 community-verified proof(s) merged** · **36** solved · **2** partial · **26** refuted · **45** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-J-MECH-0134`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-MECH-0134) | Are weighted envy-freeability and $\mathrm{WEF}(1,1)$ compatible for $n\ge 3$ additive agents? | `whole` (disproof) | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-MECH-0134.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51217021582) |
| [`CS-F-LOG-0157`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0157) | Does van Benthem's preservation theorem for surjective bounded morphisms fail over finite fram… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-LOG-0157.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51216349165) |
| [`CS-H-FL-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0009) | Delayed Gradient Descent: Exact Spectral Characterisation, Optimal Stepsize, and the Cost of S… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0009/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51203096449) |
| [`CS-B-NET-0071`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-B-NET-0071) | Does a constant speedup make multirate Clos networks with unboundedly many stages rearrangeabl… | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-B-NET-0071.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51140869838) |
| [`CS-J-FAIR-0044`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0044) | Fair conformal prediction beyond coverage | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0044/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51108570818) |
| [`CS-J-FAIR-0009`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0009) | Adversarial robustness for structured and sequential fairness | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0009/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51028413460) |
| [`CS-H-FL-0013`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-FL-0013) | Wall-Clock Complexity under Heterogeneous Compute: the Order Statistic Replaces the Slowest Wo… | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-H-FL-0013/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51020224141) |
| [`CS-J-FAIR-0023`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0023) | Multi-group and overlapping-group fairness: rates and structure | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-J-FAIR-0023/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51000341122) |
| [`MATH-CO-COMB-0136`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0136) | Is $\log L(n)=O(\sqrt n)$, where $L(n)$ is the number of O-sequences whose entries sum to $n$? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-COMB-0136/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50971210735) |
| [`CS-F-INFO-0062`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-INFO-0062) | Can the uniform distribution on $\{(0,0),(0,1),(1,0)\}$ non-interactively simulate a doubly sy… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-INFO-0062/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/50971175808) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

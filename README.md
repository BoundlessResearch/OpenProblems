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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 336"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 346"></a>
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

**Overall:** 5,512 problems · 2,984 Lean 4 stated (54.1%) · 336 merged proofs · 346 preprints · 512 curated bundles · 375 `.lean` modules

**Status breakdown:** 4,980 open · 112 partial · 153 claimed · 46 known · 108 solved · 109 refuted · 4 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 255 | 229 | 144 | `██████░░░░` 56.5% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 186 | 141 | `███████░░░` 67.5% |
| `cs.C` Network & Information Security | Computer Science | 3 | 470 | 447 | 217 | `█████░░░░░` 46.2% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 393 | 368 | 230 | `██████░░░░` 58.5% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 342 | 308 | 133 | `████░░░░░░` 38.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,837 | 1,694 | 1,003 | `█████░░░░░` 54.6% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 100 | 89 | 49 | `█████░░░░░` 49.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 623 | 548 | 210 | `███░░░░░░░` 33.7% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 150 | 37 | `██░░░░░░░░` 23.6% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 258 | 205 | 148 | `██████░░░░` 57.4% |
| `math.NT` Number theory | Mathematics | 2 | 205 | 180 | 185 | `█████████░` 90.2% |
| `math.CO` Combinatorics | Mathematics | 2 | 233 | 205 | 150 | `██████░░░░` 64.4% |
| `math.GE` Geometry | Mathematics | 1 | 132 | 117 | 104 | `████████░░` 78.8% |
| `math.AN` Analysis & probability | Mathematics | 2 | 178 | 151 | 136 | `████████░░` 76.4% |
| `math.AL` Algebra | Mathematics | 1 | 120 | 103 | 97 | `████████░░` 80.8% |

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
**336 community-verified proof(s) merged** · **108** solved · **112** partial · **109** refuted · **346** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`CS-H-CI-0087`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0087) | Non-asymptotic and anytime-valid inference for the sensitivity bounds of confounded off-policy… | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0087.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52673766298) |
| [`CS-H-CI-0051`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0051) | A selection theory for the sensitivity parameter Gamma | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0051.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52673703445) |
| [`CS-H-CI-0058`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-H-CI-0058) | Non-asymptotic doubly robust e-processes | `whole` | [@benny108](https://boundlessresearch.github.io/OpenProblems/#/a/benny108) | [Lean](proofs/CS-H-CI-0058.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52673735860) |
| [`CS-F-GRPH-0531`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0531) | Can the first player secure half the gold in the gold grabbing game on every even connected bi… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0531/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660770502) · [PDF](preprints/CS-F-GRPH-0531-Fourteen-Vertex-Weighted-Bipartite-Counterexample-Gold-Grabbing-December-30-2026/article.pdf) |
| [`MATH-CO-RAM-0069`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0069) | Gyárfás–Lehel conjecture: can every $r$-edge-coloured complete bipartite graph be covered by $… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-RAM-0069/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660662756) · [PDF](preprints/MATH-CO-RAM-0069-Refutation-Gyarfas-Lehel-Bipartite-Component-Cover-Conjecture-December-30-2026/article.pdf) |
| [`CS-F-GRPH-0575`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0575) | Ubiquity of the consistently oriented double ray: must a digraph with arbitrarily many disjoin… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0575/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52661009640) |
| [`MATH-CO-COMB-0021`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-COMB-0021) | Erdős–Hajnal set mappings: does $H(n)-\log_2 n\to\infty$? | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/MATH-CO-COMB-0021/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660447261) |
| [`CS-F-OPT-0046`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-OPT-0046) | Can single-shuffle SGD beat reshuffling SGD and GD? Is $\/W_{SS}\/\le\/W_{RS}\/\le\/W_{GD}\/$… | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-OPT-0046/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660548485) |
| [`CS-F-LOG-0066`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-LOG-0066) | Is the word problem for the combinator $S$ decidable? | `whole` | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-LOG-0066/Proof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660495805) |
| [`CS-F-GRPH-0055`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-GRPH-0055) | Erdős Problem 740: infinite chromatic number without short odd cycles | `whole` (disproof) | [@ShaoweiWangGZHU](https://boundlessresearch.github.io/OpenProblems/#/a/ShaoweiWangGZHU) | [Lean](proofs/CS-F-GRPH-0055/Disproof.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52660603874) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

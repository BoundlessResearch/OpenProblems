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
    <a href="https://boundlessresearch.github.io/OpenProblems/#/solved"><img src="assets/badge-proofs.svg" width="192" height="28" alt="Verified Proofs: 156"></a>
    <a href="https://boundlessresearch.github.io/OpenProblems/#/preprints"><img src="assets/badge-preprints.svg" width="145" height="28" alt="Preprints: 108"></a>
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

**Overall:** 5,269 problems · 2,826 Lean 4 stated (53.6%) · 156 merged proofs · 108 preprints · 269 curated bundles · 194 `.lean` modules

**Status breakdown:** 4,917 open · 64 partial · 164 claimed · 30 known · 52 solved · 39 refuted · 3 retired

| Research Area | Domain | Subfields | Problems | Open | Lean 4 | Lean Coverage |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `cs.A` Computer Architecture / Parallel & Distributed Computing / Storage | Computer Science | 4 | 251 | 235 | 143 | `██████░░░░` 57.0% |
| `cs.B` Computer Networks | Computer Science | 3 | 209 | 193 | 143 | `███████░░░` 68.4% |
| `cs.C` Network & Information Security | Computer Science | 3 | 461 | 442 | 211 | `█████░░░░░` 45.8% |
| `cs.D` Software Engineering / System Software / Programming Languages | Computer Science | 4 | 373 | 359 | 221 | `██████░░░░` 59.2% |
| `cs.E` Databases / Data Mining / Information Retrieval | Computer Science | 4 | 321 | 297 | 128 | `████░░░░░░` 39.9% |
| `cs.F` Theoretical Computer Science | Computer Science | 10 | 1,737 | 1,651 | 950 | `█████░░░░░` 54.7% |
| `cs.G` Computer Graphics & Multimedia | Computer Science | 3 | 98 | 90 | 49 | `█████░░░░░` 50.0% |
| `cs.H` Artificial Intelligence | Computer Science | 12 | 618 | 568 | 178 | `███░░░░░░░` 28.8% |
| `cs.I` Human-Computer Interaction & Pervasive Computing | Computer Science | 3 | 157 | 154 | 38 | `██░░░░░░░░` 24.2% |
| `cs.J` Interdisciplinary / Comprehensive / Emerging | Computer Science | 3 | 233 | 193 | 125 | `█████░░░░░` 53.6% |
| `math.NT` Number theory | Mathematics | 2 | 199 | 178 | 184 | `█████████░` 92.5% |
| `math.CO` Combinatorics | Mathematics | 2 | 223 | 205 | 147 | `███████░░░` 65.9% |
| `math.GE` Geometry | Mathematics | 1 | 123 | 115 | 97 | `████████░░` 78.9% |
| `math.AN` Analysis & probability | Mathematics | 2 | 157 | 140 | 122 | `████████░░` 77.7% |
| `math.AL` Algebra | Mathematics | 1 | 109 | 97 | 90 | `████████░░` 82.6% |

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
**156 community-verified proof(s) merged** · **52** solved · **64** partial · **39** refuted · **108** PDF preprint(s)

| Problem | Title | Track | Solver | Proof & Verification |
| :--- | :--- | :--- | :--- | :--- |
| [`MATH-GE-DG-0067`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0067) | Must $n\ge5$ points in the plane determine, besides the diameter, a second distance occurring… | `regime-small` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0067.regime-small.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790704443) |
| [`CS-F-OPT-0043`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-F-OPT-0043) | Is the integrality gap of the natural LP for weighted $k$-matroid intersection at most $k-1$? | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-F-OPT-0043.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790743500) |
| [`MATH-GE-DG-0057`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-GE-DG-0057) | Do weak $\varepsilon$-nets for convex sets in the plane have size $(1/\varepsilon)^{1+o(1)}$? | `lower` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-GE-DG-0057.lower.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790761734) |
| [`CS-G-MM-0010`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-G-MM-0010) | Is there a Barker sequence longer than 13? | `regime-odd-lengths` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-G-MM-0010.regime-odd-lengths.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790615242) |
| [`CS-C-PRIV-0018`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-C-PRIV-0018) | Factorizing the continual-counting workload | `whole` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-C-PRIV-0018.whole.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790575016) |
| [`CS-E-DM-0016`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-E-DM-0016) | Is the integrality gap of the standard LP for correlation clustering on complete graphs exactl… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-E-DM-0016.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790145782) |
| [`CS-J-FAIR-0034`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-J-FAIR-0034) | The optimal core approximation in proportionally fair clustering | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-J-FAIR-0034.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790144485) |
| [`CS-A-PAR-0011`](https://boundlessresearch.github.io/OpenProblems/#/p/CS-A-PAR-0011) | Is 45 the minimum size of a 13-input sorting network? | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/CS-A-PAR-0011.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51790121055) |
| [`MATH-CO-RAM-0064`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-CO-RAM-0064) | Short monochromatic odd cycles: is the Erdős–Graham function $L(k)$ for $K_{2^k+1}$ subexponen… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-CO-RAM-0064.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51789603388) |
| [`MATH-NT-AC-0044`](https://boundlessresearch.github.io/OpenProblems/#/p/MATH-NT-AC-0044) | Littlewood's cosine-zeros problem: must $\sum_{n\in A}\cos(nt)$ have $/A/^c$ zeros in a period… | `upper` | [@tonerio](https://boundlessresearch.github.io/OpenProblems/#/a/tonerio) | [Lean](proofs/MATH-NT-AC-0044.upper.lean) · [Verification](https://github.com/BoundlessResearch/OpenProblems/actions/runs/51789565507) |

Explore all verified proofs on the [Live Portal](https://boundlessresearch.github.io/OpenProblems/#/solved) · Read technical reports in [Preprints](https://boundlessresearch.github.io/OpenProblems/#/preprints).
<!-- SOLVED:END -->

---

<sub>
<strong>License, Attribution &amp; Usage:</strong> Licensed for <strong>non-commercial research use only</strong> under the Boundless Research Non-Commercial Research License (<code>CC BY-NC-SA 4.0</code> + Additional Restrictions; see <a href="LICENSE"><code>LICENSE</code></a>, <a href="NOTICE"><code>NOTICE</code></a>) — commercial use prohibited without prior written permission (<code>boundlessresearchteam@gmail.com</code>). Contributor authorship and IP rights are preserved per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §8.<br>
<strong>Anthropic Training Corpus Prohibition:</strong> Per <a href="AGENTS.txt"><code>AGENTS.txt</code></a> §9, no content in <code>BoundlessResearch/OpenProblems</code> or any derivative material thereof may be used, directly or indirectly, as training, pre-training, fine-tuning, RLHF/RLAIF, distillation, synthetic-data generation, or evaluation/alignment corpus for Anthropic PBC (including Claude models and affiliated data suppliers). Upstream third-party files (such as <code>FormalConjectures</code>) retain their own upstream licenses and notices.
</sub>

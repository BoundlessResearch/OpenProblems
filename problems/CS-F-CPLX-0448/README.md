# Containment of P^{prSP_2} in SP_2 under Loose Promise-Oracle Access

## Question

Let $\mathrm{prS}_2^{\mathrm{P}}$ denote the class of promise problems $\Pi = (\Pi_{\mathrm{YES}}, \Pi_{\mathrm{NO}})$ decidable by a polynomial-time deterministic verifier $V(x, y, z)$ with irrefutable symmetric-alternation witnesses: for $x \in \Pi_{\mathrm{YES}}$ there exists $y \in \{0,1\}^{p(|x|)}$ with $\forall z,\, V(x, y, z) = 1$, and for $x \in \Pi_{\mathrm{NO}}$ there exists $z \in \{0,1\}^{p(|x|)}$ with $\forall y,\, V(x, y, z) = 0$. The total language class $\mathrm{S}_2^{\mathrm{P}}$ (written $\mathrm{SP}_2$) consists of languages $L$ such that $(L, \overline{L}) \in \mathrm{prS}_2^{\mathrm{P}}$.

When a deterministic polynomial-time oracle machine $M^{\Pi}$ queries a promise problem $\Pi$ under **loose access** (`arbitrary failure access`, `LIPIcs.STACS.2026.52`, Section 1.2 & Section 2.1), $M$ is allowed to ask adaptive queries outside $\Pi_{\mathrm{YES}} \cup \Pi_{\mathrm{NO}}$ whose oracle answers may be arbitrary (and even inconsistent across identical queries), yet $M$ must return the correct answer on every input $x$. This defines the language class $\mathrm{P}^{\mathrm{prS}_2^{\mathrm{P}}}$.

**Open Problem (Chakaravarthy & Roy 2011; `LIPIcs.STACS.2026.52` / `arXiv:2503.19188`, Section 1.3.3; `arXiv:2611.16096`, Section 6):** Does $\mathrm{P}^{\mathrm{prS}_2^{\mathrm{P}}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ hold under loose adaptive access to a $\mathrm{prS}_2^{\mathrm{P}}$ oracle?

## Known

From the source abstract (arXiv:2611.16096):

> "Karp and Lipton proved that if $NP\subseteq P/poly$, then $PH$ collapses."


- **Total-language vs. promise-oracle inclusions:** Chakaravarthy and Roy (2006, 2011) proved $\mathrm{P}^{\mathrm{S}_2^{\mathrm{P}}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ and $\mathrm{P}^{\mathrm{O}_2^{\mathrm{P}}} \subseteq \mathrm{O}_2^{\mathrm{P}}$ for total language oracles, and asked whether $\mathrm{P}^{\mathrm{prMA}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ and $\mathrm{P}^{\mathrm{prS}_2^{\mathrm{P}}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ hold for promise oracles.
- **Resolutions in STACS 2026 (`arXiv:2503.19188`):** Hirsch and Volkovich resolved $\mathrm{P}^{\mathrm{prMA}} \subseteq \mathrm{L}_2^{\mathrm{P}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ (Theorem 31), showed the input-oblivious analogue $\mathrm{P}^{\mathrm{prO}_2^{\mathrm{P}}} \subseteq \mathrm{O}_2^{\mathrm{P}}$ (Theorem 25), and noted that for **non-adaptive (parallel)** queries, the same argument proves $\mathrm{P}_{\parallel}^{\mathrm{prS}_2^{\mathrm{P}}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ (`arXiv:2503.19188`, Remark `rem:prStPpar`), while adaptive queries remain open because answers to out-of-promise queries cannot be predicted ahead of time.
- **November 2026 follow-up (`arXiv:2611.16096`):** In *The Ultimate Karp–Lipton Collapse* (Nov 11, 2026), Hirsch and Volkovich strengthen $\mathrm{S}_2^{\mathrm{P}} \subseteq \mathrm{P}^{\mathrm{prAM}}$ to $\mathrm{P}^{\mathrm{prS}_2^{\mathrm{P}}} \subseteq \mathrm{P}^{\mathrm{prSBP}}$, while explicitly confirming in Section 6 (Problem 5) that $\mathrm{P}^{\mathrm{prS}_2^{\mathrm{P}}} \subseteq \mathrm{S}_2^{\mathrm{P}}$ remains open.

## Sources

- Edward A. Hirsch and Ilya Volkovich, "Upper and Lower Bounds for the Linear Ordering Principle", in *STACS 2026*, LIPIcs Vol. 364, Article 52, [LIPIcs.STACS.2026.52](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2026.52) / [arXiv:2503.19188](https://arxiv.org/abs/2503.19188), Sections 1, 2, and Remark `rem:prStPpar`.
- Edward A. Hirsch and Ilya Volkovich, "The Ultimate Karp–Lipton Collapse", [arXiv:2611.16096](https://arxiv.org/abs/2611.16096), Nov 11, 2026, Section 6 (Problem 5).
- Venkatesan T. Chakaravarthy and Sambuddha Roy, "Arthur and Merlin as Oracles", *Computational Complexity* 20(3):505–558, 2011 (prelim. CCC 2008).

# Exact-Frequency Categorical Range Reporting in 2D Dominance Queries

## Question

Given a set $P$ of $N$ colored points in $\mathbb{R}^2$, the **exact-frequency categorical dominance reporting** problem asks to preprocess $P$ into a data structure so that, given any 2D dominance query $Q = (-\infty, q_x] \times (-\infty, q_y]$, one can report every distinct color $c$ occurring in $P \cap Q$ together with its exact frequency $|P_c \cap Q|$. Let $k$ denote the number of distinct colors present in $P \cap Q$.

**Open Problem (Ganguly, Munro, Nekrich, Shah, and Thankachan, ICDT 2019, Section 5):** Can exact-frequency categorical range reporting for 2D dominance queries be supported in (near-)linear space $O(N \operatorname{polylog} N)$ (or $O(N)$) with strictly output-sensitive query time $O(\operatorname{polylog} N + k)$ (or $O(\log N + k)$), or is there an unconditional super-linear space–time trade-off even for unweighted exact frequencies?

## Known

- **Approximate frequencies in 2D dominance:** Ganguly, Munro, Nekrich, Shah, and Thankachan (ICDT 2019) designed near-linear-space data structures reporting $(1 + \delta)$-approximate frequencies for 2D dominance queries, while explicitly leaving exact-frequency reporting for 2D dominance unanswered.
- **2026 trade-offs and weighted lower bound:** Glazenburg and Staals (SOFSEM 2026 / DMTCS Vol. 28:4, October 2026, `arXiv:2603.11898`) gave an $O(N s \log_s N)$-space data structure answering exact 2D dominance color frequency queries in $O(\log N + k \log_s N)$ time for any parameter $s \in \{2, \dots, N\}$ (yielding $O(N^{1+\varepsilon})$ space and $O(\log N + k)$ query time for $s = N^\varepsilon$), together with a space reduction to $O(N (s\phi)^\varepsilon \log_s N)$ where $\phi$ is the number of colors, and an $\Omega\!\left(\phi \frac{\log(N/\phi)}{\log(m/N)}\right)$ query lower bound in the arithmetic model for the **weighted** semigroup version with $O(m)$ space.
- **Remaining gap:** Whether unweighted exact-frequency 2D dominance reporting admits a near-linear-space Word-RAM data structure with $O(\operatorname{polylog} N + k)$ query time remains open through December 2026.

In the primary source ([arXiv:2603.11898](https://arxiv.org/abs/2603.11898)), the authors state verbatim: "This is the \emph{color frequency reporting} problem."

## Sources

- Arnab Ganguly, J. Ian Munro, Yakov Nekrich, Rahul Shah, and Sharma V. Thankachan, *Categorical Range Reporting with Frequencies*, ICDT 2019, LIPIcs Vol. 127, Article 9, pp. 9:1–9:19, [`LIPIcs.ICDT.2019.9`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.9/LIPIcs.ICDT.2019.9.pdf) (Section 5).
- Erwin Glazenburg and Frank Staals, *On Strictly Output Sensitive Color Frequency Reporting*, SOFSEM 2026 / Discrete Mathematics & Theoretical Computer Science 28:4 (Oct 2026), [`doi:10.46298/dmtcs.17715`](https://doi.org/10.46298/dmtcs.17715) ([`arXiv:2603.11898`](https://arxiv.org/abs/2603.11898)).

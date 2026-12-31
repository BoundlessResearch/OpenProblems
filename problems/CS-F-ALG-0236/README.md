# Parameterized Complexity of Discrete Exact Segment Covering with Unit Intervals (Disc-Exact-SC)

## Question

In **Discrete Exact Segment Covering ($\mathrm{Disc\text{-}Exact\text{-}SC}$)**, we are given a set $\Gamma$ of $n$ closed segments on the rational line, a finite set $\mathcal{I}$ of candidate unit intervals of length $1$ on the rational line, and an integer parameter $k \in \mathbb{N}$. A subset $\mathcal{I}' \subseteq \mathcal{I}$ **exactly covers** $\Gamma$ if every segment $S \in \Gamma$ has **precisely one** of its two endpoints contained in $\bigcup_{I \in \mathcal{I}'} I$ (and the other endpoint uncovered). In the continuous variant ($\mathrm{Cont\text{-}Exact\text{-}SC}$), the chosen unit intervals are unrestricted on the rational line.

Are $\mathrm{Disc\text{-}Exact\text{-}SC}$ and $\mathrm{Cont\text{-}Exact\text{-}SC}$ fixed-parameter tractable ($\mathrm{FPT}$, solvable in $f(k) \cdot |x|^{O(1)}$ time) parameterized by the solution size $k$, or are they $\mathrm{W}[1]$-hard?

## Known

From the source abstract (DOI:10.4230/LIPIcs.STACS.2020.13):

> "We study the problem of covering a set of segments on a line with the minimum number of unit-length intervals, where an interval covers a segment if at least one of the two endpoints of the segment falls in the unit interval."


- **Classical $\mathrm{NP}$-hardness even for uniform segment length:** Bergren, Eiben, Ganian, and Kanj (STACS 2020; SIDMA 2022, Theorem 1(i)) showed that all four variants ($\mathrm{Cont\text{-}SC}$, $\mathrm{Disc\text{-}SC}$, $\mathrm{Cont\text{-}Exact\text{-}SC}$, and $\mathrm{Disc\text{-}Exact\text{-}SC}$) remain $\mathrm{NP}$-hard even when all input segments have identical length.
- **Tractability for uniform segment lengths:** Restricted to instances where every segment has the same length, all four variants are $\mathrm{FPT}$ parameterized by $k$ (Theorem 1(ii)).
- **$\mathrm{W}[1]$-completeness of non-exact covering:** For general (variable-length) segments, both $\mathrm{Disc\text{-}SC}$ and $\mathrm{Cont\text{-}SC}$ are $\mathrm{W}[1]$-complete parameterized by $k$ via an FPT reduction from Multicolored Clique (Theorem 1(iii)).
- **Exact variants remain open:** Both STACS 2020 (pp. 13:4, 13:16) and the journal version in *SIAM Journal on Discrete Mathematics* (2022, Section 6 Question 1) leave the parameterized complexity of $\mathrm{Disc\text{-}Exact\text{-}SC}$ and $\mathrm{Cont\text{-}Exact\text{-}SC}$ open, with no resolution in 2020–2026 literature.

## Sources

- Dan Bergren, Eduard Eiben, Robert Ganian, and Iyad Kanj, *On Covering Segments with Unit Intervals*, 37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020), LIPIcs Vol. 154, Article 13, pp. 13:1–13:17, Sections 1, 2.1, & 6: https://drops.dagstuhl.de/storage/00lipics/lipics-vol154-stacs2020/LIPIcs.STACS.2020.13/LIPIcs.STACS.2020.13.pdf
- Dan Bergren, Eduard Eiben, Robert Ganian, and Iyad Kanj, *On Covering Segments with Unit Intervals*, SIAM Journal on Discrete Mathematics 36(2):1201–1231 (2022), Section 6 Question 1: https://doi.org/10.1137/20M1331819

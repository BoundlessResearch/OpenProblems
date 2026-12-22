# Is Longest Detour fixed-parameter tractable on directed graphs?

## Question

Longest Detour: given a directed graph $D$, vertices $s,t$ with $t$ reachable from $s$, and an integer $k\ge0$, does $D$ contain a simple directed $s$–$t$ path with at least $\mathrm{dist}_D(s,t)+k$ arcs? Is there an algorithm solving it in time $f(k)\cdot|I|^{O(1)}$ for some function $f$ on all digraphs?

## Known

Posed by Bezáková, Curticapean, Dell and Fomin (ICALP 2017), who gave FPT algorithms on undirected graphs and for the exact-detour variant on digraphs; stated as Open Problem 6 in the survey of Gutin and Mnich (arXiv:2207.12278v2, 2024): "Is Longest Detour fixed-parameter tractable on digraphs?" and "For digraphs, the parameterized complexity of Longest Detour remains unknown." Fomin, Golovach, Lochet, Sagunov, Simonov and Saurabh (STACS 2022, arXiv:2201.03318) give faster undirected algorithms and an FPT algorithm on digraph classes where 3-Disjoint Paths is polynomial (e.g. planar digraphs); Jacob, Włodarczyk and Zehavi (arXiv:2301.06105) reduce this to classes where 2-Disjoint Paths is polynomial. Even $k=1$ on general digraphs is open. Nearest site entries concern induced detours (CS-F-CPLX-0092, CS-F-CPLX-0101). arXiv and web searches in December 2026 found no resolution.

## Sources

- [A Survey on Graph Problems Parameterized Above and Below Guaranteed Values](https://arxiv.org/abs/2207.12278)

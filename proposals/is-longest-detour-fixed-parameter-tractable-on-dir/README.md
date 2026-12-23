# Is Longest Detour fixed-parameter tractable on directed graphs?

## Question

Longest Detour: given a directed graph $D$, vertices $s,t$ with $t$ reachable from $s$, and an integer $k\ge0$, does $D$ contain a simple directed $s$–$t$ path with at least $\mathrm{dist}_D(s,t)+k$ arcs? Is there an algorithm solving it in time $f(k)\cdot|I|^{O(1)}$ for some computable function $f$ on all digraphs?

## Known

Posed by Bezáková, Curticapean, Dell and Fomin (ICALP 2017), who gave FPT algorithms on undirected graphs and for the exact-detour variant on digraphs; stated as Open Problem 6 in the survey of Gutin and Mnich (`arXiv:2207.12278v2`, 2024): *"Is Longest Detour fixed-parameter tractable on digraphs?"* and *"For digraphs, the parameterized complexity of Longest Detour remains unknown."* Fomin, Golovach, Lochet, Sagunov, Simonov and Saurabh (STACS 2022, `arXiv:2201.03318`) give faster undirected algorithms and an FPT algorithm on digraph classes where 3-Disjoint Paths is polynomial (e.g. planar digraphs); Jacob, Włodarczyk and Zehavi (`arXiv:2301.06105`) reduce this to classes where 2-Disjoint Paths is polynomial.

The $k = 1$ special case on general unweighted (and positively weighted) directed graphs — the *next-to-shortest path* problem — was recently solved in polynomial time by Kuowen Chen, Nicole Wein, and Yiran Zhang ("A Polynomial-Time Algorithm for the Next-to-Shortest Path Problem on Positively Weighted Directed Graphs", `arXiv:2511.04345`, v1 Nov 2025 / v2 Jul 2026, FOCS 2026; $O(n^4 m^3 \log n)$ time) and improved by Shisheng Li ("Local Representatives and Shortest Completions for Next-to-Shortest Paths in Directed Graphs", `arXiv:2609.22940`, Sep 2026; $O(n^3 (m + n \log n))$ time, $O(n^3 m)$ unweighted). However, fixed $k \ge 2$ and general fixed-parameter tractability in $k$ on arbitrary digraphs remain open as of December 2026. Nearest site entries concern induced detours (`CS-F-CPLX-0092`, `CS-F-CPLX-0101`).

## Sources

- [Gutin & Mnich, A Survey on Graph Problems Parameterized Above and Below Guaranteed Values (arXiv:2207.12278v2)](https://arxiv.org/abs/2207.12278)
- [Chen, Wein & Zhang, A Polynomial-Time Algorithm for the Next-to-Shortest Path Problem on Positively Weighted Directed Graphs (FOCS 2026, arXiv:2511.04345)](https://arxiv.org/abs/2511.04345)
- [Li, Local Representatives and Shortest Completions for Next-to-Shortest Paths in Directed Graphs (arXiv:2609.22940)](https://arxiv.org/abs/2609.22940)

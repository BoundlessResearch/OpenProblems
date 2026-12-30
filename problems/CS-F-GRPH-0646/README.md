# Three-Colorability of Planar Graphs Excluding Cycles of Lengths Four, Five, and Six

## Question

A simple finite graph $G = (V, E)$ is **planar** (equivalently by Kuratowski's theorem, contains no subdivision of $K_5$ or $K_{3,3}$) and **$3$-colorable** if its vertices can be partitioned into three independent sets (proper $3$-vertex coloring). Because $K_4$ is planar with chromatic number $4$, either $3$-cycles or $4$-cycles must be excluded to guarantee $3$-colorability. Grötzsch (1959) proved that triangle-free planar graphs are $3$-colorable, whereas Steinberg conjectured (1976) that planar graphs without $4$- and $5$-cycles are $3$-colorable.

After Cohen-Addad, Hebdige, Král', Li, and Salgado (2017) disproved Steinberg's conjecture, attention returned to Erdős's relaxation: for which $C \ge 5$ is every planar graph without cycles of lengths $4, 5, \dots, C$ guaranteed to be $3$-colorable? Borodin, Glebov, Raspaud, and Salavatipour (2005) settled $C = 7$, proving that planar graphs without cycles of length $4$ through $7$ are $3$-colorable, leaving $C = 6$ as the sole remaining boundary case between the counterexamples at $C = 5$ and the theorem at $C = 7$.

**Open Problem (Erdős / Borodin et al. 2005; cited in `arXiv:2305.02414v2`, Section 1, p. 1):** Is every planar graph with no cycles of length $4$, $5$, or $6$ properly $3$-colorable?

## Known

- **Counterexamples at $\{4, 5\}$ ($C = 5$):** Cohen-Addad, Hebdige, Král', Li, and Salgado (*J. Combin. Theory Ser. B* 122, 2017) constructed a planar graph with no $4$- or $5$-cycles (nor adjacent $3$-cycles) that is not $3$-colorable, disproving Steinberg's conjecture.
- **Positive bound at $\{4, 5, 6, 7\}$ ($C = 7$):** Borodin, Glebov, Raspaud, and Salavatipour (*J. Combin. Theory Ser. B* 93(2):303–311, 2005) proved that every planar graph without cycles of length $4, 5, 6,$ or $7$ is $3$-colorable (strengthened in 2012/2013 to excluding triangular cycles of length $4$–$7$).
- **Fractional, improper, and DP-coloring progress:** Dvořák and Hu (2019) proved planar graphs without $4$- or $5$-cycles have fractional chromatic number at most $11/3$; Kelly, Kolichala, McFarland, and Su (`arXiv:2305.02414v2`, *J. Graph Theory* 2026) proved that every $4$-cycle-free planar graph has independence ratio at most $4 - 1/30$ (and $4 - 2/9$ without adjacent triangles or triangles sharing an edge with a $5$-cycle). Recent 2025–2026 planar coloring papers address weaker excluded sets or $\mathrm{DP}$-/$k$-colorings (e.g., `arXiv:2501.07129`, `arXiv:2605.23647`), leaving $\{4, 5, 6\}$-cycle-free $3$-colorability open.

In the primary source ([arXiv:2305.02414](https://arxiv.org/abs/2305.02414)), the authors state verbatim: "We prove that every $n$-vertex planar graph $G$ with no triangle sharing an edge with a 4-cycle has independence ratio $n/\alpha(G) \leq 4 - \varepsilon$ for $\varepsilon = 1/30$."

## Sources

- Tom Kelly, Sid Kolichala, Caleb McFarland, and Jatong Su, "The independence ratio of 4-cycle-free planar graphs", *Journal of Graph Theory* (2026), [arXiv:2305.02414](https://arxiv.org/abs/2305.02414), v2 Mar 17, 2026, Section 1.
- Oleg V. Borodin, Alexey N. Glebov, Andre Raspaud, and Mohammad R. Salavatipour, "Planar graphs without cycles of length from 4 to 7 are 3-colorable", *Journal of Combinatorial Theory, Series B* 93(2):303–311, 2005.
- Vincent Cohen-Addad, Michael Hebdige, Daniel Král', Zhentao Li, and Esteban Salgado, "Steinberg's Conjecture is false", *Journal of Combinatorial Theory, Series B* 122:452–456, 2017.

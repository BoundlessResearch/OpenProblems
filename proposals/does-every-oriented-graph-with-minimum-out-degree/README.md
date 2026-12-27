# Does every oriented graph with minimum out-degree $\delta$ contain a directed path of length $2\delta$?

## Question

Let $D$ be a finite oriented graph, i.e. a digraph with no loops and no pair of opposite arcs (irreflexive and asymmetric), on at least one vertex, in which every vertex has out-degree at least $\delta$. Must $D$ contain a directed path of length $2\delta$, that is $2\delta+1$ distinct vertices $v_0,v_1,\dots,v_{2\delta}$ with an arc $v_i\to v_{i+1}$ for each $i$? This is the girth-$3$ case of Thomassé's conjecture. The bound would be best possible, as regular tournaments on $2\delta+1$ vertices show.

## Known

Cheng and Keevash ("On the length of directed paths in digraphs", arXiv:2402.16776v4) state this as Conjecture 1: "Any oriented graph with minimum out-degree $\delta$ contains a directed path of length $2\delta$", noting it is the girth-$3$ case of Thomassé's conjecture and is highlighted as an unsolved problem in the Bang-Jensen and Gutin textbook. They disprove the natural strengthening to girth $g\ge4$ (where the conjectured length was $g\delta$) and, for girth $3$, prove only the weaker bound: every oriented graph with minimum out-degree $\delta$ contains a directed path of length $1.5\delta$. The case $g=3$ (the $2\delta$ bound) remains open. The only surrounding 2025-26 progress is asymptotic: Ren, Xue and Yang (arXiv:2611.29486) prove a directed path of length $2\delta-O(\delta\log\log\delta/\log\delta)$, which does not reach the exact $2\delta$ bound. Related but distinct site entries: CS-F-GRPH-0487 (Bermond-Thomassen conjecture on disjoint directed cycles) and CS-F-GRPH-0285 (a different out-degree/subdigraph gap). arXiv and web searches in December 2026 found no resolution.

## Sources

- [On the length of directed paths in digraphs](https://arxiv.org/abs/2402.16776)

# Do four colors suffice for conflict-free coloring of unit-disk intersection graphs?

## Question

In the closed-neighborhood conflict-free coloring model, a $k$-coloring assigns one of $k$ colors to the vertices of a graph $G$ so that every vertex $v$ has at least one conflict-free neighbor in its closed neighborhood $N[v]=N(v)\cup\{v\}$, i.e. a vertex whose color occurs exactly once in $N[v]$. Given a finite family of unit disks (radius $1$) in the plane, form the intersection graph on their centers, where two disks are adjacent iff their centers lie at distance at most $2$ (squared distance at most $4$). Fekete and Keldenich showed that six colors always suffice and conjectured that four do. Does every finite unit-disk intersection graph admit a closed-neighborhood conflict-free coloring using at most four colors?

## Known

Fekete and Keldenich (arXiv:1709.03876, "Conflict-Free Coloring of Intersection Graphs", ISAAC 2017) prove that deciding whether a unit-disk intersection graph admits a conflict-free one-coloring is NP-complete, and that six colors always suffice (via an algorithm coloring restricted-height strips with two colors). They conjecture four colors suffice, which they establish for unit squares. From the abstract: "We conjecture that four colors are sufficient, which we prove for unit squares instead of unit disks." Caveat: the paper studies the CLOSED-neighborhood variant (each $v$ needs a uniquely colored vertex in $N[v]$, which includes $v$), not the open-neighborhood (pointed) variant, which is a different problem; the formalization matches the closed variant. Later work (e.g. Bhyravarapu, Hartmann, Hoang, Kalyanasundaram, Reddy, arXiv:2105.08693) gives constant upper bounds but studies the open-neighborhood variant and does not settle the four-color question. arXiv title and phrase searches and a web search in December 2026 found no resolution. Related conflict-free coloring entries: coloring points with respect to rectangles (CS-B-WIRE-0005) and the proper conflict-free chromatic number $\chi_{\mathrm{pcf}}$ (CS-F-GRPH-0529).

## Sources

- [Conflict-Free Coloring of Intersection Graphs](https://arxiv.org/abs/1709.03876)

# Strong majority edge-colouring conjecture: is $\mathrm{Maj}'(G)\le4$ for every admissible graph?

## Question

A strong majority edge-colouring of a finite simple graph $G$ is a colouring of $E(G)$ such that for every edge $e$ and every colour $\alpha$, at most half of the edges adjacent to $e$ receive colour $\alpha$. Such a colouring exists exactly when no edge is adjacent to exactly one other edge (i.e. $G$ has no $K_{1,2}$ component / pendant path of length two); isolated edges ($K_2$ components) have $0$ adjacent edges and satisfy $2 \cdot 0 \le 0$ vacuously under any colouring, so requiring every edge to be adjacent to at least two other edges (admissible graphs without isolated edges) is logically equivalent for the conjecture. The strong majority index $\mathrm{Maj}'(G)$ is the least number of colours in such a colouring. Is $\mathrm{Maj}'(G)\le4$ for every admissible graph $G$?

## Known

Introduced by Kalinowski, Kamyczura, Pilśniak and Woźniak (`arXiv:2605.23828`, May 2026), who prove that $\mathrm{Maj}'(G)$ is bounded by a universal constant over all admissible graphs and state: *"We conjecture that this constant is as small as 4 and confirm this conjecture for numerous graph classes."* The bound $4$ would be best possible (there are admissible graphs with $\mathrm{Maj}'(G)=4$, e.g. subdivided snarks), and the source proves the bound for graphs of minimum degree $\delta\ge7$ and other classes. Antoniuk, Prorok and Salia (`arXiv:2607.00212`, June 2026) improve the universal upper bound from $8$ to $5$ and prove $\mathrm{Maj}'(G)\le4$ for graphs with no vertex of degree $2$ or $4$; Pękała and Przybyło (`arXiv:2608.04122`, August 2026) prove $\mathrm{Maj}'(G)\le3$ whenever $\delta\ge5$. The full conjecture $\mathrm{Maj}'(G)\le4$ for all admissible graphs remains open. This is distinct from the Pękała–Przybyło $\frac1k$-majority minimum-degree-$k^2$ threshold (`CS-F-GRPH-0591`), which asks a different question about vertex degrees rather than a universal constant bound on edge-adjacency. arXiv title and full-text searches and a web search in December 2026 found no resolution.

## Sources

- [Strong majority colorings of graphs](https://arxiv.org/abs/2605.23828)
- [Strong Majority Edge-Coloring](https://arxiv.org/abs/2607.00212)
- [On Strong Majority Edge Colourings with Few Colours](https://arxiv.org/abs/2608.04122)

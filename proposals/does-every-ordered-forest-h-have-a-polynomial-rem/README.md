# Does every ordered forest $H$ have a polynomial removal lemma, i.e. does every ordered graph that is $\varepsilon$-far from $H$-free contain $\mathrm{poly}(\varepsilon)\,n^{|V(H)|}$ copies of $H$ (the Gishboliner–Tomon conjecture)?

## Question

An ordered graph has a linearly ordered vertex set; a copy of an ordered graph $H$ in an ordered graph $G$ is an order-preserving injection $V(H)\to V(G)$ mapping edges to edges. An $n$-vertex ordered graph $G$ is $\varepsilon$-far from $H$-free if at least $\varepsilon n^2$ edges must be deleted to destroy all copies of $H$. Is it true that for every ordered forest $H$ on $t$ vertices there are $c,k>0$ such that every $n$-vertex ordered graph that is $\varepsilon$-far from $H$-free contains at least $c\,\varepsilon^k n^t$ copies of $H$?

## Known

Gishboliner and Šimić, "Polynomial removal lemma for ordered matchings" (arXiv:2307.01652v2, February 2025): Gishboliner and Tomon "conjectured that the (non-induced) $H$-removal lemma has polynomial bounds if and only if the ordered core of $H$ is an (ordered) forest. As observed in [14], to prove this conjecture it suffices to show that the $H$-removal lemma has polynomial bounds for every ordered forest $H$." Their Theorem 1 proves it for every ordered matching (and for matchings in uniform hypergraphs), with $(\varepsilon/C)^C n^t$ copies and $C=O(t^2)$; they write "It would be interesting to extend this result to other families of ordered forests, such as ordered paths." The ordered removal lemma itself (with tower-type bounds) is due to Alon, Ben-Eliezer and Fischer; Gishboliner and Tomon characterised the ordered graphs with a polynomial induced removal lemma. The question asked here (every ordered forest) is exactly the "if" half of the Gishboliner–Tomon conjecture: the ordered core of a forest is a subgraph and hence a forest, and conversely the observation above reduces the "if" half to forests. Related site entries: the polynomial induced $C_4$-removal lemma and the Korándi–Pach–Tomon conjecture on ordered forest bigraphs (CS-F-GRPH-0217). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Polynomial removal lemma for ordered matchings](https://arxiv.org/abs/2307.01652)

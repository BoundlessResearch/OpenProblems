# Is Spanning Tree Congestion polynomial-time solvable on cographs?

## Question

For a connected graph $G$ and a spanning tree $T$ of $G$, the congestion of a tree edge $e\in E(T)$ is the number of edges $\{x,y\}\in E(G)$ whose unique $x$–$y$ path in $T$ passes through $e$; equivalently, the number of edges of $G$ with exactly one endpoint in the component of $T-e$ that is cut off by $e$. The spanning tree congestion $\mathrm{stc}(G)$ is $\min_T \max_{e\in E(T)} \mathrm{cng}_{G,T}(e)$. The Spanning Tree Congestion (STC) problem asks, given $G$ and an integer $k$, whether $\mathrm{stc}(G)\le k$. A cograph is a graph with no induced $P_4$ (four-vertex path), equivalently a graph of clique-width at most two. Is STC solvable in polynomial time when the input graph $G$ is restricted to cographs (or is it NP-hard there)?

## Known

The problem was posed by Okamoto, Otachi, Uehara and Uno ("Hardness Results and an Exact Exponential Algorithm for the Spanning Tree Congestion Problem", Journal of Graph Algorithms and Applications 15(6), 727-751, 2011). They prove STC is NP-hard even on split graphs and on chain graphs, give an $O^*(2^n)$-time exact algorithm, and treat the complexity on cographs as open: the abstract states "Although the complexity of STC for cographs remains unsettled, we provide a constant-factor approximation algorithm for them", and the conclusion states "The complexity of STC for some important graph classes such as cographs and interval graphs remains unsettled." Their positive results for cographs are a factor-3 polynomial-time approximation (via the join decomposition $G=G_1\oplus G_2$) and a linear-time exact algorithm for chordal cographs (trivially perfect graphs), which have a universal vertex. Bodlaender, Fomin, Golovach, Otachi and van Leeuwen earlier showed STC is polynomial-time solvable for fixed congestion $k\le 3$; the $k=4$ case is a separate open decision question (see related entry). The interval-graph case mentioned alongside cographs was subsequently settled: Lampis, Mitsou, Nemery, Otachi, Vasilakis and Vaz ("Parameterized Spanning Tree Congestion", arXiv:2410.08314, MFCS 2025) prove STC NP-hard on interval graphs and strengthen the clique-width hardness, but this does not resolve the cograph (clique-width $\le 2$) case. arXiv and web searches (December 2026) found no resolution of the cograph case; recent work only settles neighbouring classes (e.g. trivially perfect / chordal cographs and other subclasses).

## Sources

- [Hardness Results and an Exact Exponential Algorithm for the Spanning Tree Congestion Problem](https://jgaa.info/index.php/jgaa/article/view/paper246)
- [Parameterized Spanning Tree Congestion](https://arxiv.org/abs/2410.08314)

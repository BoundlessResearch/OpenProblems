# Can a stable matching be found in polynomial time in hypergraphs whose incidence matrix is the transpose of a network matrix?

## Question

A hypergraph $H=(V,E)$ has a finite family $E$ of nonempty hyperedges and incidence matrix $A\in\{0,1\}^{V\times E}$, $A_{ve}=1$ iff $v\in e$; each vertex $v$ has a strict order $\succ_v$ on the hyperedges containing it. A matching $M\subseteq E$ has every vertex in at most one hyperedge of $M$; an unchosen $e$ is dominated at $v\in e$ if $v$ lies in some $f\in M$ with $f\succ_v e$, and $M$ is stable if every $e\notin M$ is dominated at some vertex. A network matrix of an oriented tree $T$ has the arcs of $T$ as rows and, as columns, path vectors of ordered pairs $(s,t)$ of tree vertices (entry $1$ on arcs the $s$–$t$ path traverses forwards, $-1$ backwards, $0$ otherwise). Is there a polynomial-time algorithm that, given a hypergraph whose incidence matrix is the transpose of a network matrix together with strict preferences, outputs a stable matching?

## Known

Csáji (Finding Integral Stable Matchings is PPAD-Complete, arXiv:2611.28976, November 2026) proves that finding a stable matching is PPAD-complete in unimodular hypergraphs, even linear ones with hyperedges of size at most three and vertex degrees at most three, and that stable $b$-matching is PPAD-complete even for network hypergraphs with capacities. Chandrasekaran and Kalathur (Polynomial-time Stable Matching in Network Hypergraphs, arXiv:2608.24728, August 2026) give a polynomial algorithm when the incidence matrix is a network matrix. Existence holds for all unimodular hypergraphs (Biró, Csáji and Schlotter, Stable Hypergraph Matching in Unimodular Hypergraphs, ICALP 2025, arXiv:2502.08827), in particular for transposes of network matrices, which are totally unimodular, so the question is purely algorithmic. Since Seymour's decomposition builds totally unimodular matrices from network matrices, their transposes and one exceptional matrix, Csáji lists as open: "Is SHM polynomial on hypergraphs whose incidence matrix is the transpose of a network matrix?" Recognising such hypergraphs is polynomial, so it does not matter whether the tree is given. arXiv searches (title stable and hypergraph; abstract "stable matching" and unimodular) and a web search in December 2026 found no resolution. Related: CS-A-PAR-0004 (stable marriage in NC).

## Sources

- [Finding Integral Stable Matchings is PPAD-Complete: Unimodular Hypergraphs, Network $b$-Matchings, and Kernels in Perfect Graphs](https://arxiv.org/abs/2611.28976)
- [Polynomial-time Stable Matching in Network Hypergraphs](https://arxiv.org/abs/2608.24728)

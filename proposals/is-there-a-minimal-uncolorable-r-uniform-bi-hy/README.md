# Is there a minimal uncolorable $r$-uniform bi-hypergraph of every order $n\ge(r-1)^2+1$ for each $r\ge3$?

## Question

A bi-hypergraph (mixed hypergraph in which every edge is simultaneously a C-edge and a D-edge) on vertex set $V$ with edge set $E$ is properly colorable if there is a coloring $c:V\to\mathbb N$ such that every edge $e\in E$ contains two vertices of the same color and two vertices of distinct colors (so no edge is monochromatic or rainbow). Call an $r$-uniform bi-hypergraph $H=(V,E)$ minimal uncolorable if $H$ is not properly colorable, every vertex lies in at least one edge, and deleting any single edge yields a properly colorable hypergraph; write $\mathrm{MUC}(n,r)$ for the set of minimal uncolorable $r$-uniform bi-hypergraphs of order $n=|V|$. Is it true that for every integer $r\ge3$ and every $n\ge(r-1)^2+1$ the set $\mathrm{MUC}(n,r)$ is nonempty?

## Known

The conjecture is Conjecture 1 of Meiqiao Zhang, Fengming Dong and Ruixue Zhang, "On the colorability of bi-hypergraphs" (arXiv:2310.06464v1, 10 October 2023), stated verbatim as: "For any $n,r\in\mathbb N$ with $r\ge3$ and $n\ge(r-1)^2+1$, the set $\mathrm{MUC}(n,r)$ is not empty." The paper proves the case $r=3$ (showing $\mathrm{MUC}(n,3)\neq\varnothing$ for every $n\ge6$) and gives an upper bound on $\ell(n,3)$, the minimum number of edges of such a hypergraph. For $r\ge4$ its results point the other way: it uses the Lovász local lemma to show every $r$-uniform bi-hypergraph is colorable when each edge meets fewer than $(r-1)^{r-1}e^{-1}-1$ others, and observes that uncolorable $r$-uniform bi-hypergraphs with $r\ge4$ must have many edges, so the existence question for $r\ge4$ is left open. The related Tuza–Voloshin question on the minimum number of edges of a minimal uncolorable $r$-uniform bi-hypergraph is also recorded as open. An arXiv title/abstract search for "bi-hypergraph" and a web search (December 2026) found no later paper settling the $r\ge4$ cases; the only other bi-hypergraph-colorability paper indexed is the source itself.

## Sources

- [On the colorability of bi-hypergraphs](https://arxiv.org/abs/2310.06464)

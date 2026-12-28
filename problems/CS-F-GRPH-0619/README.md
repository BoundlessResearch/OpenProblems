# Does every non 2-mixing oriented graph have maximum average degree at least 4?

## Question

An oriented graph is a digraph with no loops and no pair of opposite arcs. A 2-dicolouring colours the vertices with two colours so that no colour class induces a directed cycle. Two 2-dicolourings are adjacent if they differ on exactly one vertex; the oriented graph is 2-mixing if its 2-dicolouring graph is connected. The maximum average degree mad(D) is the maximum, over non-empty vertex sets $S$, of the average degree $2|A(D[S])|/|S|$ of the underlying graph of the induced subdigraph. Conjecture: every oriented graph that is not 2-mixing satisfies $\mathrm{mad}(D)\ge 4$. Is this true?

## Known

Bousquet, Havet, Nisse, Picasarri-Arrieta and Reinald ("Digraph redicolouring", arXiv:2301.03417v2, 2 Oct 2023) write in the abstract: "We conjecture that every non $2$-mixing oriented graph has maximum average degree at least $4$, and we provide some support for this conjecture by proving it on the special case of $2$-freezable oriented graphs." They also show that every k-freezable oriented graph on n vertices has at least kn + k(k-2) arcs, with a family attaining the bound, and prove in general that every non 2-mixing oriented graph has maximum average degree at least 7/2. The gap between 7/2 and 4 is open; checked December 2026 by arXiv title and abstract queries and a web search, with no later resolution found (the follow-up papers arXiv:2301.04881v2, May 2023, and arXiv:2307.06700, May 2024, cite arXiv:2301.03417v1 and do not settle the conjecture). Relation to the site: no entry concerns dicolouring reconfiguration; CS-F-GRPH-0355 is about unavoidability in digraphs of bounded maximum average degree, a different question.

## Sources

- [Digraph redicolouring (Bousquet, Havet, Nisse, Picasarri-Arrieta, Reinald)](https://arxiv.org/abs/2301.03417)

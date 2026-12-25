# Thatte's conjecture: is every bijection of unlabelled graphs that preserves all homomorphism counts the identity?

## Question

For finite simple graphs $G,H$ let $\hom(G,H)$ be the number of graph homomorphisms from $G$ to $H$. Let $f$ be a bijection from the set of isomorphism classes of finite simple graphs (including the graph with no vertices) to itself such that $\hom(G,H)=\hom(f(G),f(H))$ for all $G$ and $H$. Must $f(G)=G$ hold for every isomorphism class $G$?

## Known

Thatte states the conjecture in the abstract and as Conjecture 6.2 of "Subgraph posets and graph reconstruction" (arXiv:math/0609574). He proves that the edge reconstruction conjecture implies it (Proposition 6.4, by induction on the number of edges) and that any such bijection preserves the numbers of vertices and edges and fixes every graph with at most three edges (Lemma 6.3). The question asks whether the matrix $(\hom(G,H))_{G,H}$ indexed by all unlabelled graphs has a non-trivial automorphism that permutes rows and columns simultaneously; Lovász's theorem that the vector $(\hom(F,G))_F$ determines $G$ up to isomorphism does not settle it, since $f$ may permute the index set. It is the homomorphism analogue of Thatte's result that Ulam's vertex reconstruction conjecture is equivalent to the induced-subgraph poset having only the trivial automorphism. Related entries: CS-F-GRPH-0070 (edge reconstruction conjecture, which implies this one) and CS-F-GRPH-0037 (vertex reconstruction conjecture). Checked in December 2026 with arXiv title, abstract and full-record searches and a web search; no resolution or claim was found, and the OpenAI and Valency claim lists do not mention it.

## Sources

- [Subgraph posets and graph reconstruction](https://arxiv.org/abs/math/0609574)

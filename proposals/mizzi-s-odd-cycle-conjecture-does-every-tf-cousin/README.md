# Mizzi's odd-cycle conjecture: does every TF-cousin pair have two disjoint $C_k$ in one graph and $C_{2k}$ in the other?

## Question

The canonical double cover $G\times K_2$ of a graph $G$ has vertex set $V(G)\times\{0,1\}$ with $(u,i)\sim(v,j)$ iff $uv\in E(G)$ and $i\ne j$. Call two non-isomorphic connected graphs $G,H$ a TF-cousin pair if $G\times K_2\cong H\times K_2$. Conjecture (Mizzi): for every TF-cousin pair $(G,H)$ there is an odd $k\ge3$ such that one of $G,H$ contains two vertex-disjoint cycles of length $k$ and the other contains a cycle of length $2k$ (as subgraphs; $k$ may depend on the pair).

## Known

Mizzi (arXiv:2603.27559, v5 November 2026, sole author) states the conjecture and reports that it was verified computationally for all connected graphs on at most 9 vertices (no TF-cousin pairs on at most 6 vertices, three on 7, with $k=3$ always working in the small cases). The seed pair $(C_k\cup C_k, C_{2k})$ for odd $k$ underlies the paper's construction of TF-cousin pairs, and the paper proves that the claw graphs $CG(n),CG'(n)$ are TF-cousins iff $n$ is odd. The paper's companion conjecture, that every unstable asymmetric graph contains both $C_k$ and $C_{2k}$ for some odd $k$, is a different statement and was refuted by Srivastava (arXiv:2608.15281, ten-vertex counterexample); the Lean statement here omits it, and the TF-cousin conjecture is retained in v5. Borderline value, a single-paper conjecture in a small niche supported only by a search up to 9 vertices. arXiv, web and site searches in December 2026 found no proof or refutation.

In the primary source ([arXiv:2603.27559](https://arxiv.org/abs/2603.27559)), the authors state verbatim: "We conjecture that in every TF-cousin pair one member contains two vertex-disjoint copies of C_k and the other contains C_2k for some odd k, and that every unstable asymmetric graph contains both C_k and C_2k for some odd k; the first is verified for all connected graphs on at most 9 vertices."

## Sources

- [Lifting and Folding, A Framework for Unstable Graphs and TF-Cousins](https://arxiv.org/abs/2603.27559)
- [A Ten-Vertex Counterexample to a Conjecture on Unstable Graphs](https://arxiv.org/abs/2608.15281)

# Induced-Subgraph Monotonicity of the Maximum Crossing Number of Simple Graphs

## Question

Because Newcombe's counterexamples $H_{k} \subset G_{k}$ share the exact same vertex set and differ only by edge additions, the **induced-subgraph monotonicity problem** remains open: does every induced subgraph $H$ of a finite simple graph $G$ satisfy $\operatorname{maxcr}(H) \le \operatorname{maxcr}(G)$ (equivalently, can deleting a vertex and all its incident edges ever strictly increase the maximum crossing number)? Determine whether $\operatorname{maxcr}$ is monotone under induced subgraphs for all finite simple graphs, or construct a counterexample $G$ with an induced subgraph $H = G[S]$ such that $\operatorname{maxcr}(H) > \operatorname{maxcr}(G)$.

## Known

A **good drawing** of a finite simple graph $G$ places vertices at distinct points in the plane (or sphere) and represents edges by simple arcs whose interiors avoid vertices, such that every two edges meet at most once (including any shared endpoint), all interior intersections are proper crossings, and no three edges cross at a common point. The **maximum crossing number** $\operatorname{maxcr}(G)$ is the largest number of crossings attained over all good drawings of $G$.

Ringeisen, Stueckle, and Piazza (1991) posed the **Subgraph Problem** asking whether $\operatorname{maxcr}(H) \le \operatorname{maxcr}(G)$ holds for every subgraph $H \subseteq G$, and Archdeacon conjectured an affirmative answer (Schaefer, *The Graph Crossing Number and Its Variants*, Dynamic Survey DS21, Version 9, 2026, p. 75). In `arXiv:2612.41548v1`, Newcombe disproves the general subgraph monotonicity conjecture (**Theorem 1**): for every sufficiently large integer $k$, there exist simple graphs $H_{k} \subset G_{k}$ on the same $7k$ vertices with $|E(G_{k}) \setminus E(H_{k})| \le 12 k^{2-1/50}$ and $\operatorname{maxcr}(H_{k}) - \operatorname{maxcr}(G_{k}) \ge k^{4}/200$, which by averaging implies that for arbitrarily large $n$ there exist an $n$-vertex simple graph $J$ and a nonedge $e$ such that $\operatorname{maxcr}(J) - \operatorname{maxcr}(J + e) = \Omega(n^{2+1/50})$. The proof constructs a 10-edge weighted graph $F$ on 7 vertices whose maximum good-drawing score satisfies $W(F, w) \ge 8160$, whereas adding the 11 zero-weight edges to form $K_{7}$ enforces rotation-system constraints reducing the score to $W(K_{7}, w) \le 8153$ (Lemma 2, Proposition 3), and then transfers this weighted gap to unweighted simple graphs via independent random edge sampling on a $k$-clone blow-up (Theorem 4, Lemmas 5-7).

Primary source open-problem quote: > "Since we add edges between existing vertices, this construction does not settle the question for induced subgraphs."

## Sources

- [The maximum crossing number can decrease under edge addition (arXiv:2612.41548)](https://arxiv.org/abs/2612.41548)

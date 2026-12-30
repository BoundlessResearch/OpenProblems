# NP-Hardness Dichotomy for k-Uniform Hypergraph F-Free Edge Deletion (k >= 3)

## Question

For fixed integers $k \ge 3$ and $m \ge 1$ and a fixed $k$-uniform hypergraph $F$ on $m$ vertices, the **$F$-free edge-deletion problem** asks, given a host $k$-uniform hypergraph $G$ and an integer $t \ge 0$, whether there exists a subset $R \subseteq E(G)$ of at most $t$ hyperedges whose deletion leaves $G - R$ free of any isomorphic copy of $F$ (equivalently, whether the maximum number $\operatorname{ex}_F(G)$ of edges in an $F$-free subhypergraph of $G$ satisfies $\operatorname{ex}_F(G) \ge |E(G)| - t$).

When $F$ is a matching (pairwise vertex-disjoint hyperedges), the problem is solvable in polynomial time. Is the $F$-free edge-deletion problem $\mathsf{NP}$-hard for every $k \ge 3$ and every $k$-uniform hypergraph $F$ that is not a matching?

## Known

Lior Gishboliner, Yevgeny Levanzov, and Asaf Shapira (*Hardness of Hypergraph Edge Modification Problems*, arXiv:2502.06045, February 2025) investigated the complexity of computing $\operatorname{ex}_F(G)$ and the $F$-free edge-deletion problem. They proved $\mathsf{NP}$-hardness whenever $k \ge 3$ and $F$ is not $k$-partite (as well as for additional classes of hypergraphs) while noting polynomial-time solvability when $F$ is a matching, and posed **Conjecture 1.3** asserting that $F$-free edge deletion is $\mathsf{NP}$-hard for every $k$-uniform hypergraph $F$ that is not a matching.

The $k = 2$ (ordinary graph) analogue—the Alon–Shapira–Sudakov / Yannakakis conjecture on $H$-free edge deletion—was recently resolved in September 2026 in *NP-Hardness of the $H$-Free Edge-Deletion Problem* (arXiv:2609.09715). Consequently, the $3 \le k$ hypergraph regime (Conjecture 1.3 of arXiv:2502.06045) is now the open part of the dichotomy conjecture.

From the abstract of arXiv:2502.06045: "Computing or estimating $ex_F(G)$ for various pairs $F,G$ is one of the central problems in extremal combinatorics. It is thus natural to ask how hard is it to compute this function."

## Lean statement

Formalized standalone in `TC1090.lean` as `DriveCurated.Batch208.TC1090.HypergraphEdgeDeletionNPHardnessConjecture` against Mathlib `v4.36.0`, with the one-tape Turing machine, `NP`, `FP`, `KarpReduces`, and `NPHard` definitions inlined from `MachineModel.lean`. Defines `k`-uniform hypergraphs `KHypergraph k n`, matchings `IsHyperMatching`, subhypergraph containment `ContainsSubhypergraph` via vertex embeddings `Fin m ↪ Fin n`, bounded edge removal `HasFRemovalLe`, polynomial-size canonical instance encoding `encodeKHyperInst` using `allIncTuples`, and four proved sanity theorems (`isHyperMatching_empty`, `isHyperMatching_singleton`, `not_isHyperMatching_card_ge_two`, `hasFRemovalLe_all_edges`).

## Sources

- [Hardness of Hypergraph Edge Modification Problems (Gishboliner, Levanzov, and Shapira, 2025)](https://arxiv.org/abs/2502.06045)
- [NP-Hardness of the H-Free Edge-Deletion Problem (2026)](https://arxiv.org/abs/2609.09715)

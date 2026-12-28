# Linear-Vertex Kernel for Packing r-Stars into Arbitrary Graphs (r >= 2)

## Question

For a fixed integer $r \ge 2$, the **$r$-star packing problem** takes an undirected simple graph $G = (V, E)$ and an integer $k \ge 1$, and asks whether $G$ contains $k$ pairwise vertex-disjoint copies of the $r$-star $K_{1, r}$ (each consisting of a center vertex and $r$ distinct neighbors of that center).

Parameterized by $k$, does $r$-star packing on arbitrary graphs admit a polynomial-time kernel with a linear number of vertices? That is, for every fixed $r \ge 2$, is there a constant $C_r \ge 1$ and a polynomial-time algorithm mapping every instance $(G, k)$ ($k \ge 1$) to an equivalent instance $(G', k')$ with $|V(G')| \le C_r k$ and $k' \le C_r k$?

## Known

Florian Barbero, Gregory Gutin, Mark Jones, Bin Sheng, and Anders Yeo (*Linear-Vertex Kernel for the Problem of Packing r-Stars into a Graph without Long Induced Paths*, arXiv:1510.03564, 2015) establish a linear-vertex kernel for $r$-star packing on graphs excluding long induced paths ($P_\ell$-free graphs), using a combination of structural crown/expansion rules.

For general (unrestricted) graphs $G$, a linear-vertex kernel of size $O(k)$ is known when $r = 2$ (via Prieto and Sloper / Wang, and subsequent improvements for $P_3$-packing). Barbero et al. explicitly conjecture that an $O(k)$-vertex kernel exists for arbitrary graphs $G$ for every fixed $r \ge 2$: *"We believe that, in fact, there is a linear-vertex kernel for every $r \ge 3$ and we prove Theorem 1 to support our conjecture."* Recent 2025–2026 work on star packing (e.g., Han–Yu–Liu, *4OR* 2026; Hu et al., *Inf. Comput.* 2026) addresses approximation algorithms and bounded-degree graphs; no linear-vertex kernel for arbitrary graphs for fixed $r \ge 3$ was found.

## Lean statement

Formalized standalone in `Statement.lean` as `DriveCurated.Batch206.TC1083.LinearVertexKernelForRStarPacking` against Mathlib `v4.36.0`, with the one-tape deterministic Turing machine and `FP` definitions inlined from `Boundless/Problems/Reserve/MachineModel.lean`. Defines decidable loopless symmetric graphs `BoolGraph n` coercing to Mathlib `SimpleGraph (Fin n)`, canonical instance encoding `encodeStarPackingInst`, `r`-star induced subgraphs `IsRStarSubgraph`, disjoint packings `HasRStarPacking`, and four proved sanity theorems (`hasRStarPacking_zero`, `hasRStarPacking_card_le`, `encodeStarPackingInst_length_nonneg`, `isRStarSubgraph_empty`).

## Sources

- [Linear-Vertex Kernel for the Problem of Packing r-Stars into a Graph without Long Induced Paths (Barbero, Gutin, Jones, Sheng, and Yeo, 2015)](https://arxiv.org/abs/1510.03564)

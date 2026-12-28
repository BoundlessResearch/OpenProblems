# Polynomial-Time Constructive Marcus-Spielman-Srivastava Spectral Graph Partitioning

## Question

Let $G = (V, E)$ be a simple undirected graph on $n = |V| \ge 2$ vertices with Laplacian quadratic form
$$L_G(x) = x^\top L_G x = \sum_{(u, v) \in E} (x_u - x_v)^2 \qquad (x \in \mathbb{R}^V)$$
and suppose every edge $e = (u, v) \in E$ has effective resistance $R_{\mathrm{eff}}(G, u, v) \le \alpha$ for a given $\alpha > 0$ (equivalently, $(x_u - x_v)^2 \le \alpha\, L_G(x)$ for all $x \in \mathbb{R}^V$).

Does there exist a universal constant $C > 0$ and a deterministic polynomial-time algorithm that, given $G$, constructs a bipartition $E = E_1 \sqcup E_2$ of the edge set of $G$ whose two edge-induced subgraphs $G_1 = (V, E_1)$ and $G_2 = (V, E_2)$ satisfy
$$\Bigl|L_{G_i}(x) - \frac{1}{2} L_G(x)\Bigr| \le C \sqrt{\alpha}\, L_G(x) \qquad \text{for all } x \in \mathbb{R}^V \text{ and } i \in \{1, 2\}?$$

## Known

By the Marcus–Spielman–Srivastava theorem (*Interlacing Families II: Mixed Characteristic Polynomials and the Kadison–Singer Problem*, *Annals of Mathematics* 2015; Srivastava 2013), every undirected graph $G = (V, E)$ with maximum edge effective resistance at most $\alpha$ admits a bipartition $E = E_1 \sqcup E_2$ satisfying $\bigl(\frac{1}{2} - 5\sqrt{\alpha}\bigr) L_G \preccurlyeq L_{G_i} \preccurlyeq \bigl(\frac{1}{2} + 5\sqrt{\alpha}\bigr) L_G$ for $i \in \{1, 2\}$. However, the interlacing-polynomials existence proof is non-constructive, and the best known general constructive algorithm due to Anari, Gharan, Saberi, and Srivastava (2018) runs in subexponential $O(2^{\sqrt[3]{n}/\alpha})$ time.

In *Efficient Algorithms for Partitioning Circulant Graphs with Optimal Spectral Approximation* (`arXiv:2509.11382v1`, September 2025), Surya Teja Gavva and Peng Zhang study constructive MSS partitioning on circulant and Cayley graphs, giving an efficient polynomial-time generator-partitioning algorithm when generators form an arithmetic progression (or product of arithmetic progressions) while proving lower bounds showing no generator partition succeeds when generators are far from an arithmetic progression. As their abstract notes: *"However, the proof of this theorem is non-constructive. It remains an open question whether such a partition can be found in polynomial time, even for special classes of graphs."* (Distinct from `CS-F-GRPH-0041` and `CS-E-STRM-0060`.)

## Lean statement

Re-formalized faithfully in [`TC1101.lean`](../../Boundless/Problems/Curated/TC1101.lean) as [`DriveCurated.Batch211.TC1101.ConstructiveMSSSpectralPartition`](../../Boundless/Problems/Curated/TC1101.lean) (replacing the batch submission's free-field `partitioner` uncoupled from `WordRAM`, which collapsed to non-constructive MSS). Binds the edge bipartition directly to the output bitstring (`IsValidEdgePartition n bits` of length `n * n`) of a polynomial-time Turing machine `FP alg` running on the canonical graph encoding `encodeGraph g`. Defines the variational real Laplacian quadratic form `laplacianQuadForm` (`> 0` on non-constant vectors across edges), exact effective-resistance bound `MaxEffectiveResistanceAtMost` (`(x u - x v)^2 ≤ α * laplacianQuadForm g x`), and the symmetric spectral half-partition condition `|L_{G_i}(x) - (1/2) L_G(x)| ≤ C * √α * L_G(x)`. Includes five proved sanity theorems (`subgraphByColor_simple`, `laplacianQuadForm_partition_add`, `k2Graph_quadForm_pos`, `k2Graph_maxEffectiveResistance`, and `k3Graph_maxEffectiveResistance` establishing $R_{\mathrm{eff}}(K_3, e) \le 2/3$).

## Sources

- [Efficient Algorithms for Partitioning Circulant Graphs with Optimal Spectral Approximation (Gavva and Zhang, 2025)](https://arxiv.org/abs/2509.11382)

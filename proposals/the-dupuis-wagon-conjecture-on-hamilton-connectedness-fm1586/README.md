# The Dupuis-Wagon Conjecture on Hamilton-Connectedness and Hamilton-Laceability of Sparse Hamiltonian Vertex-Transitive Graphs

## Question

Determine whether every Hamiltonian vertex-transitive graph $\Gamma$ other than the cycles $C_{n}$ ($n \ge 5$) and the dodecahedral graph is $H^{*}$-connected (Hamilton-laceable if bipartite, Hamilton-connected otherwise), or construct a counterexample (which by Theorem 2.1 must belong to the sparse regime $d/n \to 0$ as $n \to \infty$).

## Known

Vertex-transitive and Cayley graphs form the mathematical backbone of symmetric interconnection-network architectures (hypercubes, tori, star graphs, and Cayley routing topologies), where Hamilton-connectedness and Hamilton-laceability guarantee full-network spanning routing paths between arbitrary source-destination node pairs. Formally, a connected finite simple graph $\Gamma$ is **Hamilton-connected** if every pair of distinct vertices is joined by a Hamilton path; a connected bipartite graph with bipartition $(A, B)$ is **Hamilton-laceable** if every $x \in A$ and $y \in B$ are joined by a Hamilton path; and $\Gamma$ is **$H^{*}$-connected** if it is Hamilton-laceable when bipartite and Hamilton-connected otherwise.

Building on Lovasz's (1969) and Thomassen's (1978) conjectures on Hamiltonicity of vertex-transitive graphs, Dupuis and Wagon (2015, Questions 4.1 and 4.3) posed the endpoint-prescribed generalization (Conjecture 1.1): every Hamiltonian vertex-transitive graph is $H^{*}$-connected, with the sole exceptions of the cycles $C_{n}$ ($n \ge 5$) and the dodecahedral graph. In `arXiv:2612.40234v1`, Li and Han resolve the asymptotic and dense regimes:
- **Dense Vertex-Transitive Graphs (Theorems 2.1 and 2.2)**: For every $\alpha > 0$ and integer $p \ge 1$, every sufficiently large connected vertex-transitive graph of order $n \ge n_{0}(\alpha, p)$ and valency at least $\alpha n$ is $H^{*}$-connected (and in fact links any $k \le p$ disjoint admissible endpoint pairs by a spanning system of vertex-disjoint paths).
- **Asymptotic Enumeration (Theorems 1.2-1.5)**: Counting isomorphism classes of order $n$, almost all vertex-transitive graphs are $H^{*}$-connected and Hamilton-connected (exceptional proportion at most $2^{-n/24 + o(n)}$), and almost all bipartite vertex-transitive graphs of even order are connected Cayley graphs and Hamilton-laceable (exceptional proportion at most $2^{-n/8 + o(n)}$).

As noted in the Concluding Remarks, these bounds leave the full Dupuis-Wagon conjecture open for sparse graphs: any infinite sequence of counterexamples $\Gamma_{i}$ of order $n_{i} \to \infty$ and valency $d_{i}$ must satisfy $d_{i}/n_{i} \to 0$.

Primary source open-problem quote: > "Every Hamiltonian vertex-transitive graph is $H^{*}$-connected, with the sole exceptions of the cycles $C_{n}$ for $n \ge 5$ and the dodecahedral graph."

## Sources

- [On the Dupuis-Wagon conjecture for vertex-transitive graphs (arXiv:2612.40234)](https://arxiv.org/abs/2612.40234)

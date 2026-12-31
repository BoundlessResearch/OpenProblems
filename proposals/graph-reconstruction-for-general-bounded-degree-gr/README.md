# Graph Reconstruction for General Bounded-Degree Graphs Using O~(n) Distance Queries

## Question

Consider an unknown connected, undirected, unweighted graph $G = (V, E)$ on $|V| = n$ vertices with maximum degree at most $\Delta = O(1)$ (or bounded degree $\Delta = \mathrm{polylog}(n)$), accessible only through a shortest-path distance oracle $\delta_G(u, v)$ returning the graph distance between any pair of vertices $u, v \in V$.

Can every general connected bounded-degree graph $G$ on $n$ vertices be reconstructed using $\tilde{O}(n) = O(n\,\mathrm{polylog}(n))$ distance queries (in expectation, by a randomized algorithm, or deterministically)?

## Known

From the source abstract (arXiv:1402.4037):

> "How efficiently can we find an unknown graph using distance or shortest path queries between its vertices?"


- **General upper bounds:** Kannan, Mathieu, and Zhou (SODA 2015 / ACM TALG 2018, `arXiv:1402.4037`, Multi-Phase algorithm) gave a randomized algorithm reconstructing any bounded-degree graph using $\tilde{O}(n^{3/2})$ distance queries in expectation. Mathieu and Zhou (ESA 2021 / *Random Struct. Alg.* 2023, `arXiv:2112.04549v1`) gave the 2-round `Simple` algorithm using $\tilde{O}(n^{5/3})$ queries on general bounded-degree graphs (and noted that `Simple` requires $\Omega(n^{3/2})$ queries on complete binary trees). Most recently, Buraczewski and Gawrychowski (`arXiv:2611.12619v1`, Nov. 2026, Theorem 1.1) improved the general upper bound to a Las Vegas randomized algorithm using $n^{4/3} \cdot (\Delta \log n)^{O(\log\log n)} = n^{4/3 + o(1)}$ distance queries in expectation.
- **Lower bounds:** Reyzin and Srivastava (ALT 2007) proved an $\Omega(n^2)$ lower bound when the degree is unbounded (already on constant-depth trees). For bounded maximum degree $\Delta$, Kannan, Mathieu, and Zhou (2018) proved an $\Omega(\Delta n \log n / \log\log n)$ lower bound, and Bastide and Groenland (2025) improved the lower bound for randomized algorithms on bounded-degree trees to $\Omega(n \log n)$ (more precisely $\Omega(\Delta n \log_\Delta n)$).
- **Near-linear special classes:** $\tilde{O}(n)$ distance queries suffice for uniformly random $\Delta$-regular graphs (Mathieu and Zhou, ESA 2021, Theorem 1), bounded-degree chordal graphs (Kannan, Mathieu, and Zhou 2018; Rong et al. 2021) and outerplanar graphs (Kannan, Mathieu, and Zhou 2018), deterministic $k$-chordal graphs (Bastide and Groenland 2024--2025), graphs of bounded treelength (deterministic $O_{\Delta,\mathrm{tl}}(n\log n)$ by Kaudan and Nayyeri, `arXiv:2603.10432v1`, Mar. 2026), and graphs of bounded bandwidth (deterministic $\tilde{O}(n)$ by Eppstein, Goodrich, and Liu, ESA 2025, `arXiv:2505.10789v4`; see also bounded cutwidth in SWAT 2026). Both graph verification and shortest-path-witness reconstruction admit $n^{1+o(1)}$ queries (KMZ 2018).
- **Lean 4 formalization note:** Staged prose-only; the main upper bounds in Kannan--Mathieu--Zhou, Mathieu--Zhou, and Buraczewski--Gawrychowski (`arXiv:2611.12619v1`) are Las Vegas randomized algorithms with *expected* query complexity, whereas the supplied `Domain6_TheoryCS.lean` (`DistQueryTree`, `tc1356_open_problem`) restricts reconstruction to deterministic adaptive query trees.

## Sources

- Claire Mathieu and Hang Zhou, *A Simple Algorithm for Graph Reconstruction*, 29th Annual European Symposium on Algorithms (ESA 2021), LIPIcs Vol. 204, Article 68, pp. 68:1--68:18, DOI [`10.4230/LIPIcs.ESA.2021.68`](https://doi.org/10.4230/LIPIcs.ESA.2021.68), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol204-esa2021/LIPIcs.ESA.2021.68/LIPIcs.ESA.2021.68.pdf), [`arXiv:2112.04549`](https://arxiv.org/abs/2112.04549).
- Sampath Kannan, Claire Mathieu, and Hang Zhou, *Graph Reconstruction and Verification*, *ACM Transactions on Algorithms* 14(4) (2018), Article 40, [`arXiv:1402.4037`](https://arxiv.org/abs/1402.4037) (originally `arXiv:1304.6588`).
- Antoni Buraczewski and Paweł Gawrychowski, *Better Bounds For Graph Reconstruction*, [`arXiv:2611.12619v1`](https://arxiv.org/abs/2611.12619) (Nov. 2026).
- Chirag Kaudan and Amir Nayyeri, *Reconstructing Bounded Treelength Graphs with Linearithmic Shortest Path Distance Queries*, [`arXiv:2603.10432v1`](https://arxiv.org/abs/2603.10432) (Mar. 2026).
- David Eppstein, Michael T. Goodrich, and Songyu Liu, *Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing*, ESA 2025, [`arXiv:2505.10789v4`](https://arxiv.org/abs/2505.10789).

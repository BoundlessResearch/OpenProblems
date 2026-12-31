# Sublinear Approximation for Minimum Dilation Spanning Trees in General Finite Metric Spaces

## Question

Let $M = (S, d_M)$ be a finite metric space on $n \ge 2$ points. For any spanning tree $T$ on vertex set $S$ (whose edges $(u, v) \in E(T)$ have weight $d_M(u, v)$), let $d_T(u, v)$ denote the shortest-path distance between $u$ and $v$ in $T$. The **dilation** of $T$ is
$$\mathrm{dil}_M(T) := \max_{u \neq v \in S} \frac{d_T(u, v)}{d_M(u, v)},$$
and Problem 1 (`LIPIcs.ESA.2024.36`) seeks a spanning tree $T$ on $S$ minimizing $\mathrm{dil}_M(T)$.

**Open Problem (`LIPIcs.ESA.2024.36` / `arXiv:2407.04614`, Section 1 Obstacle 2 & Section 6):** *"In particular, Obstacle 2 asks: is there an $\varepsilon > 0$ for which there is an $O(n^{1-\varepsilon})$-approximation algorithm for the minimum dilation spanning tree problem?"*

## Known

From the source abstract (arXiv:2407.04614):

> "Spanner constructions focus on the initial design of the network."


- In arbitrary finite metric spaces $M$, the minimum spanning tree achieves an $(n - 1)$-approximation ($O(n)$), which is tight up to constant factors in the worst case even for points in the Euclidean plane $\mathbb{R}^2$ (Cheong, Haverkort, and Lee, 2008).
- For unweighted graph metrics, an $O(\log n)$-approximation exists (Emek and Peleg, 2008) alongside a $(2 - \varepsilon)$-approximation hardness lower bound; for general finite metrics of bounded spread $\Delta$, improved spread-dependent approximations were obtained by Bădoiu, Indyk, and Sidiropoulos.
- In November 2026, de Berg, Conradi, Kramer, Nusser, and Wong (`arXiv:2609.08990v2`) resolved the special case of the **Euclidean plane $\mathbb{R}^2$** via a polynomial-time $\tilde{O}(n^{14/15})$-approximation algorithm, explicitly leaving higher-dimensional Euclidean spaces (e.g. $\mathbb{R}^3$) and general finite metric spaces $M$ open.

## Sources

- Kevin Buchin, Maike Buchin, Joachim Gudmundsson, and Sampson Wong, "Bicriteria Approximation for Minimum Dilation Graph Augmentation", *32nd Annual European Symposium on Algorithms (ESA 2024)*, LIPIcs Vol. 308, pp. 36:1–36:16, [doi:10.4230/LIPIcs.ESA.2024.36](https://doi.org/10.4230/LIPIcs.ESA.2024.36); full version [arXiv:2407.04614](https://arxiv.org/abs/2407.04614), Section 1 (Problem 1, Obstacle 2) and Section 6.
- Mark de Berg, Janek Conradi, Philipp Kramer, André Nusser, and Sampson Wong, "A Sublinear Approximation Algorithm for Minimum Dilation Trees in the Plane", [arXiv:2609.08990v2](https://arxiv.org/abs/2609.08990), Nov 4, 2026, Section 7.

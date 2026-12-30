# Linear Kernelization for Upper Edge Dominating Set on General Graphs

## Question

Let $G = (V, E)$ be a simple undirected graph. An edge $e = \{u, v\} \in E$ dominates itself and every edge adjacent to it (sharing an endpoint $u$ or $v$). A subset $M \subseteq E$ is an *edge dominating set* (EDS) if every edge $e \in E$ shares an endpoint with at least one edge in $M$, and $M$ is a *minimal edge dominating set* if no proper subset $M' \subsetneq M$ is an edge dominating set of $G$. Given an undirected graph $G$ and an integer $k \ge 1$, the `Upper Edge Dominating Set` (`upper EDS`) problem asks whether $G$ admits a minimal edge dominating set of size at least $k$.

**Open Problem (`arXiv:2208.02522v1`, Section 5, Conclusion (1)):** Does `upper EDS` on general graphs admit a linear kernel (a kernel with $O(k)$ vertices), or can a matching lower bound be proved?

## Known

- Gaikwad and Maity (`arXiv:2208.02522v1`, Theorem 1) proved that `upper EDS` parameterized by solution size $k$ admits a polynomial kernel on general graphs with at most $4k^2 - 2$ vertices.
- While the minimization counterpart (`Edge Dominating Set`) admits a linear vertex kernel, closing the gap between the $4k^2 - 2$ quadratic vertex kernel and a linear $O(k)$ kernel (or an $\Omega(k^2)$ kernel lower bound) for `upper EDS` on general graphs remains open.
- Subsequent 2023–2026 papers on edge domination variants focus on minimum edge dominating set generalizations and chordal-graph hardness rather than resolving the general-graph linear kernel question for `upper EDS`.

In the primary source ([arXiv:2208.02522](https://arxiv.org/abs/2208.02522)), the authors state verbatim: "In this problem, given an undirected graph $G$, a positive integer $k$, the question is to check whether $G$ has a minimal edge dominating set of size at least $k$."

## Sources

- Ajinkya Gaikwad and Soumen Maity, "Parameterized Complexity of Upper Edge Domination", [arXiv:2208.02522v1](https://arxiv.org/abs/2208.02522), Aug 2022.

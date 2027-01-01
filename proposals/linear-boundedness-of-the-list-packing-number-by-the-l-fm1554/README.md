# Linear Boundedness of the List Packing Number by the List Chromatic Number

## Question

Determine whether there exists an absolute constant $C > 0$ such that for every finite simple graph $G$,
$$\chi_{\ell}^{\star}(G) \le C \cdot \chi_{\ell}(G),$$
or construct an infinite family of finite simple graphs $\{G_{n}\}_{n \ge 1}$ for which the ratio $\chi_{\ell}^{\star}(G_{n}) / \chi_{\ell}(G_{n}) \to \infty$ as $n \to \infty$.

## Known

Let $G = (V, E)$ be a finite simple graph. For a list assignment $L : V(G) \to \mathcal{P}(\mathbb{N})$ with $|L(v)| = k$ for every $v \in V(G)$, a **proper $L$-coloring** of $G$ is a function $c : V(G) \to \mathbb{N}$ such that $c(v) \in L(v)$ for all $v \in V(G)$ and $c(u) \neq c(v)$ for all $uv \in E(G)$. A **$k$-list-assignment $L$ has a list packing** if there exist $k$ proper $L$-colorings $c_{1}, \dots, c_{k}$ of $G$ that are pairwise disjoint on every vertex, i.e., $c_{i}(v) \neq c_{j}(v)$ for all $v \in V(G)$ and all $1 \le i < j \le k$. The **list chromatic number** (choosability) $\chi_{\ell}(G)$ is the minimum integer $k \ge 1$ such that every $k$-list-assignment of $G$ has at least one proper $L$-coloring, while the **list packing number** $\chi_{\ell}^{\star}(G)$ is the minimum integer $k \ge 1$ such that every $k$-list-assignment of $G$ has a list packing of $k$ pairwise disjoint proper $L$-colorings. Similarly, the **correspondence packing number** $\chi_{c}^{\star}(G)$ is the analogous parameter for correspondence (DP) covers, satisfying $\chi_{\ell}(G) \le \chi_{\ell}^{\star}(G) \le \chi_{c}^{\star}(G)$.

In `arXiv:2611.24832v2`, Cambie, Cames van Batenburg, and Zhu prove (Theorem 1.1) that $\chi_{c}^{\star}(G) \le 2\,\mathrm{arb}(G)$ for every finite simple graph $G$, where $\mathrm{arb}(G)$ is the arboricity of $G$. This bound is sharp for $\mathrm{arb}(G) \in \{1, 2\}$ and implies $\chi_{c}^{\star}(G) \le 4$ for triangle-free planar graphs (giving optimal weighted $1/4$-flexibility) and $\chi_{c}^{\star}(G) \le 8$ for $K_{5}$-minor-free and planar graphs. Despite these sharp arboricity-based bounds and earlier logarithmic bounds relating $\chi_{\ell}^{\star}(G)$ to degeneracy and $\Delta(G)$, the fundamental linear comparison between list packing and list coloring across all finite graphs remains wide open.

Primary source open-problem quote: > "The most basic but still completely open problem in this area is whether $\chi_{\ell}^{\star}(G) \le C \cdot \chi_{\ell}(G)$ for some absolute constant $C > 0$."

## Sources

- [List packing for graphs with small arboricity (arXiv:2611.24832)](https://arxiv.org/abs/2611.24832)

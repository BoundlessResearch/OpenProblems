# Is the density of visible lattice points in the twisted Pólya walk almost surely $1/\zeta(k)$?

## Question

Fix an integer $k\ge2$. The twisted Pólya walk on $\mathbb{Z}^k$ is determined by vectors $\gamma_1,\dots,\gamma_k\in[0,1]^k$, each $\gamma_r\ne0$, with $\sum_r\gamma_r=(1,\dots,1)$; started at $q_0\in\mathbb{Z}^k_{>0}$ it moves from the current point $q$ (with positive coordinates) to $q+e_r$ with probability $(\gamma_r\cdot q)/s(q)$, where $s(q)=\sum_j q_j$ and $\gamma_r\cdot q=\sum_j\gamma_{r,j}q_j$ (with $\gamma_r=e_r$ this is the standard Pólya walk). A lattice point $n=(n_1,\dots,n_k)$ is visible (from the origin) iff $\gcd(n_1,\dots,n_k)=1$. Writing $V_n=1$ if the $n$-th visited point is visible and $0$ otherwise, is it true that for every such twisted walk $$\lim_{N\to\infty}\frac1N\sum_{n<N}V_n=\frac1{\zeta(k)}\qquad\text{almost surely?}$$

## Known

Lu and Meng (arXiv:2307.16583, July 2023) prove this density is almost surely $1/\zeta(k)$ for the perturbed Pólya walk (Theorem 1.2), of which the standard Pólya walk is a special case. For the twisted walk (Definition 1.4) they only give numerical experiments and state the equality as a conjecture (Conjecture 1.5), noting that they are "not equipped with tools" to derive the density beyond the special case $\gamma_r=e_r$. The heuristic is a change of coordinates $y_j=\gamma_j\cdot(x_1,\dots,x_k)$ turning the walk region into a sector, where the density of visible points should match the full-space value. The full-space density $1/\zeta(k)$ (points of $\mathbb{N}^k$ visible from the origin) is classical, going back to Dirichlet and Lehmer. Related: visible lattice points in higher-dimensional random walks and their biases (arXiv:2210.07464). The nearest site entry, unitary perfect numbers (MATH-NT-NUM-0028), is unrelated. Web and arXiv (title) searches in December 2026 found no proof of the twisted case.

## Sources

- [Visible lattice points in Pólya's walk](https://arxiv.org/abs/2307.16583)
- [Visible lattice points in higher dimensional random walks and biases among them](https://arxiv.org/abs/2210.07464)

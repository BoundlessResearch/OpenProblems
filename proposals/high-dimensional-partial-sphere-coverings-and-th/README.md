# High-Dimensional Partial Sphere Coverings and the Geometric Balls-and-Bins Problem

## Question

For each dimension $n \ge 2$ and $\alpha \in (0,\infty)$, let $\sigma_n$ be the normalized $(n-1)$-dimensional surface probability measure on the unit Euclidean sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$, and for $N \ge 1$ let $B_G(x, N^{-1}) \subset \mathbb{S}^{n-1}$ denote the geodesic spherical cap centered at $x$ with $\sigma_n(B_G(x, N^{-1})) = N^{-1}$. Define
$$C_{n,\alpha} := \lim_{N \to \infty} \max_{x_1, \ldots, x_{\lceil \alpha N \rceil} \in \mathbb{S}^{n-1}} \sigma_n\!\left(\bigcup_{i=1}^{\lceil \alpha N \rceil} B_G(x_i, N^{-1})\right).$$
Does $\{C_{n,\alpha}\}_{n \ge 2}$ decrease monotonically in the dimension $n$ for every fixed $\alpha \in (0,\infty)$, and does
$$\lim_{n \to \infty} C_{n,\alpha} = 1 - e^{-\alpha}$$
hold (matching the expected coverage of independent uniformly random cap centers, and giving $1 - e^{-1}$ at $\alpha = 1$)?

## Known

- Hoehner and Kur (`arXiv:1801.00167v7`, Section 4, Conjecture 4.2) prove that the expected normalized surface measure covered by $\lceil \alpha N \rceil$ independent uniformly random caps of measure $N^{-1}$ on $\mathbb{S}^{n-1}$ is dimension-free and equals $1 - e^{-\alpha} + 0.5\alpha e^{-\alpha} N^{-1} + O(c(\alpha) N^{-2})$, motivating the question of whether random partial sphere coverings are asymptotically optimal in high dimensions and implying optimal asymptotic circumscribed random polytope approximation under concentration.
- By Erdős, Few, and Rogers (1964), for sufficiently large $n$ and $N$ with $\alpha = 1$, no configuration of $N$ equal caps covers more than roughly $0.92334$ of $\mathbb{S}^{n-1}$, bounding $C_{n,1}$ away from $1$.
- Hoehner and Kur (`arXiv:2501.10607v4`, August 2026) resolve the $\alpha = 1$ limit under an **antipodal symmetry restriction** ($\pm x_1, \ldots, \pm x_{N/2} \in \mathbb{S}^{d-1}$) in the regime $N(d) \to \infty$ with $\ln N(d) = o(\sqrt{d})$, proving $\lim_{d \to \infty} V_N(d) = 1 - e^{-1}$ via Šidák's Gaussian correlation inequality for symmetric slabs. They explicitly state (`arXiv:2501.10607v4`, Section 1) that removing the antipodality assumption, extending to $N = e^{\Omega(\sqrt{d})}$, and establishing whether the optimal covering fraction decreases monotonically with dimension remain open.
- Hoehner and Thäle (`arXiv:2604.07711`, April 2026) prove a quantitative central limit theorem for *random* partial sphere coverings, and Gorodzha, Hoehner, and Kur (`arXiv:2610.34651`, October 2026, Section 8, Open Problem 2) reiterate that the asymptotic optimality of random facet-constrained polytopes and general partial sphere coverings remains open.

In the primary source ([arXiv:1801.00167](https://arxiv.org/abs/1801.00167)), the authors state verbatim: "This problem is tightly connected to the optimality of random polytopes in high dimensions."

## Sources

- Steven Hoehner and Gil Kur (2018 / 2021), *A Concentration Inequality for Random Polytopes, Dirichlet–Voronoi Tiling Numbers and the Geometric Balls and Bins Problem* ([arXiv:1801.00167](https://arxiv.org/abs/1801.00167)), Section 4, Conjecture 4.2.
- Steven Hoehner and Gil Kur (2026), *On the Optimality of Random Partial Sphere Coverings in High Dimensions* ([arXiv:2501.10607](https://arxiv.org/abs/2501.10607)), Theorem 1 and Section 1.
- Yegor Gorodzha, Steven Hoehner, and Gil Kur (2026), *Approximating the Euclidean Ball by Polytopes: Surprising Rates in High Dimensions* ([arXiv:2610.34651](https://arxiv.org/abs/2610.34651)), Open Problem 2.
- Paul Erdős, L. Few, and C. A. Rogers (1964), *On the Amount of the Sphere Covered by Congruent Caps*, Mathematika 11, 171–184 ([DOI](https://doi.org/10.1112/S0025579300004393)).

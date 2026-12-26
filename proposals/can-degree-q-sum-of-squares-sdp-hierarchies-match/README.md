# Can degree-$q$ Sum-of-Squares (SDP) hierarchies match the $(n/q)^{(d-1)/2}$ spherical integrality gap proved for LP hierarchies?

## Question

Fix an even integer $d\ge 2$ and consider maximizing a degree-$d$ homogeneous polynomial $P$ over the unit sphere $S^{n-1}=\{x\in\mathbb{R}^n:\sum_i x_i^2=1\}$. The degree-$q$ Sum-of-Squares (SoS/SDP) relaxation is a pseudo-expectation $\tilde{E}$ on polynomials of degree $\le q$ that is normalized ($\tilde{E}[1]=1$), respects the sphere ideal ($\tilde{E}[(\sum_i x_i^2-1)\cdot r]=0$ for $\deg r\le q-2$) and positive semidefinite ($\tilde{E}[h^2]\ge 0$ for $\deg h\le q/2$). Can the integrality gap $\tilde{E}[P]/\max_{x\in S^{n-1}}|P(x)|$ be of order $(n/q)^{(d-1)/2}/\sqrt{q\log n}$ for all $n,q$ with $2d\mid q$ and $2d\le q\le n$; equivalently, does the SDP hierarchy admit the degree-dependent integrality-gap lower bound that Ghosh proves for LP hierarchies?

## Known

Ghosh (arXiv:2611.08836, November 2026) proves that LP relaxation hierarchies using degree-$q$ moment constraints together with any fixed family of valid polynomial inequalities (including Sherali-Adams-type product hierarchies) have, for even $d$ with $2d\mid q$ and $2d\le q\le n$, instances with relaxation-to-maximum ratio of order $(n/q)^{(d-1)/2}/\sqrt{q\log n}$, improving on the $d/4$-type exponents of earlier random-tensor SoS bounds. The paper states in its abstract: "It leaves open whether analogous degree dependence can be achieved in lower bounds for SDP hierarchies." No such SoS/SDP lower bound is known; a point-mass pseudo-expectation (which is positive semidefinite and sphere-valid) gives ratio at most $1$, so the gap is nontrivial already at $q=2d$. The nearest site entry, CS-F-OPT-0036 (polynomial-size linear extended formulations for stable-set polytopes), concerns extended-formulation size rather than sphere SoS gaps. Searches of arXiv and the web in December 2026 found no resolution.

## Sources

- [Hardness of Approximation for Polynomial Optimization over Sphere for Linear Programming Relaxation Hierarchy](https://arxiv.org/abs/2611.08836)

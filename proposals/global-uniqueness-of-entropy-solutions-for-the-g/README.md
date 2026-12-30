# Global Uniqueness of Entropy Solutions for the General One-Dimensional Hughes PDE

## Question

Consider the one-dimensional Hughes model for pedestrian flow on a bounded corridor $(-1, 1)$ with exits at $x = \pm 1$:
$$\partial_t \rho - \partial_x\!\left(f(\rho)\,\frac{\partial_x \phi}{|\partial_x \phi|}\right) = 0, \qquad |\partial_x \phi| = c(\rho), \quad \phi(t, \pm 1) = 0,$$
with standard concave density-flux $f(\rho) = \rho v(\rho)$ on $[0, \rho_{\max}]$ and positive running cost $c(\rho) \ge c_0 > 0$. For general initial data $\rho_0 \in L^\infty((-1,1); [0, \rho_{\max}])$ (or general $BV$ initial data without symmetry or well-separatedness restrictions), is the global-in-time Kružkov entropy weak solution $(\rho, \xi)$ unique?

## Known

- The one-dimensional Hughes model couples a scalar conservation law with a discontinuous, non-local sign change across the turning curve $\xi(t) \in [-1, 1]$ defined implicitly by the eikonal equal-travel-cost balance $\int_{-1}^{\xi(t)} c(\rho(t,y))\,dy = \int_{\xi(t)}^1 c(\rho(t,y))\,dy$.
- Global existence of entropy weak solutions for general $BV$/$L^\infty$ initial data has been established under standard assumptions (e.g., Amadori, Goatin, and Rosini 2014), whereas general uniqueness remains open due to non-monotonicity and potential jumps/oscillations of the turning curve $\xi(t)$.
- Uniqueness and $L^1$-stability are currently known only under restrictive structural hypotheses: for solutions with symmetric initial data (Amadori, Goatin, and Rosini, 2014) and for the well-separated solution class with affine running costs $c(\rho) = 1 + \alpha \rho$ and $BV$ initial data (Andreianov et al., `arXiv:2503.11200v1`, March 2025, cited in `arXiv:2612.03387v1`, Section 2.3).

In the primary source ([arXiv:2612.03387](https://arxiv.org/abs/2612.03387)), the authors state verbatim: "We first review the state of the art on existence and uniqueness for the one-dimensional Hughes model and observe that uniqueness for the general initial value problem remains open."

## Sources

- Hono Shimizu and Yuya Dan (2026), *Mathematical Analysis of Tourist Circulation and Souvenir Purchasing: A Network Formulation of the Hughes Model Applied to Central Matsuyama* ([arXiv:2612.03387](https://arxiv.org/abs/2612.03387)), Abstract and Section 2.3.
- Boris Andreianov, Marco D. Rosini, et al. (2025), *On stability of one-dimensional Hughes' dynamics with affine costs* ([arXiv:2503.11200](https://arxiv.org/abs/2503.11200)).
- Debora Amadori, Paola Goatin, and Marco D. Rosini (2014), *On the Hughes' model for pedestrian flow: the one-dimensional case*, J. Math. Anal. Appl. 418, 1–18 ([DOI](https://doi.org/10.1016/j.jmaa.2014.03.058)).

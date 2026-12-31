# Existence of Optimal Smooth Bounded Domains for Biot-Savart Helicity Maximization

## Question

Let $\operatorname{Sub}_c(\mathbb{R}^3)$ denote the collection of bounded smooth ($C^\infty$-boundary) domains $\Omega \subset \mathbb{R}^3$. On $\Omega$, let $L^2\mathcal{V}_0(\Omega) := \{B \in L^2(\Omega, \mathbb{R}^3) \mid \int_\Omega B \cdot \nabla f\,d^3x = 0 \text{ for all } f \in H^1(\Omega)\}$ be the Hilbert space of weakly divergence-free fields tangent to $\partial\Omega$, and let $\pi : L^2(\Omega, \mathbb{R}^3) \to L^2\mathcal{V}_0(\Omega)$ be the $L^2$-orthogonal projection. For the Biot–Savart operator
$$
\operatorname{BS}(B)(x) := \frac{1}{4\pi} \int_\Omega B(y) \times \frac{x - y}{|x - y|^3}\,d^3y
$$
and the self-adjoint compact modified Biot–Savart operator $\operatorname{BS}' := \pi \circ \operatorname{BS} : L^2\mathcal{V}_0(\Omega) \to L^2\mathcal{V}_0(\Omega)$, let $\lambda_+(\Omega) > 0$ denote its largest positive eigenvalue, equivalently characterized via helicity $\mathcal{H}(B) = \langle B, \operatorname{BS}(B)\rangle_{L^2(\Omega)}$ by
$$
\lambda_+(\Omega) = \sup_{B \in L^2\mathcal{V}_0(\Omega) \setminus \{0\}} \frac{\mathcal{H}(B)}{\|B\|_{L^2(\Omega)}^2}.
$$
Fix any volume $V > 0$, and define $\Lambda(V) := \sup\{\lambda_+(\Omega) \mid \Omega \in \operatorname{Sub}_c(\mathbb{R}^3), \operatorname{vol}(\Omega) = V\} < \infty$. Does there exist a bounded smooth domain $\Omega \in \operatorname{Sub}_c(\mathbb{R}^3)$ of volume $V$ that attains the supremum $\lambda_+(\Omega) = \Lambda(V)$?

## Known

From the source abstract (arXiv:2510.20533):

> "41:5615 (2000)] the helicity isoperimetric problem which asks to find a smooth domain of fixed volume which maximises Biot-Savart helicity among all other smooth domains of fixed volume was initiated."


- **Topological obstruction to simply connected domains**: Cantarella, DeTurck, Gluck, and Teytel (*J. Math. Phys.* 41:5615, 2000) initiated this isoperimetric problem, showed $\lambda_+(\Omega) \le (3/(4\pi))^{1/3} V^{1/3}$ (sharpened by Freedman–He to $(\pi/16)^{1/3} V^{1/3}$), and proved that if an optimal smooth domain $\Omega$ exists, every helicity-maximizing eigenfield $B$ has constant non-zero speed $|B|_{\partial\Omega} = \text{const} > 0$, every boundary field line is a geodesic on $\partial\Omega$, and every connected component of $\partial\Omega$ must be a torus.
- **Partial existence under geometric constraints**: Enciso, Gerner, and Peralta-Salas (*Trans. Amer. Math. Soc.* 377:4519, 2024) proved existence of an optimal domain among bounded convex domains of fixed volume (note convex domains cannot maximize $\lambda_+$ globally over $\operatorname{Sub}_c(\mathbb{R}^3)$ since their boundaries are spheres, not tori). Gerner (`arXiv:2305.13642v2`, *J. Math. Phys.* 65:083506, 2024) proved existence within the class of $C^{1,1}$ domains satisfying a uniform ball condition and a volume constraint.
- **Geometric non-optimality obstructions**: Gerner (`arXiv:2510.20533v1`, October 2025) rules out optimality of large classes of solid tori—including standard rotationally symmetric solid tori of aspect ratio $a = R/r \ge 6$, axisymmetric tori with $|\Omega|/d_-^3 \le 1$, and thin regular solid tori / tubular neighbourhoods around knots whose aspect ratio exceeds explicit curvature/torsion thresholds—and connects the related question $\Lambda(V) > \mathcal{M}^{-1}(V)$ (versus the curl spectral infimum $\mathcal{M}(V)$) to non-existence of smooth curl minimizers.
- **Status through December 2026**: Unconditional existence (or non-existence) of an optimal domain in $\operatorname{Sub}_c(\mathbb{R}^3)$ without uniform curvature/ball restrictions remains open.

## Sources

- Wadim Gerner, *Non-optimal domains for the helicity maximisation problem*, [`arXiv:2510.20533v1`](https://arxiv.org/abs/2510.20533) (October 2025; Abstract and Section 1).
- Wadim Gerner, *Existence of optimal domains for the helicity maximisation problem among domains satisfying a uniform ball condition*, [`arXiv:2305.13642v2`](https://arxiv.org/abs/2305.13642) (May 2023; *Journal of Mathematical Physics* 65:083506, 2024).
- Jason Cantarella, Dennis DeTurck, Herman Gluck, and Mikhail Teytel, *Isoperimetric problems for the helicity of vector fields and the Biot-Savart and curl operators*, *Journal of Mathematical Physics* 41 (2000), 5615–5641, [doi:10.1063/1.1286879](https://doi.org/10.1063/1.1286879).
- Alberto Enciso, Wadim Gerner, and Daniel Peralta-Salas, *Optimal convex domains for the first curl eigenvalue in dimension three*, *Transactions of the American Mathematical Society* 377 (2024), 4519–4540.

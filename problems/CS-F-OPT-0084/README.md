# Optimal First-Order Iteration Complexity for Strongly Convex-Strongly Concave Saddle-Point Problems under Decoupled Smoothness

## Question

Consider unconstrained minimax saddle-point problems $\min_x \max_y F(x, y)$ in the class $\mathcal{F}(L_x, L_y, L_{xy}, \mu_x, \mu_y)$, where $F(\cdot, y)$ is $\mu_x$-strongly convex, $F(x, \cdot)$ is $\mu_y$-strongly concave, $\nabla_x F$ is $L_x$-Lipschitz in $x$ and $L_{xy}$-Lipschitz in $y$, and $\nabla_y F$ is $L_y$-Lipschitz in $y$ and $L_{xy}$-Lipschitz in $x$. Zhang, Hong, and Zhang (2021/2022) proved that any deterministic pure first-order algorithm requires at least
$$\Omega\!\left(\sqrt{\frac{L_x}{\mu_x} + \frac{L_{xy}^2}{\mu_x \mu_y} + \frac{L_y}{\mu_y}} \cdot \ln\left(\frac{1}{\epsilon}\right)\right)$$
iterations (gradient evaluations) in the worst case to reach an $\epsilon$-saddle point.

Under the general five-parameter regime $(L_x, L_y, L_{xy}, \mu_x, \mu_y)$ without assuming bilinear or separable structure, is this lower complexity bound tight—that is, does there exist a pure first-order algorithm matching it—or can the lower bound itself be strictly improved?

## Known

- Zhang, Hong, and Zhang (2021/2022) proved tightness of this bound in several special parameter regimes (such as bilinearly coupled or balanced/dominant-block cases, including the homogeneous smoothness regime $L_x = L_y = L_{xy} = L$), while leaving the general decoupled regime open in Section 4.3 (`Tightness of the bound`).
- For general non-separable smooth objectives under a single joint gradient Lipschitz constant $L \ge \max\{L_x, L_y, L_{xy}\}$, Kovalev and Gasnikov (NeurIPS 2022, `arXiv:2205.05653v1`) achieved the optimal $\mathcal{O}\big(\sqrt{\kappa_x \kappa_y}\log(1/\epsilon)\big)$ complexity ($\kappa_x = L/\mu_x, \kappa_y = L/\mu_y$), and Zhang and Xu (`arXiv:2609.20327v2`, September 2026) attained $\widetilde{\mathcal{O}}(\sqrt{\kappa_x\kappa_y}\log(1/\epsilon))$ via a pure single-loop predictor–corrector method; however, both rely on the single parameter $L$ rather than decoupled $(L_x, L_y, L_{xy})$.
- Complexity-separated upper bounds matching $\sqrt{L_x/\mu_x} + \sqrt{L_y/\mu_y} + L_{xy}/\sqrt{\mu_x\mu_y}$ have been achieved only under composite/separable structures $p(x) + R(x,y) - q(y)$ (e.g., Borodich et al., 2023, `arXiv:2307.12946v1`; Borodich–Gasnikov–Kovalev, ICML 2025) or asymmetric low-dimensional blocks (`arXiv:2609.32441v1`, 2026), leaving general non-separable $\mathcal{F}(L_x, L_y, L_{xy}, \mu_x, \mu_y)$ open.

In the primary source ([arXiv:1912.07481](https://arxiv.org/abs/1912.07481)), the authors state verbatim: "However, whether or not the bound under the general parameter regime is optimal remains open."

## Sources

- Junyu Zhang, Mingyi Hong, and Shuzhong Zhang (2022), *On Lower Iteration Complexity Bounds for the Saddle Point Problems*, Mathematical Programming 194, 901–935 ([arXiv:1912.07481v4](https://arxiv.org/abs/1912.07481)), Abstract and Section 4.3.
- Dmitry Kovalev and Alexander Gasnikov (2022), *The First Optimal Algorithm for Smooth and Strongly-Convex-Strongly-Concave Minimax Optimization*, NeurIPS 2022 ([arXiv:2205.05653v1](https://arxiv.org/abs/2205.05653)).
- Minhao Zhang and Zi Xu (2026), *Near-Optimal Pure Single-Loop Extragradient Method for Strongly Convex--Strongly Concave Minimax Optimization* ([arXiv:2609.20327v2](https://arxiv.org/abs/2609.20327)).

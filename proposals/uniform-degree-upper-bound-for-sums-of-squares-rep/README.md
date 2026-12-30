# Uniform Degree Upper Bound for Sums-of-Squares Representations under Boundary Hessian Conditions

## Question

Let $\mathbf{g} = (g_1, \dots, g_m) \subset \mathbb{R}[x_1, \dots, x_n]$ generate an Archimedean quadratic module $\mathcal{Q}(\mathbf{g}) = \Sigma^2 + \sum_{i=1}^m \Sigma^2 g_i$ defining a nonempty basic closed semialgebraic set $\mathcal{S}(\mathbf{g}) = \{\xi \in \mathbb{R}^n \mid g_i(\xi) \ge 0\ \forall i\}$. Let $\operatorname{sosdeg}_{\mathbf{g}}(f)$ denote the minimum degree $d$ such that $f \in \mathcal{Q}_d(\mathbf{g})$, i.e., $f = \sigma_0 + \sum_{i=1}^m \sigma_i g_i$ with $\sigma_i \in \Sigma^2$, $\deg(\sigma_0) \le d$, and $\deg(\sigma_i g_i) \le d$.

When $f \ge 0$ on $\mathcal{S}(\mathbf{g})$ with zero set $Z = \mathcal{S}(\mathbf{g}) \cap \{f = 0\}$, $f$ satisfies Marshall's **boundary Hessian conditions (BHC)** with conditioning $\kappa_{\mathrm{BHC}}(f; \mathbf{g}) = 1 / \beta_{\mathrm{BHC}}(f; \mathbf{g}) \le \kappa$ if at each $z \in Z$ there is an active subset $J \subseteq I_z = \{i \mid g_i(z) = 0\}$ satisfying quantitative LICQ ($\sigma_{\min}(A_J) \ge 1/\kappa$), strict complementarity ($\lambda_j / \|f\|_1 \ge 1/\kappa$), second-order sufficiency on $\ker A_J^\top$ ($\lambda_{\min}(H_J) / \|f\|_1 \ge 1/\kappa$), and inactive slack ($\min_{i \notin I_z} g_i(z) \ge 1/\kappa$), together with separation $\min_{z_i \ne z_j \in Z} \|z_i - z_j\|_2 \ge \rho$ and global bound $f(\xi) \ge \gamma u_Z(\xi)$ on $\mathcal{S}(\mathbf{g})$ for $u_Z(x) = \prod_{z \in Z} \|x - z\|_2^2$.

Conjecture 1 of Baldi and Kočvara (`arXiv:2612.07255v1`, Section 2.1): Fixing $\mathbf{g}$ such that $\mathcal{Q}(\mathbf{g})$ is Archimedean and $\mathcal{S}(\mathbf{g}) \ne \varnothing$, does there exist a function $\Phi_{\mathbf{g}} : \mathbb{N} \times \mathbb{R}_{>0}^2 \times \mathbb{N} \times \mathbb{R}_{>0}^3 \to \mathbb{N}$, nondecreasing in each argument, such that
$$\operatorname{sosdeg}_{\mathbf{g}}(f) \le \Phi_{\mathbf{g}}(d, M, N, \rho^{-1}, \gamma^{-1}, \kappa)$$
for every polynomial $f \ge 0$ on $\mathcal{S}(\mathbf{g})$ satisfying the BHC with $\deg(f) \le d$, $\|f\|_1 \le M$, $|Z| \le N$, zero separation $\ge \rho$, $f \ge \gamma u_Z$ on $\mathcal{S}(\mathbf{g})$, and $\kappa_{\mathrm{BHC}}(f; \mathbf{g}) \le \kappa$?

## Known

- **Qualitative membership**: Marshall (2006) proved that whenever $\mathcal{Q}(\mathbf{g})$ is Archimedean and $f \ge 0$ on $\mathcal{S}(\mathbf{g})$ satisfies the BHC, then $f \in \mathcal{Q}(\mathbf{g})$, guaranteeing finite convergence of the moment-SOS hierarchy, though without an effective uniform degree bound.
- **Special cases (strict positivity and interior zeros)**: For strictly positive $f > 0$ on $\mathcal{S}(\mathbf{g})$ ($Z = \varnothing$), effective degree bounds depending on $\deg(f)$, $\|f\|_1$, and $f_{\min}^{-1}$ are classical (Prestel, 2001/2002; Nie–Schweighofer, 2007; Baldi–Mourrain, 2024; Blomenhofer et al., 2026) and were recently sharpened to $O(\delta^{-1/2} \log^2(2/\delta))$ in terms of positivity margin $\delta$ by Zhao and Gan (`arXiv:2610.26976v2`, October 2026). For nonnegative polynomials whose zeros lie strictly in the interior of $\mathcal{S}(\mathbf{g})$ ($I_z = \varnothing$), Kriel and Schweighofer (2019, Theorem 31) proved a uniform degree bound in terms of $d, M, N, \rho^{-1}, \gamma^{-1}$, and minimal eigenvalue bounds.
- **Status through December 2026**: No general uniform effective degree upper bound covering boundary zeros under the BHC parameters $(d, M, N, \rho^{-1}, \gamma^{-1}, \kappa)$ is known; Conjecture 1 of Baldi and Kočvara (`arXiv:2612.07255v1`) remains open.

In the primary source ([arXiv:2612.07255](https://arxiv.org/abs/2612.07255)), the authors state verbatim: "We relate this latter phenomenon to the degeneration of the boundary Hessian conditions margin, and propose conjectures for the asymptotic behavior of the degree of finite convergence."

## Sources

- Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (December 2026; Section 2.1, Definition 1 and Conjecture 1).
- Yuxiang Zhao and Ting Gan, *Sharp Degree Bounds for Putinar Certificates in Terms of the Positivity Margin via Analytic Sums of Squares*, [`arXiv:2610.26976v2`](https://arxiv.org/abs/2610.26976) (October 2026).

# Energy Dissipation Inequality for Nonlinear-Field Aggregation-Diffusion PDEs under Assumption (A1)

## Question

In dimension $N \ge 2$, consider the porous-medium aggregation-diffusion PDE with nonlinear $(s,p)$ Riesz potential:
$$\partial_t \rho = \Delta \rho^m - \chi \, \mathrm{div}\bigl(\rho \, \nabla \mathcal{K}_{s,p}(\rho)\bigr), \qquad \rho(0, \cdot) = \rho^0,$$
where $\mathcal{K}_{s,p}(\rho) = K_{s/2} \ast \bigl((K_{s/2} \ast \rho)^{1/(p-1)}\bigr)$, $K_{s/2}(x) = c_{N,s/2}|x|^{s - N}$, and $\chi > 0$. This equation is formally the $2$-Wasserstein gradient flow of the free energy
$$\mathcal{F}_{s,p}(\rho) = \frac{1}{m-1}\int_{\mathbb{R}^N} \rho^m \, dx - \frac{\chi(p-1)}{p}\int_{\mathbb{R}^N} \rho \, \mathcal{K}_{s,p}(\rho)\, dx.$$

Assume regime **(A1)**: $0 < s < 1$, $0 < sp < N$, $2 \le m < \frac{2-s}{1-s}$, and $2 \le p < p_0(m, s, N)$, where
$$p_0(m, s, N) = 2 + \frac{2s(N-s)(m-1) - N(m - 2 + s)}{2(1-s)(N-s)(m-1) + N(m - 2 + s)}.$$
For every mass $M > 0$, $\chi > 0$, and centered finite-second-moment density $\rho^0 \in \mathcal{Y}_{M, 2}$, does there exist a global-in-time weak solution $\rho$ satisfying the Energy Dissipation Inequality (EDI)
$$\mathcal{F}_{s,p}(\rho(T)) + \int_0^T \int_{\mathbb{R}^N} \left|\frac{m}{m-1}\nabla \rho(t)^{m-1} - \chi \nabla \mathcal{K}_{s,p}(\rho(t))\right|^2 \rho(t)\, dx\, dt \le \mathcal{F}_{s,p}(\rho^0) \qquad (\forall T \ge 0)?$$

## Known

In *Global existence for aggregation diffusion models with nonlinear field interactions* (arXiv:2612.07451v1, Dec 2026, Theorem 1.1), Bozzola and Mainini construct global weak solutions via the Jordan–Kinderlehrer–Otto (JKO) Wasserstein minimizing-movement scheme under any of three parameter regimes `(A1)`, `(A2)`, and `(A3)`. Under `(A2)` ($1/2 \le s \le 1$, $1 < p < 2$) and `(A3)` ($1/2 \le s < 1$, $2 \le p \le p_1(s, N)$), they establish the Energy Dissipation Inequality (1.3) for all $T \ge 0$.

Under `(A1)`—the only regime covering low-order nonlocal interactions $0 < s < 1/2$ with $p \ge 2$ and $2 \le m < (2-s)/(1-s)$—they prove global existence of weak solutions (Theorem 1.1 (i)–(vii)) but state in Section 1.4: *"We also leave the validity of the energy dissipation inequality (1.3) under assumption (A1) as an open problem."*

## Lean statement

Formalized constructively (and strengthened beyond the original batch submission) in `Statement.lean` as `AI4S_AS1576.AggregationDiffusionEDIAssumptionA1`. Defines `rieszConst`, `rieszKernel`, `rieszPotential`, `nonlinearRieszPotential`, `freeEnergy`, `HasWellDefinedFreeEnergy` (ensuring a.e. integrability of the Riesz convolutions and integrability of the interaction energy for all $t \ge 0$), `InYM2`, `weakVelocityField`, `IsGlobalWeakSolution` (enforcing narrow continuity on $[0, +\infty)$, $L^2((0,T); L^2(\mathbb{R}^N))$ distributional gradients $G_1 = \nabla(\rho^{m-1})$ and $G_2 = \nabla\mathcal{K}_{s,p}(\rho)$ via space-time integration by parts against smooth compactly supported test functions, and the continuity equation), `SatisfiesEDI` (including $L^2_\rho((0,T) \times \mathbb{R}^N)$ integrability of the dissipation integrand), and `AssumptionA1`, together with four proved sanity theorems (`assumptionA1_nonempty`, `rieszKernel_zero`, `freeEnergy_zero`, `dissipation_integrand_nonneg`).

## Sources

- [Global existence for aggregation diffusion models with nonlinear field interactions (Bozzola and Mainini, 2026)](https://arxiv.org/abs/2612.07451)

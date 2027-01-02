# Unconditional Byzantine Robustness of Median Convex Hull Search in Federated Newton Methods

## Question

Under an honest majority ($\alpha \in [0, 1/2)$) and the standard regularity assumptions of `arXiv:2612.38183v1` (Conditions 1, 2, and 4) **without** assuming Condition 7 (bounded honest dispersion independent of Byzantine candidate proposals), does MCHS unconditionally tolerate arbitrary Byzantine messages -- converging linearly to $\widehat{\boldsymbol{\theta}}_{\mathcal{H}}$ up to an error floor controlled solely by $(\mu, L, \alpha)$ and intrinsic honest data heterogeneity -- or does there exist an adversarial Byzantine candidate-injection strategy that causes MCHS to diverge or incur arbitrarily large estimation error?

## Known

Consider a federated empirical risk minimization system with $K$ workers, where each worker $k \in [K]$ holds $n$ i.i.d. local observations $\mathbf{x}_{ki} \in \mathbb{R}^{p} \sim \mathcal{D}_{k}$ drawn from potentially heterogeneous distributions $\mathcal{D}_{k}$, and evaluates a twice continuously differentiable loss $\ell : \mathbb{R}^{p} \times \mathbb{R}^{d} \to \mathbb{R}$. A fixed unknown subset $\mathcal{B} \subseteq [K]$ of size $|\mathcal{B}| = \alpha K$ with $\alpha \in [0, 1/2)$ is Byzantine and may transmit arbitrary adversarial vectors and matrices, while the honest majority $\mathcal{H} = [K] \setminus \mathcal{B}$ follows the protocol. The target is the honest empirical minimizer
$$\widehat{\boldsymbol{\theta}}_{\mathcal{H}} = \arg\min_{\boldsymbol{\theta} \in \mathbb{R}^{d}} \frac{1}{n|\mathcal{H}|} \sum_{k \in \mathcal{H}} \sum_{i=1}^{n} \ell(\mathbf{x}_{ki}, \boldsymbol{\theta}),$$
with honest empirical objective $\mathcal{L}_{\mathcal{H}}(\boldsymbol{\theta})$ satisfying Conditions 1, 2, and 4 of `arXiv:2612.38183v1` ($\mu \mathbf{I} \preceq \nabla^{2}\mathcal{L}_{\mathcal{H}} \preceq L \mathbf{I}$ and $M$-Lipschitz Hessian on $\mathbb{B}(\widehat{\boldsymbol{\theta}}_{\mathcal{H}}, r_{0})$, plus sub-Gaussian score regularity).

In **Convex Hull Search (CHS, Algorithm 1)**, at each outer iteration $r = 0, \dots, R-1$ the server forms a local quadratic surrogate $\widetilde{\mathcal{L}}(\boldsymbol{\theta} \mid \widehat{\boldsymbol{\theta}}_{r})$, collects local Newton candidate parameters $\widehat{\boldsymbol{\theta}}_{k,r,0}$ (subsampling $\lfloor \sqrt{d} \rfloor - 1$ candidates when $K > \lfloor \sqrt{d} \rfloor - 1$), and alternates simplex weight quadratic programming over scaled squared prediction-error matrices $\Gamma \boldsymbol{\Sigma}_{k,r,t}^{\top}\boldsymbol{\Sigma}_{k,r,t}$ with $T$ inner gradient-descent steps replacing the two lowest-weight candidates. **Theorem 1** proves linear convergence of CHS under bounded total Byzantine corruption (Condition 3: $\|\mathbf{e}_{r,t}\| \le \varepsilon_{g}$ and $\|\mathbf{A}_{r,t}\| / (\Gamma(1-\alpha)K) \le \zeta_{\mathcal{Q}}$) with contraction factor $q_{T} = (1 + a_{T})/2$ ($a_{T} = \sqrt{L/\mu}(1 - \mu/L)^{T/2} < 1$) and error floor $b / (1 - q_{T})$ where $b = \varepsilon_{g}/\mu + 2\sqrt{L\zeta_{\mathcal{Q}}}/\mu$. **Theorem 2** establishes asymptotic normality $\sqrt{N}(\widehat{\boldsymbol{\theta}}_{R_{N}} - \boldsymbol{\theta}_{N}^{*}) \xrightarrow{d} \mathcal{N}(0, \mathbf{H}^{-1}\mathbf{B}\mathbf{H}^{-1})$ in the honest case $\alpha = 0$.

To remove the bounded-corruption requirement (Condition 3), **Median Convex Hull Search (MCHS)** replaces both the gradient aggregation channel and the symmetrized evaluation-matrix channel with coordinate-wise median aggregation followed by positive-semidefinite projection $\mathbf{S}_{r,t}^{+}$. **Theorem 3** proves that MCHS achieves linear convergence with error floor
$$b_{\mathrm{MCHS}} = \frac{V_{g}}{\mu\sqrt{1 - 2\alpha}} + \frac{2}{\mu}\sqrt{\frac{2 L V_{S}}{\sqrt{1 - 2\alpha}}}$$
under **Condition 7 (Bounded honest dispersion)**, which assumes deterministic constants $V_{g}, V_{S} > 0$ independent of Byzantine messages such that
$$\frac{1}{|\mathcal{H}|}\sum_{k \in \mathcal{H}} \left\|\nabla \mathcal{Q}_{k,r}\big(\widehat{\boldsymbol{\theta}}_{r,t}(\widehat{\mathbf{w}})\big) - \nabla \mathcal{Q}_{r}\big(\widehat{\boldsymbol{\theta}}_{r,t}(\widehat{\mathbf{w}})\big)\right\|^{2} \le V_{g}^{2}, \qquad \frac{1}{|\mathcal{H}|}\sum_{k \in \mathcal{H}} \left\|\mathbf{S}_{k,r,t} - \mathbf{S}_{\mathcal{H},r,t}\right\|_{F}^{2} \le V_{S}^{2}.$$

However, as Section 3 explains immediately after Theorem 3, Byzantine workers can inject extreme candidate parameters $\widehat{\boldsymbol{\theta}}_{k,r,0}$ into the candidate pool, which can amplify discrepancies among the honest workers' local evaluation matrices $\mathbf{S}_{k,r,t}$ and violate Condition 7 even when $\alpha < 1/2$. Consequently, Theorem 3 is only conditional on Condition 7 and does not settle whether MCHS itself resists arbitrary unrestricted Byzantine messages.

Primary source open-problem quote: > "Whether MCHS itself can tolerate such arbitrary messages remains open, since a violation of Condition 7 alone does not imply that the estimator fails."

## Sources

- [Robust Federated Newton Methods via Convex Hull Search (arXiv:2612.38183)](https://arxiv.org/abs/2612.38183)

# Super-Exponential Initial-Gap Round Complexity of High-Dimensional Weakly Convex Optimization

## Question

Determine whether, when the ambient dimension $d$ is allowed to grow freely with the problem parameters $(G, \rho, \Delta, \varepsilon, P)$, the optimal randomized (or deterministic) first-order round complexity for finding an $\varepsilon$-Moreau-stationary point over $\mathcal{F}_{d}(G, \rho, \Delta)$ continues to scale linearly with the initial objective gap $\Delta$ (i.e., $\Theta(\rho G^{2}\Delta / \varepsilon^{4})$) in the super-exponential regime $\rho\Delta / G^{2} > \exp(\Omega(G^{2}/\varepsilon^{2}))$, or whether a sublinear-in-$\Delta$ complexity phase transition occurs beyond the exponential range covered by Theorem 1.

## Known

Let $\mathcal{F}_{d}(G, \rho, \Delta)$ denote the class of $\rho$-weakly convex (meaning $x \mapsto f(x) + \frac{\rho}{2}\|x\|^{2}$ is convex), $G$-Lipschitz functions $f : \mathbb{R}^{d} \to \mathbb{R}$ satisfying the initial objective gap bound $f(0) - \inf_{x \in \mathbb{R}^{d}} f(x) \le \Delta$. Near-stationarity is measured by the gradient norm of the Moreau envelope
$$f_{1/(2\rho)}(x) := \min_{y \in \mathbb{R}^{d}} \left\{ f(y) + \rho \|y - x\|^{2} \right\},$$
where an algorithm seeks $\hat{x} \in \mathbb{R}^{d}$ with $\|\nabla f_{1/(2\rho)}(\hat{x})\| \le \varepsilon$ using exact first-order oracle queries (function value and subgradient) with up to $P \ge 1$ parallel queries per round.

In `arXiv:2612.06342v1`, Liu and Wu resolve the dependence on the initial gap $\Delta$ across two sharply contrasting regimes. First, in **Theorem 1** (high-dimensional randomized parallel lower bound), there exist universal constants $E_{0}, c_{1}, c_{2} > 0$ such that for $E = G^{2}/\varepsilon^{2} \ge E_{0}$ and any normalized initial gap $r = \rho\Delta / G^{2}$ in the exponential range
$$1 \le r \le \exp(c_{1} E), \quad \text{i.e.,} \quad \frac{G^{2}}{\rho} \le \Delta \le \frac{G^{2}}{\rho}\exp\!\left(c_{1}\frac{G^{2}}{\varepsilon^{2}}\right),$$
for every finite parallel budget $P \ge 1$ and dimension $D \le C_{p}(1+r)^{2} E^{5} \log(P(1+r)E)$, every randomized algorithm succeeding with probability $p \in (1/2, 1)$ requires $\Omega(\rho G^{2}\Delta / \varepsilon^{4})$ rounds -- matching the classical subgradient upper bound $O(\rho G^{2}\Delta / \varepsilon^{4})$ (Davis and Drusvyatskiy 2018) with no parallel speedup. Second, in **Theorem 2** (fixed-dimension function-value search), for fixed dimension $d \ge 2$ and $0 < \varepsilon < G$, a deterministic zero-order box-reduction method achieves $\|\nabla f_{1/(2\rho)}(\hat{x})\| \le \varepsilon$ in $O_{d}((G/\varepsilon)^{d-1}[1 + \log(1 + \rho\Delta/\varepsilon^{2})]^{d})$ function-value queries, which is only polylogarithmic in $\Delta$.

Primary source open-problem quote: > "An open question is whether the optimal round complexity remains proportional to the initial objective gap beyond the exponential range covered here, when the dimension is allowed to grow with the problem parameters."

## Sources

- [Large Initial Gaps in Weakly Convex Optimization (arXiv:2612.06342)](https://arxiv.org/abs/2612.06342)

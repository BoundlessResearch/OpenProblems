# Parameter-Free Pure Differential Privacy for Heavy-Tailed Stochastic Convex Optimization

## Question

Consider heavy-tailed stochastic convex optimization (SCO) over a convex compact domain $\mathcal{W} \subset \mathbb{R}^d$ of $\ell_2$-diameter $D$, where an algorithm receives $n$ i.i.d. samples $Z = (z_1, \dots, z_n) \sim P^n$ and seeks to minimize the population risk $F(w) := \mathbb{E}_{z \sim P}[f(w, z)]$. Instead of assuming a uniformly bounded Lipschitz constant $\sup_{w \in \mathcal{W}, z \in \mathcal{Z}} \|\nabla f(w, z)\|_2 \le L$, one assumes only a bounded $k$-th gradient moment ($k \ge 2$):
$$\mathbb{E}_{z \sim P}\!\left[\sup_{w \in \mathcal{W}} \|\nabla f(w, z)\|_2^k\right] \le G_k^k.$$
Lowy (`arXiv:2604.06492v2`, NeurIPS 2026) determines the minimax optimal excess risk under pure $\varepsilon$-differential privacy up to logarithmic factors as
$$\widetilde{\Theta}\!\left(G_k D \left(\frac{d}{n\varepsilon}\right)^{1 - 1/k} + \frac{G_2 D}{\sqrt{n}}\right),$$
via recursive localized Lipschitz extensions $f_C(w, z) := \inf_{y \in \mathcal{W}}[f(y, z) + C\|w - y\|_2]$, assuming the moment bound $G_k$ is publicly known in advance so the extension threshold $C$ can be calibrated directly as a function of $G_k$.

Can a **parameter-free** pure $\varepsilon$-differentially private SCO algorithm—without prior knowledge of $G_k$ (or of a worst-case Lipschitz parameter $L$)—achieve (or nearly match) the minimax optimal heavy-tailed excess risk across unknown moment scales $G_k$, or do strict pure-DP unknown-scale barriers prevent parameter-free optimality?

**Open Problem (`arXiv:2604.06492v2`, Appendix B, Remark B.1):** *"Parameter-free DP SCO is an interesting direction for future work."*

## Known

- **Known-$G_k$ pure $\varepsilon$-DP minimax rate:** Lowy (`arXiv:2604.06492v2`, Section 3 & Section 4) proves that recursive localized Lipschitz-extension optimization achieves high-probability excess risk $O\!\left(G_k D (d \log(1/\delta)/(n\varepsilon))^{1-1/k} + G_2 D \sqrt{\log(1/\delta)/n}\right)$ under pure $\varepsilon$-DP in polynomial time with high probability (and deterministic polynomial time for bounded $L$ or structured polyhedral losses), matching a high-probability lower bound up to logarithmic factors. However, every algorithm in the framework takes $G_k$ as a known input to set $C$.
- **Relaxed-DP heavy-tailed SCO:** Under $\rho$-zero-concentrated DP ($\rho$-zCDP), Asi, Liu, and Tian (`arXiv:2406.02789`, NeurIPS 2024) and Lowy and Razaviyayn (`JPC` 2025) obtained optimal heavy-tailed rates via noisy clipped-gradient reductions, again assuming known moment parameters $G_k$.
- **Parameter-free barriers and adjacent developments:** Earlier adaptive or parameter-free private optimization methods (e.g., Asi, Lévy, and Duchi, *NeurIPS 2021*) still relied on uniform Lipschitz assumptions or approximate privacy guarantees, while Karwa and Vadhan (`arXiv:1711.03908`, ITCS 2018) established private estimation and scale-overhead bounds when the distribution's variance/scale is unknown in advance. Recent 2026 works—including Lowy (`arXiv:2611.28460v1`, Nov 2026) on $(\varepsilon, \delta)$-user-level heavy-tailed SCO (assuming known 2nd/$k$-th moment bounds) and Joseph and Kulesza (`arXiv:2610.36281v1`, NeurIPS 2026) on privately choosing $\ell_2$ clipping thresholds for vector sums via residual coherence—do not yield parameter-free pure $\varepsilon$-DP SCO.

In the primary source ([arXiv:2604.06492](https://arxiv.org/abs/2604.06492)), the authors state verbatim: "Prior work characterized the minimax optimal rate for $\rho$-zero-concentrated DP SCO up to logarithmic factors in this setting, but the pure $\varepsilon$-DP case has remained open."

## Sources

- Andrew Lowy, "Optimal Rates for Pure $\varepsilon$-Differentially Private Stochastic Convex Optimization with Heavy Tails", *NeurIPS 2026*, [arXiv:2604.06492v2](https://arxiv.org/abs/2604.06492), Appendix B, Remark B.1.
- Hilal Asi, Daogao Liu, and Kevin Tian, "Private Stochastic Convex Optimization with Heavy Tails: Near-Optimality from Simple Reductions", *NeurIPS 2024*, [arXiv:2406.02789](https://arxiv.org/abs/2406.02789).
- Andrew Lowy, "Optimal User-Level Private Stochastic Convex Optimization and Mean Estimation with Heavy Tails", [arXiv:2611.28460](https://arxiv.org/abs/2611.28460) (Nov 2026).
- Matthew Joseph and Alex Kulesza, "Privately Clipping Heavy-Tailed Data", *NeurIPS 2026*, [arXiv:2610.36281](https://arxiv.org/abs/2610.36281) (Oct 2026).

# The Jiang-Shi Critical Power-Law Hopping (r = d) Delocalization Conjecture for Anderson Models with Bounded-Density Site Potentials

## Question

Consider the random long-range Anderson operator on $\ell^2(\mathbb{Z}^d)$ ($d \ge 1$) given by
$$(H_{\lambda,\omega} u)(x) = V_x(\omega) u(x) + \lambda \sum_{y \in \mathbb{Z}^d} T(x, y) u(y),$$
where $\lambda > 0$ is the hopping strength (inverse disorder), $\{V_x\}_{x \in \mathbb{Z}^d}$ are independent and identically distributed real random site potentials with common Borel probability distribution $\mu$ on $\mathbb{R}$, and $T$ is a deterministic self-adjoint bounded hopping kernel on $\ell^2(\mathbb{Z}^d)$ satisfying the power-law decay bound
$$|T(x, y)| \le C (1 + |x - y|)^{-r} \qquad (x, y \in \mathbb{Z}^d)$$
for some constant $C > 0$, where $|x| = \max_{1 \le i \le d} |x_i|$.

At the critical decay exponent $r = d$, does there exist a dimension $d \ge 1$, a deterministic bounded self-adjoint kernel $T$ decaying at rate $r = d$, and a single-site distribution $\mu$ having a bounded Lebesgue density such that almost surely $H_{\lambda,\omega}$ fails to have pure point spectrum for arbitrarily small $\lambda > 0$?

## Known

From the source abstract (arXiv:2612.05335):

> "The hopping matrix $T$ need not be translation invariant."


- In *Localization for Anderson Models with Power-Law Hopping at Non-Subcritical Decay Exponents* (`arXiv:2612.05335v1`, Section 1, Theorems 1.1 and 1.2), Huajian Jiang and Yunfeng Shi establish strong-disorder Anderson localization (almost-sure pure point spectrum, simple eigenvalues, and weighted $\ell^1$ eigenfunction decay) whenever $r > d/\rho$ under $\rho$-Hölder concentration $S_\mu(h) = \sup_{a \in \mathbb{R}} \mu([a, a+h]) \lesssim h^\rho$ ($0 < \rho \le 1$), as well as at the critical exponent $r = d/\rho$ for $0 < \rho < 1$ under the logarithmic strengthening $S_\mu(h) \lesssim h^\rho [\log(1/h)]^{-\beta}$ ($\beta > 3d + 2 + (2+\sigma)\rho$).
- As shown in Remark 1.4 of `arXiv:2612.05335v1`, the condition $\rho < 1$ is indispensable: for $\rho = 1$, $S_\mu(h) = o(h)$ as $h \downarrow 0$ is impossible for any probability measure, because covering a bounded interval $J$ of positive $\mu$-mass yields $\mu(J) \le (|J|/h + 2) S_\mu(h)$. Consequently, single-site spectral averaging at $r = d$ and bounded density leaves the expected resonant density per dyadic shell non-summable.
- For translation-invariant $1$-dimensional kernels $T(n,m) = |n-m|^{-r}$ with $\operatorname{Unif}[-1,1]$ potentials, Jiang and Shi (`arXiv:2611.02724v1`, November 2026) prove all-disorder localization for $r > 3/2$. Whether a bounded-density model with $r = d$ bounded hopping exhibits failure of pure point spectrum almost surely for arbitrarily small $\lambda > 0$ remains open.

## Sources

- Huajian Jiang and Yunfeng Shi (2026), *Localization for Anderson Models with Power-Law Hopping at Non-Subcritical Decay Exponents* ([arXiv:2612.05335v1](https://arxiv.org/abs/2612.05335)), Section 1 and Remark 1.4.
- Huajian Jiang and Yunfeng Shi (2026), *All-Disorder Localization for the One-Dimensional Anderson Model with Power-Law Hopping* ([arXiv:2611.02724v1](https://arxiv.org/abs/2611.02724)).

# Sharp Large-N Limit Constant in Supercritical Fermionic Fractional Hardy Inequalities

## Question

For every dimension $d \ge 1$ and supercritical exponent $s \in (d/2, (d+2)/2)$ with $(d, s) \ne (1, 1)$ (in particular, the flagship physical case $d = 2$, $1 < s < 2$ and the one-dimensional fractional range $d = 1$, $1/2 < s < 3/2$, $s \ne 1$), determine the exact value (or an explicit single-particle or few-body variational characterization) of the supercritical limit constant
$$a_{d, s} = \lim_{N \to \infty} \kappa_{N}^{(d, s)},$$
and decide whether $a_{d, s}$ coincides with the two-body constant $\kappa_{2}^{(d, s)}$ (as occurs at $d = s = 1$) or is strictly smaller for some or all $(d, s) \ne (1, 1)$.

## Known

For integer dimension $d \ge 1$, exponent $s > 0$, and particle count $N \ge 2$, let $H_{\mathrm{a}}^{s}(\mathbb{R}^{dN})$ denote the closed subspace of the fractional Sobolev space $H^{s}(\mathbb{R}^{dN})$ consisting of spinless fermionic (antisymmetric) $N$-body wavefunctions satisfying
$$\Psi(x_{1}, \dots, x_{i}, \dots, x_{j}, \dots, x_{N}) = -\Psi(x_{1}, \dots, x_{j}, \dots, x_{i}, \dots, x_{N})$$
for almost every $\mathbf{x}_{N} = (x_{1}, \dots, x_{N}) \in \mathbb{R}^{dN}$ and every pair $1 \le i < j \le N$. Here $(-\Delta_{i})^{s}$ acts in Fourier space on the $i$-th coordinate $x_{i} \in \mathbb{R}^{d}$ as multiplication by $|\xi_{i}|^{2s}$. Define the optimal $N$-particle fermionic Hardy constant by the scale-invariant variational quotient
$$\kappa_{N}^{(d, s)} = \inf_{\Psi \in H_{\mathrm{a}}^{s}(\mathbb{R}^{dN}) \setminus \{0\}} \frac{\sum_{i=1}^{N} \langle \Psi, (-\Delta_{i})^{s}\Psi \rangle}{\sum_{1 \le i < j \le N} \langle \Psi, |x_{i} - x_{j}|^{-2s}\Psi \rangle}.$$

In the subcritical regime $0 < s < d/2$ (with $s \le 1$), Frank, Hoffmann-Ostenhof, Laptev, and Solovej (2024) showed that $N^{1 - 2s/d}\kappa_{N}^{(d, s)}$ converges to a positive limit characterized by a single-particle Thomas-Fermi variational problem on $\mathbb{R}^{d}$. In `arXiv:2612.15229v1`, Visconti resolves the critical regime $s = d/2$ and establishes existence of a positive limit throughout the supercritical regime $d/2 < s < (d+2)/2$ (**Theorem 1**):
- **Critical case ($s = d/2$)**: $\lim_{N \to \infty} (\ln N)\kappa_{N}^{(d, d/2)} = 2 d c_{d}^{\mathrm{TF}} / |\mathbb{S}^{d-1}|$, where $c_{d}^{\mathrm{TF}} = (4\pi)^{d/2}\Gamma(d/2 + 1)/2$ and $|\mathbb{S}^{d-1}| = 2\pi^{d/2}/\Gamma(d/2)$ (confirming the $d=2$ conjecture that the limit equals $4$).
- **Supercritical case ($d/2 < s < (d+2)/2$)**: Combining spectator-particle monotonicity (showing $\kappa_{N}^{(d, s)}$ is nonincreasing in $N$) with nearest-neighbor domination (**Proposition 9**, proved for the full range $0 < s < (d+2)/2$ via Yafaev's odd-function fractional Hardy inequality and a local exchange-hole bound, **Lemma 11**), Theorem 1 proves that there exists a strictly positive constant $a_{d, s} > 0$ depending only on $(d, s)$ such that
$$\lim_{N \to \infty} \kappa_{N}^{(d, s)} = a_{d, s}.$$
However, unlike the subcritical and critical regimes, the argument yields no explicit expression or sharp variational characterization for $a_{d, s}$. Only the one-dimensional case $d = s = 1$ is known, where Hoffmann-Ostenhof, Hoffmann-Ostenhof, Laptev, and Tidblom (2008) established $\kappa_{N}^{(1, 1)} = 1/2$ for every $N \ge 2$ (hence $a_{1, 1} = 1/2$).

Primary source open-problem quote: > "Finding the precise value of the supercritical limit remains open except when $d = s = 1$, in which case $\kappa_{N}^{(1, 1)} = \frac{1}{2}$ for any $N \geq 2$ [18]."

## Sources

- [Critical fermionic Hardy inequalities (arXiv:2612.15229)](https://arxiv.org/abs/2612.15229)

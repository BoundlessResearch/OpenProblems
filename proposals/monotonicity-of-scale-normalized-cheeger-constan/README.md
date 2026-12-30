# Monotonicity of Scale-Normalized Cheeger Constants for Outer Parallel Bodies

## Question

For every nonempty compact convex body $\Omega \in \mathcal{K}^n$ in $\mathbb{R}^n$ with inradius $r(\Omega)$, is the scale-normalized Cheeger function
$$t \longmapsto |\Omega_t|^{1/n} h(\Omega_t)$$
monotonically decreasing on $(-r(\Omega), +\infty)$, where $\Omega_t$ denotes the outer parallel body of $\Omega$ at distance $t \ge 0$ ($\Omega_t = \Omega + t B_n$, and inner parallel body for $t \in (-r(\Omega), 0)$) and $h(\Omega_t)$ is its Cheeger constant?

As a consequence, does the Cheeger set $C^\Omega$ satisfy
$$\frac{\mathcal{H}^{n-1}(\partial C^\Omega \cap \partial \Omega)}{\mathcal{H}^{n-1}(\partial \Omega)} \ge \frac{1}{n} \cdot \frac{|C^\Omega|}{|\Omega|}?$$

## Known

- Ftouhi (2024, `arXiv:2412.20917v2`) introduced the scale-invariant quantity $|\Omega_t|^{1/n} h(\Omega_t)$ and proved monotonicity in the planar case $n = 2$, establishing the derivative of $h(\Omega_t)$ in arbitrary dimension and leaving the full scale-normalized monotonicity conjecture (Conjecture 1) open for $n \ge 3$ (while also noting an analogous open question for the first Dirichlet eigenvalue of the Laplacian).
- In October 2026, Fattah, Ftouhi, and Saracco (`arXiv:2610.29704`) extended planar monotonicity to the full total isoperimetric profile (citing Ftouhi's planar Cheeger result) and confirmed that dimensions $n \ge 3$ remain open.

In the primary source ([arXiv:2412.20917](https://arxiv.org/abs/2412.20917)), the authors state verbatim: "We prove that for every planar convex set $\Omega$, the function $t\in (-r(\Omega),+\infty)\longmapsto \sqrt{|\Omega_t|}h(\Omega_t)$ is monotonically decreasing, where $r$, $|\cdot|$ and $h$ stand for the inradius, the measure and the Cheeger constant and $(\Omega_t)$ for parallel bodies of $\Omega$."

## Sources

- Ilias Ftouhi (2024), *The monotonicity of the Cheeger constant for parallel bodies* ([arXiv:2412.20917v2](https://arxiv.org/abs/2412.20917)), Conjecture 1.
- Zakaria Fattah, Ilias Ftouhi, and Giorgio Saracco (2026), *Monotonicity and evolution of total isoperimetric profiles under Minkowski regularization* ([arXiv:2610.29704](https://arxiv.org/abs/2610.29704)).

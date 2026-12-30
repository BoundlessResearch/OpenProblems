# Exact Symmetry-Breaking Transition in Maz'ya's Planar Two-Weight Hardy Inequality for p ≠ 2

## Question

Let $1 \le p < \infty$ with $p \neq 2$, let $\gamma \in \mathbb{R} \setminus \{\gamma_c\}$ where $\gamma_c = 1 - 2/p$, and consider the admissible potential class
$$\mathcal{A}_{p,\gamma} := \bigl\{\psi \in C_0^\infty(\mathbb{R}^2;\mathbb{R}) : \nabla\psi(0) = 0 \text{ if } \gamma < \gamma_c\bigr\}.$$
Let $C(p, \gamma)$ be the sharp constant in Maz'ya's planar two-weight Hardy inequality
$$\int_{\mathbb{R}^2} |\nabla\psi(x)|^p |x|^{p(\gamma-1)}\,dx \le C(p,\gamma) \int_{\mathbb{R}^2} |D^2\psi(x)|_F^p |x|^{p\gamma}\,dx, \qquad |D^2\psi|_F^2 = \psi_{x_1 x_1}^2 + 2\psi_{x_1 x_2}^2 + \psi_{x_2 x_2}^2,$$
and let $C_{\mathrm{rad}}(p,\gamma) = \bigl[1 + (\gamma - 1 + 2/p)^2\bigr]^{-p/2}$ be the sharp constant over radial potentials. For $p \neq 2$, what is the exact parameter transition between the radial-sharpness regime $C(p,\gamma) = C_{\mathrm{rad}}(p,\gamma)$ and the symmetry-breaking regime $C(p,\gamma) > C_{\mathrm{rad}}(p,\gamma)$, and what is the exact value of $C(p,\gamma)$ throughout the transition region?

## Known

- At $p = 2$, Costin and Maz'ya (*Sharp Hardy–Leray inequality*, 2008) determined the exact transition explicitly via the divergence-free rotation correspondence: $C(2,\gamma) = (1+\gamma^2)^{-1} = C_{\mathrm{rad}}(2,\gamma)$ for $\gamma \le -1 - \sqrt{3}$ or $\gamma \ge -1 + \sqrt{3}$, whereas strict symmetry breaking holds on $(-1 - \sqrt{3}, -1 + \sqrt{3}) \setminus \{0\}$ with $C(2,\gamma) = \frac{1+(1-\gamma)^2}{\gamma^2(3+(1-\gamma)^2)}$.
- In *Near-Critical Asymptotics and Radial Sharpness for a Two-Weight Hardy Inequality* (`arXiv:2611.02328v1`, Nov 2, 2026), Yerkin Shaimerdenov and Nurgissa Yessirkegenov prove the near-critical asymptotic $\lim_{\gamma \to \gamma_c} 2^{p/2} |\gamma - \gamma_c|^p C(p,\gamma) = 1$ for every $1 \le p < \infty$, compute $C_{\mathrm{rad}}(p,\gamma) = [1 + (\gamma - 1 + 2/p)^2]^{-p/2}$ in the radial class, establish explicit parameter rays where $C(p,\gamma) = C_{\mathrm{rad}}(p,\gamma)$ for $p > 1$, and give two sufficient symmetry-breaking criteria (local angular instability $S_p(a) < 0$ and the first-harmonic test), showing that linear angular stability is insufficient for radial sharpness (e.g., at $p = 4, \gamma = 5/4$) and leaving the exact transition for $p \neq 2$ open.
- Independently, Suman Das (`arXiv:2611.09009v1`, Nov 6, 2026, Theorems 1.2–1.3 and Section 7) narrows the unresolved parameter range around $a = \gamma - 1 + 2/p = 0$ to bounded intervals $(-A_0, A_p^+)$ for $1 \le p < 2$ and $(-A_p^-, E_p^+)$ for $p > 2$ (including $p = 1$ via homogeneous calibration), establishes symmetry breaking on $-1 \le a \le 1/2$ ($p \ge 1$) and $-1-\sqrt{3} \le a \le -1+\sqrt{3}$ ($2 < p \le 4$), characterizes the periodic second variation (showing global symmetry breaking at $(p, a) = (4, 7/10)$ despite nonnegative second variation), and constructs a two-frequency angular interaction improving single-mode tests at $(p,a)=(4,-1/2)$. Determining the exact transition boundaries and exact constant $C(p,\gamma)$ for $p \neq 2$ remains open.

In the primary source ([arXiv:2611.02328](https://arxiv.org/abs/2611.02328)), the authors state verbatim: "The exact transition remains open for $p\ne2$."

## Sources

- Yerkin Shaimerdenov and Nurgissa Yessirkegenov (2026), *Near-Critical Asymptotics and Radial Sharpness for a Two-Weight Hardy Inequality* ([arXiv:2611.02328v1](https://arxiv.org/abs/2611.02328)), Abstract, Section 2.1, and Sections 3.1–3.6.
- Suman Das (2026), *Critical Resonance and the Radial Branch in Maz'ya's Weighted Hessian--Gradient Inequality* ([arXiv:2611.09009v1](https://arxiv.org/abs/2611.09009)), Theorems 1.2–1.3 and Section 7.

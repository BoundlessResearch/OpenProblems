# Exact Fixed Convex-Lens Spectral Constants for Non-Right Angles

## Question

For each half-angle $\alpha \in (0, \pi/2)$, consider the normalized closed disks

$$D_\alpha^{\pm} := \{z \in \mathbb{C} : |z \mp i\cot\alpha| \le \csc\alpha\}$$

and their convex-lens intersection $\mathcal{L}_\alpha := D_\alpha^+ \cap D_\alpha^-$, whose boundary circular arcs meet at the vertices $-1$ and $1$ with interior angle $2\alpha$. For a complex Hilbert space $\mathcal{H}$ and bounded linear operator $A \in \mathcal{B}(\mathcal{H})$, von Neumann's inequality identifies the two spectral-set constraints "$D_\alpha^+$ and $D_\alpha^-$ are spectral sets for $A$" with $\|A \mp i\cot\alpha\, I\| \le \csc\alpha$. Define the **fixed convex-lens spectral constant**

$$C(\alpha) := \sup_{\substack{\mathcal{H},\, A \in \mathcal{B}(\mathcal{H}) \\ \|A \mp i\cot\alpha\, I\| \le \csc\alpha}} \ \sup_{\substack{p \in \mathbb{C}[z] \\ p \ne 0}} \frac{\|p(A)\|}{\max_{z \in \mathcal{L}_\alpha} |p(z)|},$$

equivalently the least constant $C \ge 1$ such that $\|r(B)\| \le C \sup_{z \in \mathcal{S}_\alpha} |r(z)|$ holds for every complex Hilbert space $\mathcal{H}$, every bounded operator $B \in \mathcal{B}(\mathcal{H})$ with numerical range $W(B) \subseteq \mathcal{S}_\alpha := \{re^{i\theta} : r \ge 0,\ |\theta| \le \alpha\}$, and every rational function $r$ with poles off $\mathcal{S}_\alpha \cup \{\infty\}$ (and likewise for the completely bounded matrix-valued constant $C_{\mathrm{cb}}(\alpha)$).

**Open Problem** (Zijian Zeng, `arXiv:2609.25027v1`, Abstract and Section 1; Putinar and Tsikalas, `arXiv:2611.01503v2`, Section 1): Determine the exact value of $C(\alpha)$ (and $C_{\mathrm{cb}}(\alpha)$, together with extremal operators and test functions) for every non-right angle $\alpha \in (0, \pi/2) \setminus \{\pi/4\}$.

> "The exact value of $C(\alpha)$ is unknown except at the disk endpoint $\alpha=\pi/2$."
> — Zijian Zeng, *Fixed Convex-Lens Spectral Constants: Möbius Reduction, Sharp Model Theorems, and Angle-Dependent Bounds* (`arXiv:2609.25027v1`, Abstract; Section 1 states *"The unrestricted value of (1.4) remains open for $0<\alpha<\pi/2$."*, and the arXiv comment notes *"The unrestricted fixed-lens constant remains open"* — subsequently settled at $\alpha = \pi/4$ by Putinar and Tsikalas, `arXiv:2611.01503v2`, leaving $(0, \pi/2) \setminus \{\pi/4\}$ open)

## Known

- **Disk and right-angle endpoints ($\alpha = \pi/2$ and $\alpha = \pi/4$):** At $\alpha = \pi/2$, $\mathcal{L}_{\pi/2} = \overline{\mathbb{D}}$ and von Neumann's inequality gives $C(\pi/2) = C_{\mathrm{cb}}(\pi/2) = 1$. At the right angle $\alpha = \pi/4$, Mihai Putinar and Georgios Tsikalas (`arXiv:2611.01503v2`, Nov 2026, Theorem C and Corollary 5.18) proved that both the scalar and complete constants equal $\sqrt{2}$ ($C(\pi/4) = C_{\mathrm{cb}}(\pi/4) = \sqrt{2}$), matching the $2 \times 2$ lower bound of Crouzeix (`SIAM J. Matrix Anal. Appl.` 37(1):420–442, 2016) and answering Crouzeix's right-angle question.
- **Acute lenses ($0 < \alpha < \pi/4$):** Putinar and Tsikalas (`arXiv:2611.01503v2`, Theorem C and Corollary 5.18) proved the two-sided bounds
  $$2^{1 - 2\alpha/\pi} \le C(\alpha) \le C_{\mathrm{cb}}(\alpha) \le \sqrt{4 - \frac{8\alpha}{\pi}},$$
  which agree at $\alpha \to 0^+$ (giving the strip constant $2$) and at $\alpha = \pi/4$ ($\sqrt{2}$), and whose upper-to-lower ratio is everywhere below $\sqrt{2/(e\log 2)} < 1.031$. However, Putinar and Tsikalas explicitly note that the optimal constant for $0 < \alpha < \pi/4$ remains unknown (and no single auxiliary reproducing-kernel Hilbert space in their single-space moment-map framework can improve below $\sqrt{4 - 8\alpha/\pi}$, Proposition 5.14).
- **Wide lenses ($\pi/4 < \alpha < \pi/2$):** Putinar and Tsikalas (`arXiv:2611.01503v2`, Theorem C) proved $C_{\mathrm{cb}}(\alpha) \le \sqrt{2}$, improving Crouzeix's unbounded-sector bound $K_{25}(\alpha) = 1 - \alpha/\pi + \sqrt{2 - 4\alpha/\pi + \alpha^2/\pi^2}$ (`arXiv:2509.19792v1`) for $\alpha < \alpha_* = \pi(5 - 3\sqrt{2})/2$. Combining with Crouzeix's exact $2 \times 2$ sector constant $C_2(\alpha) \ge L(\alpha) := \pi\sin\alpha/(2\alpha)$ (`Integral Equations Operator Theory` 48(4):461–477, 2004), Putinar and Tsikalas summarize the remaining open range as
  $$\max\left\{C_2(\alpha),\, \frac{\pi\sin\alpha}{2\alpha}\right\} \le C(\alpha) \le C_{\mathrm{cb}}(\alpha) \le \min\left\{\sqrt{2},\, 1 - \frac{\alpha}{\pi} + \sqrt{2 - \frac{4\alpha}{\pi} + \frac{\alpha^2}{\pi^2}}\right\}.$$
  As $\varepsilon = \pi/2 - \alpha \downarrow 0$, the asymptotic upper and lower slopes $L(\alpha) = 1 + 2\varepsilon/\pi + O(\varepsilon^2)$ and $K_{25}(\alpha) = 1 + 4\varepsilon/\pi + O(\varepsilon^2)$ still differ by a factor of two (Zeng `arXiv:2609.25027v1`, Section 9).
- **Exact square-zero operator law and right-angle model families:** Using Beckermann and Crouzeix's Möbius equivalence (`Arch. Math.` 86(4):352–355, 2006), Zeng (`arXiv:2609.25027v1`, Theorem 1.1 and Corollary 1.2) proved that the sharp constant over all affine square-zero operators $B = \lambda I + N$ ($N^2 = 0$, $W(B) \subset \mathcal{S}_\alpha$) on arbitrary Hilbert spaces is $C_{\mathrm{sq0}}(\alpha) = \frac{\pi\sin\alpha}{2\alpha}$, attained on $\mathbb{C}^2$ by $A_\alpha = \sin\alpha \begin{pmatrix}0 & 1 \\ 0 & 0\end{pmatrix}$. In the strip limit $\alpha \to 0$, $C(\mathcal{S}_0, 2) = 1.5876598\ldots > \pi/2 = L(0)$, showing that two distinct eigenvalues outperform single-eigenvalue square-zero models even in dimension two. Prior to `arXiv:2611.01503v2`, Zeng also proved the right-angle $\sqrt{2}$ bound on arbitrary Hilbert spaces for the palindromic quadratic family $(T^4 - uT^2 + I)(T^4 + uT^2 + I)^{-1}$, the post-automorphism disk $|c| \le 19/20$, the imaginary diameter, boundary-reaching phase arcs missing $9.17^\circ$, symmetric three-node admissible-kernel cones, and the central square norm bound $\|w^2\| \le \kappa_0 := \frac{276889}{127200} - \frac{6103\sqrt{2}}{10600} = 1.362560\ldots < \sqrt{2}$ (via Ando's dilation theorem).
- **Relation to Crouzeix's conjecture:** Unlike uniform Crouzeix-type results asserting $K(\Omega) \le 2$ across all convex domains (`arXiv:2608.03841v2`; OpenAI Sept 2026 manuscripts; Putinar–Tsikalas `arXiv:2611.01503v2` Theorem B proving complete bound $2$ for every two-disk intersection), the fixed-lens problem asks for the exact angle-dependent curve $\alpha \mapsto C(\alpha)$, where $C(\alpha) < 2$ for every $\alpha \in (0, \pi/2)$.

In the primary source ([arXiv:2609.25027](https://arxiv.org/abs/2609.25027)), the authors state verbatim: "We also obtain a strict central bound $|w^2|\leq\kappa_0<\sqrt2$, a two-small-zero extension, an exact two-moment criterion for the remaining boundary layer, and a verified angle-dependent envelope."

## Sources

- Zijian Zeng, "Fixed Convex-Lens Spectral Constants: Möbius Reduction, Sharp Model Theorems, and Angle-Dependent Bounds", `arXiv:2609.25027v1` [math.SP], Aug 18, 2026, https://arxiv.org/abs/2609.25027
- Mihai Putinar and Georgios Tsikalas, "A general framework for universal bounds on the analytic functional calculus", `arXiv:2611.01503v2` [math.FA], Nov 9, 2026, https://arxiv.org/abs/2611.01503
- Bernhard Beckermann and Michel Crouzeix, "A lenticular version of a von Neumann inequality", *Archiv der Mathematik* **86**(4):352–355, 2006, https://doi.org/10.1007/s00013-005-1533-5
- Michel Crouzeix, "Bounds for analytical functions of matrices", *Integral Equations and Operator Theory* **48**(4):461–477, 2004
- Michel Crouzeix, "Some constants related to numerical ranges", *SIAM Journal on Matrix Analysis and Applications* **37**(1):420–442, 2016
- Michel Crouzeix, "Numerical ranges and spectral sets: the unbounded case", `arXiv:2509.19792v1` [math.FA], Sep 24, 2025, https://arxiv.org/abs/2509.19792

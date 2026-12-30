# Exact Closed Form for the Three-Variable Mahler Measure $n_4(81)$

## Question

For a nonzero Laurent polynomial $Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$, the logarithmic Mahler measure is
$$\mathrm{m}(Q) := \int_{\mathbb{T}^3} \log|Q(x, y, z)| \, \frac{\mathrm{d}x}{2\pi\mathrm{i}x} \frac{\mathrm{d}y}{2\pi\mathrm{i}y} \frac{\mathrm{d}z}{2\pi\mathrm{i}z}, \qquad \mathbb{T} = \{|w| = 1\},$$
and Samart's $n_4$-family of three-variable Mahler measures is defined by
$$n_4(s) := 4\,\mathrm{m}(x^4 + y^4 + z^4 + 1 + s^{1/4} x y z),$$
which is independent of the choice of fourth root $s^{1/4}$. Let $g_7(\tau) = \eta(\tau)^3 \eta(7\tau)^3 \in S_3(\Gamma_0(7), \chi_{-7})$ denote the unique normalized weight-$3$ CM newform of level $7$ (with $\eta$ the Dedekind eta function), and set $M_7 := L'(g_7, 0)$.

Samart (`arXiv:1303.6376`, Table 6) conjectured that $n_4(81) = 40 M_7$. In August 2026, Huimin Zheng (`arXiv:2608.02265v1`) proved rigorously that the attached Eisenstein–Kronecker series at the CM point $\tau_2 = (7 + \sqrt{-7})/4$ (where $s_4(\tau_2) = 81$) equals $\mathrm{EK}_4(\tau_2) = 40 M_7$, but identified two structural obstructions preventing $\mathrm{EK}_4(\tau_2)$ from equaling $n_4(81)$ and numerically refuted Samart's literal identity via $20$-digit direct torus integration:
$$n_4(81) - 40 M_7 = +0.0586706795972872\ldots$$
(with numerical value $n_4(81) = 4.1655349907533676508(5)$ reported in `arXiv:2609.26120v1`, well separated from $40 M_7 = 4.10686431115608\ldots$).

What is the true closed-form evaluation (for example, in terms of special values or derivatives of modular and Dirichlet $L$-functions, polylogarithms, or Beilinson–Deninger regulators) of the three-variable Mahler measure
$$n_4(81) = 4\,\mathrm{m}(x^4 + y^4 + z^4 + 1 + 3xyz)?$$

As stated by Zheng in `arXiv:2608.02265v1` (Abstract; see also Section 7): "A $20$-digit direct torus integration then decides the conjecture numerically: $n_4(81)-40M_7=+0.0586706795972872\ldots$, five orders of magnitude above the integration error floor, so the identity as literally stated is refuted; a closed form for the true value $n_4(81)$ remains open and appears to require regulator/monodromy machinery."

Imported prose-only: Mathlib `v4.36.0` lacks multivariate logarithmic Mahler measure infrastructure over singular $K3$ hypersurfaces, Dedekind eta quotients, weight-$3$ CM newform $L$-derivatives $L'(g_7, 0)$, and Beilinson–Deninger regulator pairings.

## Known

- **Samart's Table 6 conjectures**: Detchat Samart (*Canad. J. Math.* 67(2), 2015, 424–449; `arXiv:1303.6376`, Table 6) formulated $29$ conjectural identities expressing $n_4(s)$ at CM parameters as rational linear combinations of derivatives of weight-$3$ CM newform $L$-functions and Dirichlet $L$-functions, including $n_4(81) = 40 M_7$ at $s^{1/4} = 3$.
- **Modified holomorphic Mahler measure**: Fei proved the $s = 81$ identity only for the real part $\operatorname{Re} \widetilde{\mathrm{m}}$ of the holomorphic (modified) Mahler measure, explicitly marking row $c = 81$ as an interior entry where $\operatorname{Re} \widetilde{\mathrm{m}}$ is not guaranteed to equal the genuine Mahler measure $\mathrm{m}$.
- **Exact L-value evaluation, structural obstructions, and numerical refutation**: Zheng (`arXiv:2608.02265v1`, August 2026) proved rigorously that $\mathrm{EK}_4(\tau_2) = 40 M_7$ via CM lattice sums over $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ and $(\bar{\varpi})$ with exact cancellation of parasitic $\zeta_K(2)$ terms, and proved two obstructions blocking continuation: (i) the critical image of the $n_4$-family is the two-dimensional astroid disc $\{|\operatorname{Re} c|^{2/3} + |\operatorname{Im} c|^{2/3} \le 4^{2/3}\}$ containing $c = 3$ in its interior, and (ii) Samart's $U$-series leaves the geometric sheet of $\widetilde{\mathrm{m}}$ everywhere below $\operatorname{Im} \tau = 1/\sqrt{2}$ ($\operatorname{Im} \tau_2 = \sqrt{7}/4 < 1/\sqrt{2}$). Direct $20$-digit torus integration (error $\le 2 \times 10^{-20}$) yielded $n_4(81) - 40 M_7 = +0.0586706795972872\ldots$.
- **Status through late 2026**: In a September 2026 sequel (`arXiv:2609.26120v1`, Section 10), Zheng proved $12$ additional Table-6 identities (bringing $23$ of $29$ entries to proved status, with $5$ blocked and $s = 81$ refuted with $n_4(81) = 4.1655349907533676508(5)$). Menđušić (`arXiv:2611.26076v1`, November 2026) proved formulas for $n_4(s_4(\tau_d))$ at fundamental discriminants $-d$ with $d > 3$, $d \equiv 3 \pmod 8$ (where $\operatorname{Im}\tau_d \ge \sqrt{11}/2 > 1/\sqrt{2}$), leaving both a rigorous analytic proof of $n_4(81) \neq 40 M_7$ and a closed form for $n_4(81)$ open.

In the primary source ([arXiv:2608.02265](https://arxiv.org/abs/2608.02265)), the authors state verbatim: "The conjecture is the cleanest of Samart's open interior-point entries (discriminant $-7$, class number $1$, a single $L$-value), and it was dropped as a theorem target in the companion paper, where the two $n_2$-family conjectures were proved."

## Sources

- Huimin Zheng, "Samart's conjecture $n_4(81)=40M_7$: the exact CM evaluation and the two obstructions. A status report", [`arXiv:2608.02265v1`](https://arxiv.org/abs/2608.02265) (August 2026; Abstract, Sections 1, 3–6, and Section 7).
- Detchat Samart, "Mahler measures as linear combinations of $L$-values of multiple modular forms", [`arXiv:1303.6376`](https://arxiv.org/abs/1303.6376) (*Canad. J. Math.* 67(2), 2015, 424–449; Table 6).
- Huimin Zheng, "A certified continuation machine for Mahler measure identities at CM points, with twelve new proofs of conjectures of Samart", [`arXiv:2609.26120v1`](https://arxiv.org/abs/2609.26120) (September 2026; Section 10).

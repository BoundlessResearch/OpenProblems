# Parity-Collision Characterization of Uniform Average Mixing for Quantum Walks on Paths

## Question

For an integer $q \ge 3$, consider the continuous-time quantum walk $U(t) = e^{itA}$ on the path graph $P_{q-1}$ on $n = q - 1$ vertices with adjacency matrix $A$, eigenvalues $\theta_r = 2\cos(r\pi/q)$, and mixing matrix $M(t) = U(t) \circ \overline{U(t)}$ ($M(t)_{kl} = |U(t)_{kl}|^2$). Say that $P_{q-1}$ has *uniform average mixing* (UAM) if there exists a Borel probability measure $\mu$ on $\mathbb{R}$ such that
$$\widehat{M}[\mu] = \int_{\mathbb{R}} M(t)\,d\mu(t) = \frac{1}{q-1} J,$$
where $J$ is the $(q-1)\times(q-1)$ all-ones matrix. Say that a *parity collision* occurs at modulus $q$ if two ordered pairs $(r_1, s_1)$ and $(r_2, s_2)$ with $1 \le r_i < s_i \le q - 1$ share the same Bohr frequency $\theta_{r_1} - \theta_{s_1} = \theta_{r_2} - \theta_{s_2}$ while $s_1 - r_1$ and $s_2 - r_2$ have opposite parities.

Does the path $P_{q-1}$ have uniform average mixing for every $q \ge 3$ if and only if no parity collision occurs among its Bohr frequencies?

## Known

Baptista, Coutinho, and Marques (2024) showed that averaging against a suitable time probability measure $\mu$ achieves uniform mixing on $P_3$ and $P_4$. In 2026, Musung Kang (`arXiv:2607.25490v1`, `arXiv:2609.14463v1`) proved that parity collisions force incompatible target coherences and obstruct UAM whenever $6 \mid q$ ($q \ge 12$), $15 \mid q$, or $21 \mid q$, while establishing UAM when $q$ is a prime, twice a prime, or a power of two. Meanwhile, parallel work on strongly regular graphs (`arXiv:2610.10017v1`, Oct 2026) characterizes UAM in the integral-spectrum strongly regular setting but leaves paths open.

In *Uniform average mixing on paths: the first unresolved cases and a computer-assisted classification* (`arXiv:2612.12347v1`, Dec 2026), Shourya Viren resolves the smallest open case $P_8$ ($q = 9$, where the one-parameter phase-ramp method breaks down) via an explicit 17-atom rational certificate and extends certified UAM to sixteen further moduli up to $q = 64$, classifying all paths $P_n$ for $2 \le n \le 63$ ($15 \nmid q$, $21 \nmid q$, and not $6 \mid q$ with $q \ge 12$). Whether parity collisions are the sole obstruction for all $q \ge 3$ (**Conjecture 1.5**, Section 1.3 of `arXiv:2612.12347v1`) remains open in general.

From the abstract of arXiv:2612.12347: "Finally, we identify a limitation of the one-parameter phase-ramp construction at $q=9$ and formulate the conjecture that parity collisions are the only obstruction for paths of arbitrary size."

## Lean statement

Formalized constructively in [`AS1580.lean`](../../Boundless/Problems/Curated/AS1580.lean) under [`AI4S.AS1580.AS1580_uam_parity_collision_conjecture`](../../Boundless/Problems/Curated/AS1580.lean#L94-L95) (with line 2 updated to `Mathlib.Analysis.Complex.Exponential` for Mathlib `v4.36.0` compatibility). Spectral data and quantum-walk probabilities are given constructively via [`pathEigenvalue`](../../Boundless/Problems/Curated/AS1580.lean#L53-L54), [`pathEigenvector`](../../Boundless/Problems/Curated/AS1580.lean#L57-L59), [`pathSpectralProj`](../../Boundless/Problems/Curated/AS1580.lean#L62-L63), [`pathWalkAmp`](../../Boundless/Problems/Curated/AS1580.lean#L67-L69), and [`pathMixingProb`](../../Boundless/Problems/Curated/AS1580.lean#L72-L73), while [`HasUniformAverageMixing`](../../Boundless/Problems/Curated/AS1580.lean#L77-L80) integrates against Borel probability measures and [`HasParityCollision`](../../Boundless/Problems/Curated/AS1580.lean#L86-L90) encodes Definition 3.1. Five proved sanity theorems verify non-negativity ([`pathMixingProb_nonneg`](../../Boundless/Problems/Curated/AS1580.lean#L98-L100)), time-reversal symmetry ([`pathMixingProb_even`](../../Boundless/Problems/Curated/AS1580.lean#L103-L114)), strict anti-monotonicity of path eigenvalues ([`pathEigenvalue_strictAnti`](../../Boundless/Problems/Curated/AS1580.lean#L118-L141)), absence of parity collisions at $q = 3$ ([`not_hasParityCollision_3`](../../Boundless/Problems/Curated/AS1580.lean#L144-L148)), and Example 3.2 at $q = 12$ ([`hasParityCollision_12`](../../Boundless/Problems/Curated/AS1580.lean#L153-L168)).

## Sources

- [Uniform average mixing on paths: the first unresolved cases and a computer-assisted classification (Shourya Viren, 2026, arXiv:2612.12347v1)](https://arxiv.org/abs/2612.12347)
- [Arithmetic of Bohr Frequencies Governs Uniform Mixing in Randomly Timed Quantum Spin Chains (Musung Kang, 2026, arXiv:2609.14463v1)](https://arxiv.org/abs/2609.14463)
- [An Exact Obstruction to Uniform Average Mixing on P_{11} (Musung Kang, 2026, arXiv:2607.25490v1)](https://arxiv.org/abs/2607.25490)

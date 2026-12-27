# The C^p'-Regularity Conjecture for the Degenerate p-Poisson Equation in Dimensions n >= 3

## Question

Let $n \ge 3$, $p > 2$, and let $\Omega \subseteq \mathbb{R}^n$ be an open set. Suppose $u \in W^{1,p}_{\mathrm{loc}}(\Omega)$ is a weak solution to the degenerate $p$-Poisson equation
$$-\operatorname{div}\bigl(|Du|^{p-2} Du\bigr) = f \qquad \text{in } \Omega,$$
with locally bounded right-hand side $f \in L^\infty_{\mathrm{loc}}(\Omega)$. Does $u$ necessarily belong to $C^{p'}_{\mathrm{loc}}(\Omega) = C^{1, \frac{1}{p-1}}_{\mathrm{loc}}(\Omega)$, i.e., is $Du$ locally $\frac{1}{p-1}$-Hölder continuous on every compact subset $K \subset \Omega$?

## Known

By the classical regularity theory of Ural'tseva, Uhlenbeck, Evans, DiBenedetto, Lewis, and Tolksdorf, every $W^{1,p}_{\mathrm{loc}}(\Omega)$ weak solution of $-\operatorname{div}(|Du|^{p-2} Du) = f$ with $f \in L^\infty_{\mathrm{loc}}(\Omega)$ and $p > 2$ belongs to $C^{1,\eta}_{\mathrm{loc}}(\Omega)$ for some $\eta(n, p) \in (0, 1)$. The radial benchmark profile $|x|^{p'}$ with $p' = p / (p - 1)$ has constant $p$-Laplacian $n(p')^{p-1}$ and gradient norm $p'|x|^{1/(p-1)}$, showing that $1 / (p - 1)$ is the sharpest possible universal Hölder exponent.

The $C^{p'}$-regularity conjecture is settled for $n = 2$ (Araújo, Teixeira, and Urbano 2017; arXiv:1901.03827), for $2 < p < 2 + \varepsilon_n$ (Lee and Lee 2026), for $p \ge p_0(n)$ (Ma, Wang, and Zhu 2026), and for axially symmetric solutions (Oh, *The $C^{p'}$-regularity conjecture under axial symmetry*, arXiv:2612.09332v1, Dec 2026). In Section 1 of arXiv:2612.09332v1, Oh notes that the full conjecture remains open in dimensions $n \ge 3$ for general weak solutions and intermediate exponents $p > 2$: *"Thus the regularity $C^{p'}=C^{1,\frac{1}{p-1}}$ is the best that can hold for all solutions, and the $C^{p'}$-regularity conjecture asserts that it does hold: every weak solution $u\in W^{1,p}_{\operatorname{loc}}(\Omega)$ of (1.1) with $f\in L^{\infty}_{\operatorname{loc}}(\Omega)$ belongs to $C^{1,\frac{1}{p-1}}_{\operatorname{loc}}(\Omega)$."*

## Lean statement

Formalized constructively in `AS1577.lean` as `AS1577.AS1577_cp_prime_regularity_conjecture`. Uses the classical $C^1_{\mathrm{loc}}(\Omega)$ regularity theorem to define `IsWeakSolutionPPoisson` cleanly on `ContDiffOn ℝ 1 u Ω` with Riesz-dual Euclidean gradient `gradVec u x`, locally bounded measurable forcing `IsLocallyBoundedOn f Ω`, and local $C^{1, 1/(p-1)}$ regularity `IsLocallyC1HolderOn` on compact subsets `K ⊆ Ω`, together with four proved sanity theorems (`holder_exponent_bounds`, `gradVec_const`, `const_satisfies_pPoisson_and_C1Holder`, `sharpness_of_holder_exponent`).

## Sources

- [The C^p'-regularity conjecture under axial symmetry (Oh, 2026)](https://arxiv.org/abs/2612.09332)
- [A proof of the C^p'-regularity conjecture in the plane (Araujo, Teixeira, and Urbano, 2019)](https://arxiv.org/abs/1901.03827)

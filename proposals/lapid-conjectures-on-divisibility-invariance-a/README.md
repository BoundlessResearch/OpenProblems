# Lapid Conjectures on Divisibility, Invariance, and Degree of Parabolic Kazhdan-Lusztig Polynomials

## Question

Fix integers $m, n \ge 1$, let $H \simeq (S_m)^n \le S_{mn}$ be the parabolic subgroup of type $(m, \dots, m)$, and let $w \mapsto \widetilde{w}$ be the embedding $S_n \hookrightarrow N_{S_{mn}}(H)$ defined by $\widetilde{w}(mi - j) = m w(i) - j$ for $i \in \{1, \dots, n\}$ and $j \in \{0, \dots, m-1\}$. For permutations $x, w \in S_n$ with $x \le w$ in the Bruhat order, write the normalized alternating sum of ordinary Kazhdan–Lusztig polynomials of type $A$:
$$\sum_{u \in H} \operatorname{sgn}(u)\, P_{\widetilde{x}u, \widetilde{w}}(q) = q^{\binom{m}{2}(\ell(w) - \ell(x))} \widetilde{P}^{(m)}_{x, w}(q).$$

Does $\widetilde{P}^{(m)}_{x, w}$ always satisfy all four properties of Lapid's Conjecture 1.1:
1. **Polynomiality:** $\widetilde{P}^{(m)}_{x, w} \in \mathbb{Z}[q]$ (i.e., $q^{\binom{m}{2}(\ell(w)-\ell(x))}$ divides the alternating sum),
2. **Unit constant term:** $\widetilde{P}^{(m)}_{x, w}(0) = 1$,
3. **Descent invariance:** $\widetilde{P}^{(m)}_{x, w} = \widetilde{P}^{(m)}_{xs, w}$ whenever $s$ is a simple reflection of $S_n$ with $ws < w$, and
4. **Degree scaling:** $\deg \widetilde{P}^{(m)}_{x, w} = m \deg P_{x, w}$ (in particular, $\widetilde{P}^{(m)}_{x, w} = 1 \iff P_{x, w} = 1$)?

## Known

Erez Lapid (*Conjectures about certain parabolic Kazhdan–Lusztig polynomials*, *Geometric Aspects of the Trace Formula*, Simons Symposia, Springer, 2018, pp. 267–298; `arXiv:1705.06517v4`) posed Conjecture 1.1 (Section 1), verifying it for $n = 2$ (via Brenti), computationally for $mn \le 12$, and analytically for $m = 2$ when $w$ is a Coxeter element of a parabolic subgroup of $S_n$. As noted in Remark 1.2(1), the alternating sum is an instance of Deodhar's parabolic Kazhdan–Lusztig polynomials and is already known to have non-negative integer coefficients by Kashiwara–Tanisaki, Yun, Braden–Williamson, and Libedinsky–Williamson (hence the supplied batch submission's free-field non-negativity formulation was replaced cleanly by Conjecture 1.1 itself). Follow-up work (`arXiv:1809.03156`) established monomial identities in special square-irreducible cases via quantum groups, while the general conjecture remains open for arbitrary $x \le w$ and $m \ge 2$.

From the abstract of arXiv:1705.06517: "Spurred by these results and some computer calculations, we conjecture that certain alternating sums of Kazhdan--Lusztig polynomials known as parabolic Kazhdan--Lusztig polynomials satisfy properties analogous to those of the ordinary ones."

## Lean statement

Formalized constructively from scratch over symmetric groups `Equiv.Perm (Fin n)` and `Polynomial ℤ` in [`FM564.lean`](../../Boundless/Problems/Curated/FM564.lean) as [`DriveCurated.Batch184.FM564.LapidParabolicKLConjecture`](../../Boundless/Problems/Curated/FM564.lean). Uses the Ehresmann tableau criterion `bruhatLe`, inversion length `coxLen`, well-founded Kazhdan–Lusztig recurrence `klPoly`, block embedding `liftPerm`, parabolic subgroup `InBlockParabolic`, alternating sum `lapidAlternatingSum`, and shift-normalized `tildeParabolicKL`, with proved sanity theorems (`bruhatLe_refl`, `coxLen_one`, `inBlockParabolic_one`, and `klPoly_one_one`).

## Sources

- [Conjectures about certain parabolic Kazhdan–Lusztig polynomials (Lapid, 2017/2018)](https://arxiv.org/abs/1705.06517)
- [An identity of parabolic Kazhdan–Lusztig polynomials arising from square-irreducible modules (2018)](https://arxiv.org/abs/1809.03156)

# Motzkin-Schmidt Strip Conjecture on Sublinear Three-Point Strip Width in the Unit Square

## Question

For $n \ge 3$, let $\Phi(n)$ be the supremum, over all $n$-point sets $P \subset [0, 1]^2$ in the unit square, of the minimum width $w$ of a parallel strip $\{p \in \mathbb{R}^2 : t \le \langle u, p \rangle \le t + w\}$ (with $\|u\|_2 = 1$) that contains at least three distinct points of $P$.

Is it true that for every $\varepsilon > 0$ and all sufficiently large $n$, every $n$-point set in $[0, 1]^2$ contains three distinct points in a parallel strip of width at most $\varepsilon / n$ — equivalently, does $\lim_{n \to \infty} n \, \Phi(n) = 0$?

## Known

A trivial vertical-strip pigeonhole argument yields $\Phi(n) \le 2/(n-1)$. In *On the Motzkin-Schmidt strip problem* (arXiv:2612.09811v1, Dec 2026), Bhowmick and Gottwald state this classical problem in Section 1 (Conjecture 1): *"For every $\varepsilon > 0$ and all sufficiently large $n$, every set of $n$ points in the unit square has three points in a strip of width at most $\varepsilon / n$."* They prove an improved upper bound $\limsup_{n \to \infty} n\,\Phi(n) \le 3/4$ (Theorem 1.2) and a lower bound $\Phi(n) \ge 10^{-13} n^{-194/103}$ for all $n \ge 3$ (Theorem 1.1), while the gap between $n^{-194/103}$ and $o(1/n)$ remains open.

## Lean statement

Formalized in `Statement.lean` as `AI4S.Batch206.AS1570.MotzkinSchmidtStripConjecture`, defining `InUnitSquare`, `IsUnitVector`, `InStrip`, and `HasThreePointsInStrip`, with three proved sanity lemmas (`hasThreePointsInStrip_mono`, `unitSquare_three_points_strip_width_one`, `three_horizontal_points_zero_width`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [On the Motzkin-Schmidt strip problem (Bhowmick and Gottwald, 2026)](https://arxiv.org/abs/2612.09811)

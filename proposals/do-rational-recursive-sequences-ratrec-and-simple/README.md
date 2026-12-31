# Do Rational Recursive Sequences (ratrec) and Simple Rational Recursive Sequences (simple ratrec) Coincide?

## Question

A sequence $u : \mathbb{N} \to \mathbb{Q}$ is *rational recursive* (`ratrec`) if there exist $m \ge 1$, auxiliary sequences $u^{(1)}, \dots, u^{(m)} : \mathbb{N} \to \mathbb{Q}$ with $u^{(1)} = u$, and rational functions $P_1, \dots, P_m \in \mathbb{Q}(x_1, \dots, x_m)$ such that for every $n \in \mathbb{N}$, all right-hand sides are well-defined (no denominator evaluates to $0$) and
$$u^{(i)}_{n+1} = P_i(u^{(1)}_n, \dots, u^{(m)}_n) \qquad (1 \le i \le m).$$
A sequence $u : \mathbb{N} \to \mathbb{Q}$ is *simple rational recursive* (`simple ratrec`) if there exist depth $k \ge 1$ and a single rational function $R \in \mathbb{Q}(y_0, \dots, y_{k-1})$ such that for every $n \in \mathbb{N}$, $R(u_n, \dots, u_{n+k-1})$ is well-defined and
$$u_{n+k} = R(u_n, u_{n+1}, \dots, u_{n+k-1}).$$

Every `simple ratrec` sequence of depth $k$ is trivially `ratrec` of dimension $k$. Does the converse hold, i.e., do the classes `ratrec` and `simple ratrec` coincide over $\mathbb{Q}$?

> "We conjecture that the classes ratrec and simple ratrec coincide."
> "Conjecture 1. The class of rational recursive sequences coincides with the class of simple rational recursive sequences."
> — Lorenzo Clemente, Maria Donten-Bury, Filip Mazowiecki, and Michał Pilipczuk, *On Rational Recursive Sequences* (`arXiv:2210.01635v1`, Abstract & Section 1).

The formalization in [SE974.lean](../../Boundless/Problems/Curated/SE974.lean) defines exact rational numbers [`ExactRat`](../../Boundless/Problems/Curated/SE974.lean#L28), multivariate polynomials [`RatPoly`](../../Boundless/Problems/Curated/SE974.lean#L54), division-free rational function evaluation [`RatFunc.EvalRel`](../../Boundless/Problems/Curated/SE974.lean#L75), the classes [`IsRatRec`](../../Boundless/Problems/Curated/SE974.lean#L82) and [`IsSimpleRatRec`](../../Boundless/Problems/Curated/SE974.lean#L90), and the conjecture [`RatRecEqualsSimpleRatRec`](../../Boundless/Problems/Curated/SE974.lean#L98), with sanity proof [`sanity_const_one_ratrec_and_simple`](../../Boundless/Problems/Curated/SE974.lean#L103).

## Known

From the source abstract (arXiv:2210.01635):

> "We study the class of rational recursive sequences (ratrec) over the rational numbers."


- `ratrec` strictly generalizes both polynomial recursive sequences (`polyrec`, equivalent to unary polynomial automata) and holonomic / P-recursive sequences (e.g., $n!$ and Catalan numbers $C_n$ are `ratrec` but not `polyrec`). Unlike rational updates, mutual polynomial recursion (`polyrec`) strictly exceeds simple polynomial recursion (`simple polyrec`).
- Clemente, Donten-Bury, Mazowiecki, and Pilipczuk (`arXiv:2210.01635v1`, STACS 2023) proved the symbolic variant of Conjecture 1 over the rational function field $\mathbb{Q}(x_1, \dots, x_m)$ where initial values are formal indeterminates, and noted that an effective proof of Conjecture 1 would improve the current Ackermannian upper bound for `polyrec` zeroness and equivalence.
- Teguia Tabuguia and Worrell (`arXiv:2404.19136v2`, Jun 2024) proved that Conjecture 1 holds for all holonomic (P-recursive) sequences (showing every holonomic sequence of order $\ell$ and degree $d$ is `simple ratrec` of order at most $\ell + d$), while the general `ratrec = simple ratrec` conjecture over $\mathbb{Q}$ remains open.

## Sources

- Lorenzo Clemente, Maria Donten-Bury, Filip Mazowiecki, and Michał Pilipczuk, *On Rational Recursive Sequences*, `arXiv:2210.01635v1` [cs.FL], 04 Oct 2022 (STACS 2023, LIPIcs 254, 23:1–23:18), https://arxiv.org/abs/2210.01635.
- Bertrand Teguia Tabuguia and James Worrell, *On Rational Recursion for Holonomic Sequences*, `arXiv:2404.19136v2` [cs.SC], 15 Jun 2024, https://arxiv.org/abs/2404.19136.

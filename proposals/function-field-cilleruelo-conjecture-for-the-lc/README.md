# Function-Field Cilleruelo Conjecture for the LCM of Polynomial Values

## Question

Let $\mathbb{F}_q$ be a finite field of order $q$, and let $f \in \mathbb{F}_q[T][X]$ be a fixed irreducible polynomial of $X$-degree $d = \deg_X f \ge 2$. For each integer $n \ge 1$, let $M_n = \{Q \in \mathbb{F}_q[T] : Q \text{ monic},\; \deg Q = n\}$ and define the polynomial least common multiple
$$L_f(n) := \operatorname{lcm}\{f(Q) : Q \in M_n\} \in \mathbb{F}_q[T].$$
Let $V_f := \{g \in \mathbb{F}_q[T] : f(X + g) = f(X)\}$ be the finite $\mathbb{F}_p$-subspace of additive translation symmetries of $f$, and set $c_f := 1 / |V_f|$ (typically $c_f = 1$).

Does $\deg L_f(n)$ satisfy the asymptotic formula
$$\deg L_f(n) \sim c_f (d - 1) n q^n \qquad (n \to \infty)?$$

> "We state an analog of Cilleruelo's conjecture in this setting: denoting by $L_f(n) := \operatorname{lcm}(f(Q) : Q \in \mathbb{F}_q[T] \text{ monic},\; \deg Q = n)$ we conjecture that $\deg L_f(n) \sim c_f (d - 1) n q^n$, $n \to \infty$ ($c_f$ is an explicit constant dependent only on $f$, typically $c_f = 1$)."
> — Alexei Entin and Sean Landsberg, *The Least Common Multiple of Polynomial Values over Function Fields* (`arXiv:2310.04164v4`, Abstract & Section 1.1 Conjecture 1.1).

The formalization in [FM584.lean](../../Boundless/Problems/Curated/FM584.lean) constructs the finite set $M_n$ via [`mkMonic`](../../Boundless/Problems/Curated/FM584.lean#L43) and [`monicPolys`](../../Boundless/Problems/Curated/FM584.lean#L47), characterizes the unique monic LCM via [`IsPolyLcm`](../../Boundless/Problems/Curated/FM584.lean#L53), defines $V_f$ via [`invariantShifts`](../../Boundless/Problems/Curated/FM584.lean#L61), and states the conjecture as [`FunctionFieldCillerueloConjecture`](../../Boundless/Problems/Curated/FM584.lean#L70), along with sanity proofs [`mkMonic_natDegree`](../../Boundless/Problems/Curated/FM584.lean#L107), [`mkMonic_monic`](../../Boundless/Problems/Curated/FM584.lean#L121), [`monicPolys_card`](../../Boundless/Problems/Curated/FM584.lean#L127), [`isPolyLcm_unique`](../../Boundless/Problems/Curated/FM584.lean#L139), and [`zero_mem_invariantShifts`](../../Boundless/Problems/Curated/FM584.lean#L145).

## Known

From the source abstract (arXiv:2310.04164):

> "Cilleruelo conjectured that for an irreducible polynomial $f \in \mathbb{Z}[X]$ of degree $d \geq 2$ one has $$\log\left[\mathrm{lcm}(f(1),f(2),\ldots f(N))\right]\sim(d-1)N\log N$$ as $N \to \infty$."


- Over the integers, Cilleruelo's conjecture (catalogued separately as `MATH-NT-NUM-0102`) asserts $\log \operatorname{lcm}(f(1), \dots, f(N)) \sim (d - 1) N \log N$ for every irreducible $f \in \mathbb{Z}[X]$ of degree $d \ge 2$; Cilleruelo proved $d = 2$, while every $d \ge 3$ remains open.
- Over $\mathbb{F}_q[T]$, Entin and Landsberg (`arXiv:2310.04164v4`, *Acta Arithmetica* 217, 2025) prove the matching upper bound $\deg L_f(n) \lesssim c_f (d - 1) n q^n$ (Theorem 1.3), lower bounds of the right order $\deg L_f(n) \gtrsim \frac{d-1}{d} n q^n$ (and $\gtrsim n q^n$ when $p \nmid d$ or $f_d \nmid f_{d-1}$, Theorem 1.4), and $\deg \operatorname{rad}(L_f(n)) \sim \deg L_f(n)$ (Theorem 1.5).
- They also establish Conjecture 1.1 for all "special" polynomials—those for which $f(X) - f(Y)$ splits into linear factors in $\mathbb{F}_q[T][X, Y]$, including all quadratic polynomials and additive/power families such as $X^p - T$ (Theorems 1.8 and 1.10)—leaving Conjecture 1.1 open for general non-special irreducible polynomials of degree $d \ge 3$.

## Sources

- Alexei Entin and Sean Landsberg, *The Least Common Multiple of Polynomial Values over Function Fields*, *Acta Arithmetica* 217 (2025), `arXiv:2310.04164v4` [math.NT], 04 Jan 2025, https://arxiv.org/abs/2310.04164.

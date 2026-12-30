# Does Every Non-Constant Natural Function Take a Composite Value? (The Supernatural Primes Conjecture)

## Question

Let $\mathbb{I} = \{1, 2, 3, \dots\}$ denote the positive integers and $\mathbb{P} \subset \mathbb{I}$ the set of prime numbers. A *natural function* $f : \mathbb{I} \to \mathbb{I}$ is a map built from the variable $n \mapsto n$ and positive integer constants $a \in \mathbb{I}$ using finitely many pointwise additions $g + h$, multiplications $g \cdot h$, and exponentiations $g^h$ (for instance $n^2 + 1$, $2^{2^n} + 1$, or $n^{n^n} + 7$). Every natural function is either constant or strictly increasing.

Does every non-constant natural function take at least one composite (non-prime) value at some positive integer $n \in \mathbb{I}$? That is, is $f(\mathbb{I}) \not\subset \mathbb{P}$ for every non-constant natural function $f$?

> "Problem 1 (Supernatural primes conjecture). Prove that every rigid natural function takes a composite value. Problem 1 is the open problem of this paper. The author has tried to prove it for thirteen years without success, and runs of reasoning agents based on Fable 5.2 did not succeed either."
> — Arnaud Mayeux, *Can a natural function take only prime values? The supernatural primes conjecture* (`arXiv:2608.08643v2`, Section 1, Dec 2026).

The formalization in [SE981.lean](../../Boundless/Problems/Curated/SE981.lean) defines natural-function syntax trees [`NatExpr`](../../Boundless/Problems/Curated/SE981.lean#L23), their positive-integer evaluation [`NatExpr.eval`](../../Boundless/Problems/Curated/SE981.lean#L32) (and positivity proof [`NatExpr.eval_pos`](../../Boundless/Problems/Curated/SE981.lean#L40)), non-constancy [`IsNonConstantNatExpr`](../../Boundless/Problems/Curated/SE981.lean#L49), the main conjecture [`SupernaturalPrimesConjecture`](../../Boundless/Problems/Curated/SE981.lean#L56), and a concrete composite witness [`sanity_eulerPolyExpr`](../../Boundless/Problems/Curated/SE981.lean#L65) on $n^2 + n + 41$ at $n = 41$.

## Known

- Mayeux (2025, `arXiv:2608.08643v2` Dec 2026) showed that $f(\mathbb{I}) \not\subset \mathbb{P}$ is equivalent to every *rigid* natural function taking a composite value (where $f$ is rigid if every prime divides $f(n)$ for only finitely many $n$), and implies that infinitely many Fermat numbers $F_n = 2^{2^n} + 1$ are composite.
- Non-rigidity always manifests early ($f(n)$ has a prime divisor $p \le 2^{n+1}$), and no natural function of exponential/arithmetic depth at most $1$ is rigid, settling the conjecture in depth at most $1$.
- Higher-depth rigid families such as $2^{2^n} + 1$ or $b^{r^n} + 1$ remain unproved to take infinitely many composite values (or even one composite value across all rigid natural functions), leaving Problem 1 open.

In the primary source ([arXiv:2608.08643](https://arxiv.org/abs/2608.08643)), the authors state verbatim: "Bulgare Sci. 78 (2025)] are formalized in Lean, and the supernatural primes conjecture is stated exactly as a named open problem."

## Sources

- Arnaud Mayeux, *Can a natural function take only prime values? The supernatural primes conjecture*, `arXiv:2608.08643v2` [cs.LO], Dec 2026, https://arxiv.org/abs/2608.08643.

# Is there a polynomial iteration bound for Newton-like methods on Datalog° over p-stable semirings?

## Question

A Datalog° program over a commutative, naturally-ordered, $p$-stable semiring $(S,\oplus,\otimes,0,1)$ is a system of $n$ polynomial equations $x_i = f_i(x_1,\dots,x_n)$ ($f_i$ a semiring polynomial), whose least solution is the program's output. The Newton-like method of Esparza, Kiefer and Luttenberg iterates from $\nu^{(0)}=0$ by $\nu^{(k+1)} = \nu^{(k)} \oplus \Delta^{(k)}$, where $\Delta^{(k)}$ is the least solution of the linearized equation $\Delta_i = f_i(\nu^{(k)}) \oplus \sum_j (\partial f_i/\partial x_j)(\nu^{(k)})\,\otimes\,\Delta_j$ using the formal semiring Jacobian. Are there absolute constants $c\ge 1$, $a$, $b$ (independent of the semiring) such that for every $n$-variable system over every commutative $p$-stable semiring the Newton iteration reaches a fixpoint within $c\,(p+1)^a n^b$ iterations?

## Known

Frisk, Im, Koutris, Moseley, Ngo, Pruhs and Zhao ("Optimal Convergence of Iterative Methods for Datalog°", arXiv:2610.04062v1, "2026-10-02") prove tight bounds for *naive* fixpoint iteration over commutative $p$-stable semirings: $(2p+1)n$ iterations for linear programs (Theorem 1.1) and $(2p+2)n$ for general programs (Theorem 1.2), both $O((p+1)n)$. Their §7 Conclusion states verbatim: "beyond fixpoint iteration, bounding the runtime and number of iterations of Newton-like methods is an open problem (Esparza et al., 2010)." Newton's method for program analysis over $\omega$-continuous semirings was introduced by Esparza, Kiefer and Luttenberg ("Newtonian Program Analysis", J. ACM 57(6), "2010"), who show it never needs more iterations than naive iteration and can converge where the latter diverges, but prove no general polynomial iteration bound; each Newton step itself requires solving an inner linear least-fixpoint system. Related entry CS-E-DB-0071 asks for the *exact* threshold of the naive fixpoint iteration over the same semiring class (its $O((p+1)n)$ asymptotics are settled in the same paper); the present problem concerns the distinct, still-open Newton-like regime. arXiv (all-field and title queries) and web searches in December 2026 found no resolution.

## Sources

- [Optimal Convergence of Iterative Methods for Datalog°](https://arxiv.org/abs/2610.04062)
- [Newtonian Program Analysis (J. ACM 2010)](https://doi.org/10.1145/1857914.1857917)

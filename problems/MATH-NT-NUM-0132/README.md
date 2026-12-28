# Zhao's large sieve conjecture for $k$-th power moduli: is the large sieve constant for moduli $q^k$, $q\le Q$, at most $Q^{\varepsilon}(Q^{k+1}+N)$?

## Question

Let $k\ge2$. Is it true that for every $\varepsilon>0$ there is $C=C(k,\varepsilon)$ such that for all $Q,N\ge1$, all integers $M$ and all complex $z_n$, $$\sum_{q\le Q}\ \sum_{\substack{a\bmod q^k\\ \gcd(a,q)=1}}\Bigl|\sum_{M<n\le M+N} z_n e^{2\pi i an/q^k}\Bigr|^2\le C\,Q^{\varepsilon}\,(Q^{k+1}+N)\sum_{M<n\le M+N}|z_n|^2\,?$$

## Known

The classical large sieve gives the factor $Q^{2k}+N$ for these moduli; the conjectured factor reflects the about $Q^{k+1}$ fractions $a/q^k$ and is best possible up to $Q^{\varepsilon}$. The conjecture is due to L. Zhao (Acta Arith. 2004). The source arXiv:2612.04734v2 ("The large sieve with polynomial moduli over F_q[t]", Section 1, December 18, 2026) notes that Zhao's conjecture predicts the factor $Q^{\varepsilon}(Q^{k+1}+N)$ in place of the classical $Q^{2k}+N$, and arXiv:2611.38704 explicitly confirms the pure-power conjecture over $\mathbb{Z}$ remains open for every $k\ge2$ (arXiv:2612.04734v2 also mentions a separate manuscript deriving the integer conjecture conditionally from Vojta's conjecture). The decisive case is $N=Q^{k+1}$. For squares, Baier and Zhao (2008) exceed the conjectured bound by $Q^{1/2}$ at $N=Q^3$; Baier, Corrigan, Lynch and Zhao (arXiv:2611.38704) reduce this to $Q^{2/5}$, and show that the analogue for moduli $f(q)$ fails for every polynomial $f$ that is not a constant times a power of a linear polynomial. Other 2026 work gives partial or conditional progress for square moduli (arXiv:2605.01635; arXiv:2609.21195v5, December 17, 2026, improving the conditional exponent at $N=Q^3$ to $1/3$ under Hooley's hypothesis $R^*$), and arXiv:2612.04734v2 proves the full function-field analogue over $\mathbb F_q[t]$ for $p\nmid k$ (with the factor $Q^{\log_q k}$ coming specifically from the uniform-in-$q$ Bézout bound, Theorem 3). The version with $(QN)^{\varepsilon}$ in place of $Q^{\varepsilon}$ is equivalent. Related site entry: MATH-NT-AC-0050 (inverse large sieve).

## Sources

- [The large sieve with polynomial moduli over F_q[t]](https://arxiv.org/abs/2612.04734)
- [Clusters of Farey fractions with polynomial denominators and the large sieve (Baier, Corrigan, Lynch, Zhao)](https://arxiv.org/abs/2611.38704)

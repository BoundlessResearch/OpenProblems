# Can skew polynomials of degree $d$ over an $n$-dimensional Galois algebra be multiplied in $\tilde O(dn\min(d,n)^{\omega-2})$ operations (Caruso-Le Borgne)?

## Question

Let $\mathcal A/K$ be a $\langle\sigma\rangle$-Galois algebra of dimension $n$ (a commutative étale $K$-algebra with an automorphism $\sigma$ of order $n$ whose fixed algebra is $K$), and let $\omega_K$ be the matrix multiplication exponent over $K$. Is the arithmetic complexity over $K$ of multiplying two skew polynomials of degree at most $d$ in $\mathcal A[x;\sigma]$ (with $xa=\sigma(a)x$) equal to $\tilde O(dn\min(d,n)^{\omega_K-2})$ for all $d,n\ge1$?

## Known

The conjecture is due to Caruso and Le Borgne (ISSAC 2017), who proved it for $d\ge n$; it is stated as Conjecture 1 of Ye, Cao and Qiu (arXiv:2607.00476). Chen and Ye (arXiv:2402.04134, ISSAC 2024) proved it for split algebras $(K^n,\text{shift})$ and gave a quasi-optimal lower bound, and Ye, Cao and Qiu proved it for $\mathbb F_{q^n}/\mathbb F_q$. It remains open for general $\langle\sigma\rangle$-Galois algebras (for example cyclic extensions of infinite fields) when $d<n$. Related entry: multiplication of polynomials over finite fields (CS-F-ALGC-0029). arXiv searches in December 2026 found no further progress.

In the primary source ([arXiv:2607.00476](https://arxiv.org/abs/2607.00476)), the authors state verbatim: "In this note, we study the complexity of multiplication in skew polynomial rings over finite fields."

## Sources

- [Complexity of Low-Degree Skew Polynomial Multiplication over Finite Fields](https://arxiv.org/abs/2607.00476)
- [A quasi-optimal lower bound for skew polynomial multiplication](https://arxiv.org/abs/2402.04134)

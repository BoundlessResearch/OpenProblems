# Do all homogeneous multiaffine polynomials have the Schur–Horn property (Blekherman–Kummer–Sanyal–Shu–Sun)?

## Question

Let $p(x)=\sum_{|J|=k}c_J\prod_{i\in J}x_i$ be a homogeneous multiaffine real polynomial in $n$ variables and $P(X)=\sum_{|J|=k}c_J\det X_{J,J}$ its minor lift. Is it true that for every real symmetric $n\times n$ matrix $X$ with eigenvalue vector $\lambda$ there is a permutation $\pi$ with $P(X)\le p(\pi\lambda)$ (equivalently, $\max_{U\in O(n)}P(UXU^{\top})=\max_{\pi}p(\pi\lambda)$)?

## Known

For $k=1$ this is Schur's half of the Schur–Horn theorem. Blekherman, Kummer, Sanyal, Shu and Sun (arXiv:2112.13321, Section 7) define the Schur–Horn property, prove it for $k=n-1$ (Theorem 7.13), for $\pm e_d(x_1,\dots,x_k)$ (Proposition 7.15) and for $x_1(x_2+x_3)$ in four variables, and state Conjecture 9.10: "All homogeneous multiaffine polynomials have the Schur-Horn property," adding that computer search found no counterexample. For $k=n$ both sides equal $c\det X$. The property together with interlacing by $e_{d-1}$ implies the spectral containment property (Theorem 7.10). Zhang (arXiv:2601.10602) proves a Schur–Horn type inequality for symmetric hyperbolic polynomials, a different statement. No resolution was found in arXiv and web searches in December 2026.

## Sources

- [Linear principal minor polynomials: hyperbolic determinantal inequalities and spectral containment (Blekherman, Kummer, Sanyal, Shu, Sun)](https://arxiv.org/abs/2112.13321)

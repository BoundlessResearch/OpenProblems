# Does every quadratization of the cyclic ODE system $\dot x_i=x_{i+1}^2+\prod_j x_j^2$ need exponentially many variables in $n$ (Hemery–Fages–Soliman conjecture)?

## Question

For $n\ge1$ consider the polynomial ODE system $\dot x_i=x_{i+1}^2+\prod_{j=1}^n x_j^2$ for $i=1,\dots,n$, with $x_{n+1}=x_1$ (and $x_i(0)=1$). A quadratization is a finite set $S$ of new variables (polynomials in $x$) containing an output variable $x_i$, such that the time derivative of each element of $S$ along the system is a polynomial of total degree at most $2$ in the elements of $S$. A quadratization is monomial if all elements of $S$ are monomials. Is there $c>0$ such that, for all large $n$, every monomial quadratization of the $n$-dimensional system has at least $e^{cn}$ elements? Does the same hold for quadratizations by arbitrary polynomials?

## Known

Hemery, Fages and Soliman ("On the Complexity of Quadratization for Polynomial Differential Equations", CMSB 2020, arXiv:2007.08910, Conjecture 1) state the conjecture. It is based on their computation that the case $n=3$ needs 16 variables. They also prove that finding an optimal quadratization is NP-hard in the non-succinct representation, and they conjecture NEXP-completeness in the succinct one (their Conjecture 2). The classical construction, which uses all monomials $x^e$ with $e_i\le\deg_{x_i}p$, gives at most $\prod_i(d_i+1)$ variables (exponential in $n$ here). Kramer and Pogudin ("Discovering Polynomial and Quadratic Structure in Nonlinear Ordinary Differential Equations", arXiv:2502.10005v1, Section 3.2) write that they are "not aware of any tighter upper bounds", and that "it has been conjectured [31, Conjecture 1] that there exist systems requiring exponentially many new variables. While the conjecture is still open, it has been shown [31, Theorem 2] that the problem of finding an optimal quadratization is NP-hard". If the new variables may be Laurent monomials, the number of terms of the right-hand side suffices (arXiv:2502.10005, Theorem 3.2). arXiv searches in December 2026 found no proof or counterexample. The searches covered abstracts containing "quadratization" with "new variables", with "polynomial" and with "lower bound". A web search found nothing either.

## Sources

- [On the Complexity of Quadratization for Polynomial Differential Equations](https://arxiv.org/abs/2007.08910)
- [Discovering Polynomial and Quadratic Structure in Nonlinear Ordinary Differential Equations](https://arxiv.org/abs/2502.10005)

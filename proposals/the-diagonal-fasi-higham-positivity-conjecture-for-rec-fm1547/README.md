# The Diagonal Fasi-Higham Positivity Conjecture for Reciprocal Denominators of Odd-Order Pade Approximants to the Matrix Exponential

## Question

Determine whether every Taylor coefficient $c_{m,m,n}$ of the reciprocal $1/q_{m,m}(z)$ of the diagonal $[m/m]$ Pade denominator to the exponential function is strictly positive for all odd $m \ge 1$ and all $n \ge 0$, or construct a diagonal odd-order counterexample $(m, n)$ with $c_{m,m,n} \le 0$.

## Known

In numerical linear algebra and matrix-exponential computation, the $[k/m]$ Pade approximant to $e^z$ has denominator polynomial $q_{k,m}(z) = \sum_{j=0}^m \frac{(k+m-j)! \, m!}{(k+m)! \, j! \, (m-j)!} (-z)^j$. Fasi and Higham (SIAM J. Matrix Anal. Appl. 40, 2019, Conjecture 3.2) conjectured that all Taylor coefficients of the reciprocal $1/q_{k,m}(z) = \sum_{n=0}^{\infty} c_{k,m,n} z^n$ are strictly positive whenever $m$ is odd, a property used in rigorous backward error and norm bounds for scaling-and-squaring matrix exponential algorithms.

In `arXiv:2610.39051v1`, Scardino proves full positivity for $k = 0$, establishes eventual positivity whenever the unique positive real zero of $q_{k,m}$ is the unique zero of minimal modulus (which holds for every fixed odd $m$ and all sufficiently large $k$ via Hermite scaling), and refutes the unrestricted off-diagonal conjecture by constructing exact rational counterexamples (including infinitely many for $m = 5$ on the transient scale $n \asymp \sqrt{k+1}$). However, all counterexamples are off-diagonal ($k \neq m$), leaving the practically central diagonal case $k = m$ open.

Primary source open-problem quote: > "The counterexamples are not diagonal, and the diagonal case k=m, which is the case relevant in practice, remains open."

## Sources

- [On a positivity conjecture of Fasi and Higham for Padé approximants to the matrix exponential (arXiv:2610.39051)](https://arxiv.org/abs/2610.39051)

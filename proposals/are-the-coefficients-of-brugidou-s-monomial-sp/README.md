# Are the coefficients of Brugidou's monomial-specialization polynomials $J_\lambda(q)$ strictly positive and log-concave for every partition $\lambda$?

## Question

For a nonempty partition $\lambda \vdash n$ ($n \ge 1$) of length $r = \ell(\lambda)$, let $J_\lambda(q) \in \mathbb{Z}[q]$ be Brugidou's polynomial defined from the monomial symmetric function $m_\lambda$ under the specialization $e_k \mapsto q^{\binom{k}{2}}/k!$ via the normalization (Eq. (3.16) of `arXiv:2306.15300v7`)
$$m_\lambda = \frac{(1 - q)^{n - \ell(\lambda)}\, q^{n(\lambda)}}{(n - 1)!\, m(\lambda)!}\, J_\lambda(q),$$
where $n(\mu) = \sum_i (i - 1)\mu_i$ and $m(\mu)! = \prod_i r_i!$ with $r_i$ the multiplicity of $i$ in $\mu$. Concretely, $J_{(1)} = 1$, $J_{(n)} = J_n$ is the Mallows–Riordan tree-inversion enumerator ($J_{(1)}=1, J_{(2)}=1, J_{(3)}=2+q, J_{(4)}=6+6q+3q^2+q^3$) satisfying $J_n = (n-1)\sum_{\mu \vdash n-1} q^{n(\mu)} J_\mu / m(\mu)!$, and for $r = \ell(\lambda) \ge 2$ (using Eqs. (3.10) and (3.17), correcting a typo $q^{\lambda_r(i-r)}$ in Eq. (3.18) of the source that fails whenever re-sorting occurs):
$$J_\lambda(q) = (n - 1)\binom{n - 2}{\lambda_r - 1} q^{-(r-1)\lambda_r} J_{(\lambda_r)}(q) J_{\lambda^*}(q) + (q - 1)\sum_{i=1}^{r-1} q^{n(\lambda^{(i)}) - n(\lambda)} J_{\lambda^{(i)}}(q),$$
where $\lambda^* = (\lambda_1, \dots, \lambda_{r-1})$ and $\lambda^{(i)} = \lambda((\lambda_1, \dots, \lambda_i + \lambda_r, \dots, \lambda_{r-1}))$ is **re-sorted into non-increasing order**. The degree of $J_\lambda$ is $d = \binom{n-1}{2} + \ell(\lambda) - 1 - n(\lambda)$. Writing $J_\lambda(q) = \sum_{k=0}^{d} a_k q^k$, is it true that for every nonempty partition $\lambda \vdash n$ ($n \ge 1$), all coefficients satisfy $a_k > 0$ (strict positivity) and $a_k a_{k+2} \le a_{k+1}^2$ for all $0 \le k \le d - 2$ (log-concavity)?

## Known

Vincent Brugidou ("On a particular specialization of monomial symmetric functions", arXiv:2306.15300, Jun 2023; v7, 4 Jun 2025) states Conjectures 4.1 and 4.2 in the abstract verbatim: *"we conjecture that the coefficients of each $J_\lambda$ are strictly positive and log-concave."* The immediately following sentence in the abstract reads verbatim: *"As a consequence of Huh's Theorem on the h-vector of matroid complex, it is shown that the coefficients of $J_n^{(r)}$ are strictly positive and log-concave, which gives a second argument in favor of these conjectures."*

Brugidou proves that the coefficients of $J_\lambda(q)$ are integers and (Theorem 5.1, Corollary 5.2) that for $\lambda \neq 1^n$ ($1 \le r \le n - 1$), the last **$n - 1 = |\lambda| - 1$** coefficients are proportional to the first $n - 1$ entries of column $n - r - 1$ of Pascal's triangle. Strict positivity together with log-concavity implies unimodality (Conjecture 4.3; strict positivity prevents internal zeros from breaking unimodality). For $\lambda = (3, 2, 1)$, coefficients $2$ and $35$ are coprime, so $J_{(3,2,1)}(q)$ cannot be rescaled to a monic Tutte evaluation $T(1, q)$, obstructing a direct application of Huh's theorem in general. While the arXiv abstract metadata still mentions $n \le 6$, the v7 PDF reports verification for all $376{,}325$ partitions with $n \le 43$ (by Philippe Bodart). Brugidou's follow-up (`arXiv:2509.20959v2`, November 2025) gives a Tutte-polynomial recurrence for the subfamily $J_n^{(r)} = T_{K_{n/r}}(1, q)$ without settling general $J_\lambda$. arXiv and web searches through December 2026 found no general proof. Distinct from `MATH-CO-COMB-0099`.

## Sources

- [On a particular specialization of monomial symmetric functions (arXiv:2306.15300v7)](https://arxiv.org/abs/2306.15300)
- [Brugidou, Follow-up on Tutte-polynomial recurrence for $J_n^{(r)}$ (arXiv:2509.20959v2)](https://arxiv.org/abs/2509.20959)

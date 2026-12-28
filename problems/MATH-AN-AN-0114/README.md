# What is the sharp Sobolev threshold $s_c$ for almost-everywhere pointwise convergence of the periodic Schrödinger flow on $\mathbb{T}^1$ (does $s > 1/4$ suffice)?

## Question

For $f \in H^s(\mathbb{T}^1)$, let $e^{it\Delta}f$ denote the solution of the free periodic Schrödinger equation $i\partial_t u = -\partial_{xx}u$, $u(0) = f$. Carleson's pointwise convergence problem asks for the sharp Sobolev threshold $s_c \in [1/4, 1/3]$ such that $e^{it\Delta}f(x) \to f(x)$ for almost every $x \in \mathbb{T}^1$ as $t \to 0$ holds for every $f \in H^s(\mathbb{T}^1)$ whenever $s > s_c$ (and fails for $s < s_c$). On $\mathbb{R}$, $s_c = 1/4$ (Carleson; Dahlberg–Kenig). On $\mathbb{T}^1$, Moyua–Vega's Strichartz argument gives sufficiency of $s > 1/3$, while a Galilean-invariance counterexample gives necessity of $s \ge 1/4$. What is the exact value of $s_c$ on $\mathbb{T}^1$ — in particular, does $s > 1/4$ suffice (so that $s_c = 1/4$, matching the Euclidean threshold)?

## Known

Fenves and Tan ("Sharp lower bounds for the periodic maximal Schrödinger operator in higher dimensions", arXiv:2609.32090v1, 25 Sep 2026) resolve Carleson's pointwise convergence problem up to the endpoint on $\mathbb{T}^d$ for every $d \ge 2$, and state verbatim: "The case $d=1$ remains open; for further discussion, see Section 4." In Section 4 they recall Demeter's $L^4$ level-set estimate (their Theorem 4.2, valid for $R^{7/20} \lesssim \lambda \lesssim R^{1/2}$) and write: "It was conjectured in [Demeter2024, Conjecture 1.2] that Theorem 4.2 could extend all the way to $R^{1/4} \le \lambda \le R^{1/2}$, which would establish the sufficiency of $s > 1/4$ in $d = 1$." They also formulated a conjectural higher-sup analogue (Statement 4.1) at heights $\lambda \asymp R^{1/3}$ that would force $s \ge 1/3$ if true; note that extending Theorem 4.2 down to $\lambda \in [R^{1/3-c}, R^{7/20}]$ refutes Statement 4.1, whereas proving $s > 1/4$ sufficiency requires extending the $L^4$ level-set bound all the way down to $R^{1/4} \le \lambda \le R^{1/2}$.

In a very recent unrefereed preprint with disclosed AI assistance (ChatGPT 5.6–6.3), Ciprian Demeter ("Dimension one is exceptional for the periodic Schrödinger maximal function", arXiv:2612.31254, v1 18 Dec 2026, v2 21 Dec 2026) *claims* to extend the $L^4$ level-set estimate down to $N^{9/28} \le \lambda \le N^{1/2}$ ($9/28 < 1/3$), establish the global $L^4$ bound $\|\mathcal{M}a\|_{L^4(\mathbb{T})} \lessapprox N^{5/16}$ (breaking the $1/3$ barrier), and refute Statement 4.1 of Fenves–Tan. Pending independent verification and peer review of `arXiv:2612.31254v2`, the sharp threshold $s_c$ on $\mathbb{T}^1$ — and in particular whether $s > 1/4$ suffices — remains open. Distinct from `MATH-AN-AN-0074`, which asks about a.e. convergence of spherical partial sums of multiple Fourier series on $\mathbb{T}^d$ ($d \ge 2$).

## Sources

- [Sharp lower bounds for the periodic maximal Schrödinger operator in higher dimensions](https://arxiv.org/abs/2609.32090)
- [Dimension one is exceptional for the periodic Schrödinger maximal function](https://arxiv.org/abs/2612.31254)

# Do $(\mathbb C^+,\mathbb C^+)$ splitting methods of arbitrary order exist?

## Question

A splitting method with coefficients $\alpha_1,\dots,\alpha_k,\beta_1,\dots,\beta_k\in\mathbb C$ approximates $e^{T(f_0+f_1)}$ by $e^{\alpha_1Tf_0}e^{\beta_1Tf_1}\cdots e^{\alpha_kTf_0}e^{\beta_kTf_1}$; it has order $N$ if the error is $O(T^{N+1})$ for all (analytic) $f_0,f_1$, equivalently if $\prod_j\exp(\alpha_jX_0)\exp(\beta_jX_1)=\exp(X_0+X_1)$ in the free associative algebra on $X_0,X_1$ modulo words of length $>N$. Let $\mathbb C^+=\{z:\operatorname{Re}z>0\}$. For every $N$, is there a splitting method of order $N$ with all $\alpha_j,\beta_j\in\mathbb C^+$?

## Known

Open problem 1 in Beauchard, Busnot Laurent and Marbach, Control theory and splitting methods (arXiv:2407.02127v2, Section 1.4). Real coefficients with $\alpha_j>0$ are limited to order 2 (Sheng-Suzuki); complex methods with positive real parts were built up to order 14 (Hansen-Ostermann; Castella, Chartier, Descombes and Vilmart) and shown to exist up to order 44 (Blanes, Casas, Chartier and Murua). The paper proves that $(\mathbb R^+,\mathbb C)$ methods exist of every order. Related integrator entries: CS-F-ALGC-0042, CS-F-ALGC-0043. arXiv and web searches (2025-2026) found no answer.

In the primary source ([arXiv:2407.02127](https://arxiv.org/abs/2407.02127), Section 1.4, Open problem 1), the authors state verbatim: "Do there exist $(\mathbb C^+, \mathbb C^+)$ splitting methods of arbitrary order?"

## Sources

- [Control theory and splitting methods](https://arxiv.org/abs/2407.02127)

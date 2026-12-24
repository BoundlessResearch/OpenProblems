# The Siegel–Xu conjecture: do shallow networks with a general bounded activation approximate spectral Barron functions at rate $n^{-1/2}$?

## Question

Let $\sigma\in L^\infty(\mathbb R)$ be such that on some open interval $I$ its distributional Fourier transform $\hat\sigma$ is a non-zero bounded function. Let $\Sigma_d^n(\sigma)=\{\sum_{i=1}^n\beta_i\sigma(\omega_i\cdot x+b_i):\omega_i\in\mathbb R^d,\ b_i,\beta_i\in\mathbb R\}$ and, for $f:\mathbb R^d\to\mathbb R$, $\|f\|_{\mathcal B^1}=\int_{\mathbb R^d}(1+|\omega|)|\hat f(\omega)|\,d\omega$. Is it true that for every bounded domain $\Omega\subset\mathbb R^d$ and every $f$ with $\|f\|_{\mathcal B^1}<\infty$, $$\inf_{f_n\in\Sigma_d^n(\sigma)}\|f-f_n\|_{L^2(\Omega)}\le|\Omega|^{1/2}\,C(\mathrm{diam}(\Omega),\sigma)\,n^{-1/2}\,\|f\|_{\mathcal B^1},$$ with $C$ independent of $d$, $f$ and $n$?

## Known

Siegel and Xu ("Approximation rates for neural networks with general activation functions", Neural Networks 128 (2020), 313–321; arXiv:1904.02311) prove the rate $n^{-1/2}$ in $H^m(\Omega)$ for $f\in\mathcal B^{m+1}$ and $\sigma\in W^{m,\infty}$ with polynomial decay (Theorem 2), for non-constant periodic activations with $f\in\mathcal B^m$ (Theorem 3), or when some finite linear combination $\nu\in\Sigma_1^{n_0}(\sigma)$ decays polynomially (Corollary 1, covering sigmoid, arctan, ReLU and many others), and the rate $n^{-1/4}$ in Theorem 4 for all activations as in the question; in their conclusion they write "we conjecture that Theorem 4 can be further improved to provide an approximation rate of $n^{-1/2}$". Lu and Huang ("Approximation Rates of Shallow Neural Networks: Barron Spaces, Activation Functions and Optimality Analysis", arXiv:2510.18388v1, October 2025, unrefereed preprint) restate this as open Question 1 and establish improved rates only for superpositions of complex exponentials, leaving the general bounded non-periodic activation conjecture open. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Approximation rates for neural networks with general activation functions](https://arxiv.org/abs/1904.02311)
- [Approximation Rates of Shallow Neural Networks: Barron Spaces, Activation Functions and Optimality Analysis](https://arxiv.org/abs/2510.18388)

# The Siegel–Xu conjecture: do shallow networks with a general bounded activation approximate spectral Barron functions at rate $n^{-1/2}$?

## Question

Let $\sigma\in L^\infty(\mathbb R)$ be such that on some open interval $I$ its distributional Fourier transform $\hat\sigma$ is a non-zero bounded function. Let $\Sigma_d^n(\sigma)=\{\sum_{i=1}^n\beta_i\sigma(\omega_i\cdot x+b_i):\omega_i\in\mathbb R^d,\ b_i,\beta_i\in\mathbb R\}$ and, for $f:\mathbb R^d\to\mathbb R$, $\|f\|_{\mathcal B^1}=\int_{\mathbb R^d}(1+|\omega|)|\hat f(\omega)|\,d\omega$. Is it true that for every bounded domain $\Omega\subset\mathbb R^d$ and every $f$ with $\|f\|_{\mathcal B^1}<\infty$, $$\inf_{f_n\in\Sigma_d^n(\sigma)}\|f-f_n\|_{L^2(\Omega)}\le|\Omega|^{1/2}\,C(\mathrm{diam}(\Omega),\sigma)\,n^{-1/2}\,\|f\|_{\mathcal B^1},$$ with $C$ independent of $d$, $f$ and $n$?

## Known

Siegel and Xu ("Approximation rates for neural networks with general activation functions", Neural Networks 128 (2020), arXiv:1904.02311) prove the rate $n^{-1/2}$ (in $H^m$) for activations with polynomial decay, or when some finite combination of shifted copies of $\sigma$ decays polynomially (covering sigmoid, arctan, ReLU and many others), and the rate $n^{-1/4}$ in Theorem 4 for all activations as in the question; in their conclusion they write "we conjecture that Theorem 4 can be further improved to provide an approximation rate of $n^{-1/2}$". Lu and Huang ("Approximation Rates of Shallow Neural Networks: Barron Spaces, Activation Functions and Optimality Analysis", arXiv:2510.18388, 2025) restate this as open Question 1 and confirm improved rates only for activations that are powers of complex exponentials. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Approximation rates for neural networks with general activation functions](https://arxiv.org/abs/1904.02311)
- [Approximation Rates of Shallow Neural Networks: Barron Spaces, Activation Functions and Optimality Analysis](https://arxiv.org/abs/2510.18388)

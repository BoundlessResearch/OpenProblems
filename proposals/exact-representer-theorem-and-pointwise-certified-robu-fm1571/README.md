# Exact Representer Theorem and Pointwise Certified Robustness Bounds for Adversarially Trained Kernel Machines

## Question

Let $K: \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ be a continuous positive-definite kernel on $\mathcal{X} \subseteq \mathbb{R}^{d}$ with RKHS $\mathbb{H}_{K}$, let $\{(x_{i}, y_{i})\}_{i=1}^{n} \subset \mathcal{X} \times \mathcal{Y}$ be training data, let $\ell_{i}$ be convex Lipschitz loss functions, and fix $\lambda > 0$, $p \in [1, \infty]$, and $\varepsilon > 0$.
1. **Exact Representer Characterization for Robust RKHS Training**: Determine necessary and sufficient conditions on $(K, \ell_{i}, p, \varepsilon)$ under which a minimizer $f^{*} \in \mathbb{H}_{K}$ of the exact input-space adversarial training objective exists and lies in an explicitly characterizable finite-dimensional subspace of $\mathbb{H}_{K}$ (or a finite-support measure representation over worst-case perturbed points $\{x_{i} + \delta_{i}^{*}\}$), and quantify the exact approximation gap between first-order derivative-kernel surrogates (Proposition 1 of `arXiv:2611.07474v1`) and the true min-max optimum as a function of $\varepsilon$ and kernel smoothness.
2. **KM-Specific Pointwise Certified Robustness Bounds**: Establish tight, tractable kernel-specific lower bounds on the pointwise certified radius $\widehat{\varepsilon}(f, (x, y))$ for standard shift-invariant kernels (Gaussian, Laplacian, Matern) that strictly improve upon global RKHS Lipschitz bounds $\sup_{x} \|\nabla_{x} f(x)\|_{q}$ and characterize how kernel bandwidth, smoothness order, and training sample size $n$ govern certified robust accuracy.

## Known

In `arXiv:2611.07474v1`, Yadav et al. systematically evaluate kernel machines (KMs: kernel ridge regression, kernel SVM, and kernel logistic regression with Laplacian, Gaussian, and Matern kernels), Random Feature Classifiers (RFCs), and Recursive Feature Machines (RFMs) against FCNNs, LeNet-5, and WideResNet-28-10 under $\ell_{2}$ and $\ell_{\infty}$ white-box (PGD, AutoPGD) and black-box (SPSA) evasion attacks. Section 4 formulates exact input-space adversarial training over a reproducing kernel Hilbert space (RKHS) $\mathbb{H}_{K}$ with regularization parameter $\lambda > 0$ and perturbation budget $\varepsilon > 0$:
$$\min_{f \in \mathbb{H}_{K}} \sum_{i=1}^{n} \max_{\|\delta_{i}\|_{p} \le \varepsilon} \ell_{i}(f(x_{i} + \delta_{i})) + \frac{\lambda}{2}\|f\|_{\mathbb{H}_{K}}^{2}.$$
Unlike classical empirical risk minimization, where the Representer Theorem guarantees that the minimizer lies in the finite-dimensional span $\{K(\cdot, x_{i})\}_{i=1}^{n}$, taking the inner supremum over continuous input perturbations $\|\delta_{i}\|_{p} \le \varepsilon$ couples $f$ to uncountably many evaluation points $x_{i} + \delta_{i}$, breaking the finite-dimensional representer structure.

To approximate this objective for small $\varepsilon$ when $K$ and $\ell_{i}$ are $C^{2}$, Section 4.1 linearizes the inner maximization and proves a first-order derivative-kernel expansion $f(x) = \sum_{i=1}^{n} \alpha_{i} K(x, x_{i}) + \beta_{i}^{\top} G_{2}(x, x_{i})$ (Proposition 1) together with a convex upper bound under $\|\ell_{i}'\| \le L$ (Eq. 8), while Section 4.2 gives a non-convex rank-1 multiclass parameterization (Proposition 2, Eq. 11--12). Furthermore, Section 5.2 observes that certifying the exact pointwise adversarial robustness radius
$$\widehat{\varepsilon}(f, (x, y)) = \min\bigl\{\|\delta\|_{p} : \arg\max_{c} f_{c}(x + \delta) \ne y\bigr\}$$
for kernel machines remains challenging because nonlinear kernels induce non-convex input-space decision boundaries, and Section 5.4 emphasizes that both an exact Representer Theorem for robust RKHS training and KM-specific theoretical robustness bounds remain open.

Primary source open-problem quote: > "A particularly important problem which remains open is that of adversarially training kernel machines."

*(Supporting verbatim quote from Section 5.4: "From a theoretical perspective, obtaining a version of the Representer Theorem for exact robust training and finding KM-specific bounds on robustness are particularly important.")*

## Sources

- [Adversarial Robustness of Kernel Machines: A Comprehensive Analysis (arXiv:2611.07474)](https://arxiv.org/abs/2611.07474)

# Information-Theoretic Tightness and Dimensionality Trade-Offs of Hybrid Randomized Smoothing Certificates Under Joint Discrete-Continuous Perturbations

## Question

Consider a multimodal classifier $f : \mathcal{X}_c \times \mathcal{X}_d \to \mathcal{Y}$ taking a continuous input $x_c \in \mathbb{R}^{d_c}$ and a discrete token sequence $x_d \in \Sigma^L$, smoothed by a factorized noise distribution $\mu_c \otimes \mu_d$ (for example, isotropic Gaussian noise $\mathcal{N}(0, \sigma^2 I_{d_c})$ coupled with discrete token-masking or substitution noise of rate $\beta$) to defend against joint heterogeneous adversarial perturbations $(\delta_c, \delta_d)$ satisfying $\|\delta_c\|_2 \le r_c$ and Hamming distance $d_H(x_d, x_d') \le r_d$. Delattre, Wu, Caillon, Lim, and Cao (arXiv:2605.12876v1) derive a closed-form one-dimensional Neyman-Pearson certificate for factorized discrete-continuous smoothing. Establish tight information-theoretic Pareto frontiers for the jointly certifiable radius region $(r_c, r_d)$ as a function of the dimensions $(d_c, L, |\Sigma|)$, clean accuracy margin, and cross-modal interaction strength, and determine whether non-factorized (cross-modally correlated) smoothing distributions strictly beat the best possible factorized Neyman-Pearson certificate by an asymptotically growing factor in $(d_c, L)$ (or prove a matching curse-of-dimensionality impossibility bound analogous to unimodal $\ell_p$ smoothing barriers).

## Known

Multimodal foundation models face coupled text-image adversarial attacks where unimodal certificates fail. Delattre et al. (arXiv:2605.12876v1) establish the first factorized hybrid Neyman-Pearson certificate, leaving asymptotic Pareto-frontier tightness, curse-of-dimensionality scaling, and correlated-noise separation open.

## Sources

- [Certified Robustness under Heterogeneous Perturbations via Hybrid Randomized Smoothing (arXiv:2605.12876)](https://arxiv.org/abs/2605.12876)

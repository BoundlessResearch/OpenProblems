# Identifiability and Minimal Mutual-Information Compression Bounds for Predictively Sufficient Multimodal World Models

## Question

Consider a multimodal interactive dynamical process generating synchronous audio, visual, and textual observations $X_t = (X_t^{(1)}, \dots, X_t^{(M)})$ and an encoder mapping observation history $H_{\le t}$ to a finite-dimensional latent state $Z_t \in \mathbb{R}^d$ trained for predictive sufficiency -- maximizing future predictive information $I(Z_t; X_{>t})$ while minimizing residual history dependence $I(Z_t; H_{\le t} \mid X_{>t})$ under stochastic event-conditioned transitions (such as PSM-WM, Meng et al., arXiv:2611.25835v1). Establish: (1) sharp non-asymptotic identifiability conditions under which a learned latent state $Z_t$ achieving $\varepsilon$-predictive closure and $\delta$-residual history gain uniquely recovers the minimal causal-state partition of the underlying multimodal process up to diffeomorphism; and (2) finite-sample generalization bounds quantifying the minimum multimodal trajectory length $T(d, M, \varepsilon)$ required to estimate cross-modal predictive sufficiency without collapsing rare event-conditioned transitions into spurious modality-specific shortcuts.

## Known

Multimodal world models for interactive video, speech, and social dynamics must compress high-bandwidth perceptual streams into compact latent states that remain causally closed over multi-step rollouts. Meng et al. (arXiv:2611.25835v1, Nov 2026) introduce state-centric predictive closure and residual history gain evaluations across Hi-EF, IEMOCAP, MELD, and Ego4D, leaving formal identifiability and sample-complexity bounds open.

## Sources

- [PSM-WSM: Predictively Sufficient Multimodal World Social Modeling (arXiv:2611.25835)](https://arxiv.org/abs/2611.25835)

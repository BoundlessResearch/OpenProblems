# Computational and Statistical Hardness of Inference-Time Compositional Extrapolation for Vanilla Conditional Diffusion Models

## Question

In compositional generative modeling, a vanilla conditional diffusion model is trained on finite samples from a collection of source conditional distributions $\{p_i(x)\}_{i=1}^m$ via denoising score matching, and at inference time is queried to sample from an out-of-distribution compositional target such as a geometric product $p^*(x) \propto \prod_{i=1}^m p_i(x)^{w_i}$. Soiffer et al. (arXiv:2606.23920v1, Jun 2026) show that even when exact inference-time samplers such as Feynman-Kac correctors eliminate reverse-SDE discretization bias, score-estimation error in low-density overlap regions causes catastrophic extrapolation failure. Formalize and prove or refute their hardness conjecture: specify natural smooth source families $\{p_i\}$ with bounded Fisher divergence on training supports and establish whether every polynomial-time inference-time sampler with oracle access only to empirically trained conditional score estimators $\{\hat{s}_i(x, t)\}$ incurs $\Omega(1)$ total variation error on $p^*$ unless sample complexity scales exponentially in ambient dimension or overlap separation.

## Known

Characterizing fundamental inference-time limits of compositional diffusion models is pivotal for multi-objective molecular generation, inverse materials design, and controlled scientific synthesis.

As stated in the primary source: "In this work, we argue that this task is often infeasible for vanilla conditional diffusion models: we conjecture that no inference-time technique can efficiently produce samples from the target distribution in certain well-motivated settings."

## Sources

- [Catastrophic Compositional Generation: Why Vanilla Diffusion Models Fail to Extrapolate (arXiv:2606.23920)](https://arxiv.org/abs/2606.23920)

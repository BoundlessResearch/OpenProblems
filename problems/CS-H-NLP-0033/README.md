# Critical Parameter-Count Threshold and Finite-Sample Cross-Seed KL Divergence Bounds for Language Model Distributional Reconvergence

## Question

Let $p_{\theta_1^{(t)}}(\cdot \mid c)$ and $p_{\theta_2^{(t)}}(\cdot \mid c)$ be next-token predictive distributions over a vocabulary $\mathcal{V}$ produced at training step $t$ by two transformer language models of parameter count $N$ trained with identical architecture, corpus, and hyperparameters from independent random seeds (initialization and batch ordering), and define the expected per-token cross-seed KL divergence $D_{\mathrm{seed}}(N, t) = \mathbb{E}_{c}[D_{\mathrm{KL}}(p_{\theta_1^{(t)}}(\cdot \mid c) \,\|\, p_{\theta_2^{(t)}}(\cdot \mid c))]$. Fehlauer, Mahowald, and Pimentel (arXiv:2509.26643v1, EMNLP 2025) empirically uncover a four-phase trajectory of $D_{\mathrm{seed}}(N, t)$ across training -- initial uniform agreement, sharp convergence, sharp divergence, and slow reconvergence -- showing that larger models reconverge faster while smaller models fail to reconverge, and that high-frequency function tokens converge far more reliably than rare content tokens. Formulate and prove a rigorous optimization and statistical-learning characterization for autoregressive neural language models trained with cross-entropy loss under Zipfian token-frequency distributions $q(w) \propto r(w)^{-\alpha}$ ($\alpha > 1$) that (a) identifies the critical parameter-count threshold $N_c(T, \alpha)$ separating models that asymptotically reconverge ($\lim_{t \to \infty} D_{\mathrm{seed}}(N, t) = 0$ up to optimization floor) from under-parameterized models that remain permanently seed-divergent, and (b) establishes tight non-asymptotic bounds on $D_{\mathrm{seed}}(N, t)$ as a function of model capacity $N$, training steps $t$, and token frequency rank $r(w)$.

## Known

Distributional reproducibility across random seeds governs whether conclusions drawn from probabilistic language-model evaluations, linguistic probing, and alignment audits reflect intrinsic properties of data and architecture rather than initialization artifacts. Fehlauer, Mahowald, and Pimentel (arXiv:2509.26643v1, EMNLP 2025) document the four-phase cross-seed KL divergence dynamics and capacity-dependent reconvergence empirically, leaving a rigorous theoretical characterization of the critical capacity threshold and Zipfian token-level reconvergence rates open.

## Sources

- [Convergence and Divergence of Language Models under Different Random Seeds (arXiv:2509.26643)](https://arxiv.org/abs/2509.26643)

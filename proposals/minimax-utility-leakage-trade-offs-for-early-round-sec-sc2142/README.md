# Minimax Utility-Leakage Trade-Offs for Early-Round Secure Aggregation and Adaptive Clipping Against Output-Layer Label-Prior Inversion in Federated Learning

## Question

1. **Optimal Early-Round Secure-Aggregation Cutoff $T_0^*$**: Under non-IID Dirichlet client label skew $\mathrm{Dir}(\alpha)$ and $C$ classes, determine the exact minimum number of initial secure-aggregation rounds $T_0^*(C, \alpha, m)$ (with $\mathrm{sec}_t = 1$ for $t \le T_0^*$ and $\mathrm{sec}_t = 0$ for $t > T_0^*$) after which per-client output-layer updates no longer leak $p_i$ beyond a prescribed TV threshold $\tau$, or prove that later-round fine-tuning updates still leak $p_i$ unless secure aggregation remains active throughout training.
2. **Minimax Clipping Schedule Without Additive Noise**: Characterize the exact information-theoretic lower bound on label-prior reconstruction error $\inf_{\mathcal{A}} \mathbb{E}[\mathrm{TV}(\hat{p}_i, p_i)]$ achievable purely by per-round output-layer clipping $C_t$ (without differential-privacy noise injection), and quantify the accompanying worst-class accuracy loss $\mathrm{Acc}_{\min}^* - \mathrm{Acc}_{\min}(\{C_t\})$.
3. **Scaling to Large Class Counts $C$**: Determine how the dual-use gap between global bias-repair gain and single-client label-distribution leakage scales asymptotically as the number of classes $C$ grows ($C \gg 10$).

## Known

In cross-device Federated Learning (FL) with non-IID client data, global classifiers become biased toward majority classes. Because an LLM or closed-form estimator can inspect the global output-layer weights and biases to infer the aggregate class prior and perform zero-training logit bias repair, Lian, Zeng, and Su (2026) investigate the dual-use privacy risk of this exact inference primitive: when an honest-but-curious server applies the same inference to a single client's output-layer update, it accurately reconstructs that client's private label distribution.

Evaluating both uses under a blinded, information-matched protocol (providing identical output-layer parameters to LLMs and closed-form rules across four datasets including smartphone human activity recognition), the authors show an asymmetric trade-off: bias repair recovers only part of the worst-class accuracy available under the true global prior, while single-client label-distribution leakage is substantial, especially in early training rounds where output-layer gradients reflect local class frequencies most directly. Calibrating per-round update clipping or selectively deploying cryptographic secure aggregation in early rounds to suppress client label-prior inversion without degrading worst-class FL utility remains open.

Primary source open-problem statement: "Calibrating clipping per round or adding secure aggregation in the first rounds are natural responses that we leave to future work."

## Sources

- [One Inference, Two Uses: When LLM-Based Bias Repair in Federated Learning Leaks Client Label Distributions (arXiv:2612.47906)](https://arxiv.org/abs/2612.47906)

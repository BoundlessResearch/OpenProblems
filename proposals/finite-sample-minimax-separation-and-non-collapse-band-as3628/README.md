# Finite-Sample Minimax Separation and Non-Collapse Bandwidth Laws for Kernel-Anchored Fixed-Target Tabular Anomaly Detectors

## Question

In fixed-target neural tabular anomaly detection -- encompassing contraction matching, one-step rectified flow, and reconstruction autoencoders -- a parameterized map $f_\theta : \mathbb{R}^d \to \mathbb{R}^m$ is trained on $N$ normal samples $X_1, \dots, X_N \sim P_{\mathrm{in}}$ to match a fixed target map $g(x)$, and anomalies are scored by the residual $\|f_\theta(x) - g(x)\|$. De Melo Costa, Popineau, Rimmel, and Doan (arXiv:2610.02345v1, CIKM 2026 oral) characterize convergence collapse -- where prolonged gradient optimization causes $f_\theta$ to extrapolate $g$ onto out-of-distribution regions so anomaly residuals vanish -- and empirically mitigate it via Kernel Contraction Matching (KCM, a finite-bandwidth Nadaraya-Watson smoother) and Kernel-Anchored Regularization (KAR). Establish rigorous finite-sample theoretical guarantees for kernel-anchored fixed-target anomaly detectors: (a) derive necessary and sufficient conditions on kernel bandwidth $h(N, d)$, regularization weight $\lambda$, and neural network capacity under which gradient-flow convergence avoids off-support collapse as training time $t \to \infty$, and (b) prove minimax-optimal AUROC or out-of-distribution residual separation rates as a function of sample size $N$, intrinsic data dimension $d_{\mathrm{eff}}$, and ambient dimension $d$.

## Known

Fixed-target neural anomaly detectors are widely deployed on tabular scientific and industrial datasets, yet suffer from silent degradation under over-training when residuals collapse off-manifold. De Melo Costa et al. (arXiv:2610.02345v1, CIKM 2026 oral) introduce KCM and KAR with strong empirical gains across ADBench, leaving rigorous non-collapse dynamics, bandwidth scaling laws, and finite-sample minimax separation bounds open.

## Sources

- [Mitigating Convergence Collapse in Fixed-Target Anomaly Detectors via Kernel-Anchored Locality Regularization (arXiv:2610.02345)](https://arxiv.org/abs/2610.02345)

# Information-Theoretic Decoy-Activity Allocation and Spatial Attenuation Bounds for 3D-Stacked Side-Channel Shielding of Post-Quantum NTT Accelerators

## Question

Consider a 3D-stacked cryptographic package containing $k_{\text{sec}} \ge 1$ active NTT butterfly units on the lower cryptographic tier (executing secret-dependent modular arithmetic with instantaneous leakage vector $X(K) \in \mathbb{R}^{k_{\text{sec}}}$ depending on secret key $K \in \mathcal{K}$) and $k_{\text{dec}} \ge 1$ programmable decoy units on the upper guard tier generating controlled noise/decoy activity vector $U \in \mathbb{R}^{k_{\text{dec}}}$ subject to an average power constraint $\mathbb{E}[\|U\|_2^2] \le P_{\text{decoy}}$.

An adversary deploys $m \ge 1$ spatial EM probes across the package surface, observing a linear spatial-superposition channel
$$Y = H_{\text{sec}} X(K) + H_{\text{dec}} U + \eta, \qquad \eta \sim \mathcal{N}(0, \sigma^2 I_m),$$
where $H_{\text{sec}} \in \mathbb{R}^{m \times k_{\text{sec}}}$ and $H_{\text{dec}} \in \mathbb{R}^{m \times k_{\text{dec}}}$ are the known physical spatial-attenuation matrices determined by 3D vertical stacking geometry (with vertical attenuation factor $\gamma \in (0, 1)$ suppressing $H_{\text{sec}}$ relative to $H_{\text{dec}}$).

The defender chooses a decoy-activity distribution $P_U$ (either stateless i.i.d. or correlated with public NTT cycle indices, but independent of $K$ to avoid leaking secret-dependent control flow) minimizing the per-trace Shannon mutual information $I(K; Y)$ (or maximizing the minimum number of traces $N_{\text{MTD}}(\epsilon)$ required to recover $K$ with probability $\ge 1 - \epsilon$).

**Open Problem (SC2175):**
1. **Multi-Probe Spatial-Separation Threshold**: Characterize the exact geometric rank and subspace condition on $(H_{\text{sec}}, H_{\text{dec}})$ under which an $m$-probe spatial adversary ($m > k_{\text{dec}}$ vs. $m \le k_{\text{dec}}$) can null-space project out the active guard layer, and prove tight upper and lower bounds on the minimax mutual information $\inf_{P_U : \mathbb{E}[\|U\|_2^2] \le P_{\text{decoy}}} I(K; Y)$ as a function of the stacking attenuation $\gamma$, probe count $m$, and decoy power budget $P_{\text{decoy}}$.
2. **Optimal Structured Decoy vs. Gaussian Noise**: For discrete Hamming-weight NTT butterfly leakage $X(K)$, determine whether structured decoy-key NTT activity (mimicking the exact discrete spectrum of $X(K)$) achieves strictly lower mutual information $I(K; Y)$ than maximum-entropy Gaussian noise of equal power $P_{\text{decoy}}$ under finite-precision spatial probing, and establish the exact power-overhead scaling required for $N_{\text{MTD}} \ge 2^{\lambda}$.

## Known

Post-quantum cryptographic standards such as ML-KEM (Kyber) and ML-DSA (Dilithium) rely heavily on Number Theoretic Transform (NTT) butterfly operations whose intermediate modular multiplications leak secret polynomial coefficients through power and electromagnetic (EM) side channels. Benda et al. (2026) propose a 3D-stacked hardware defense in which a vertically integrated active guard layer sits directly above the cryptographic die, combining physical EM attenuation with concurrent decoy-key NTT hardware activity to obscure the underlying secret computation.

While physical stacking degrades single-probe SNR, a sophisticated adversary equipped with an $m$-probe spatial EM micro-probe array (and independent component analysis / beamforming signal processing) can exploit geometric path-length differences between the lower cryptographic die and the upper guard layer to partially separate the decoy signal from the secret NTT butterfly leakage. No information-theoretic framework characterizes the optimal decoy-activity distribution and power allocation required to defeat multi-probe spatial separation under a fixed power/thermal budget.

## Sources

- [Side-Channel Attack Prevention for Post Quantum Cryptography Algorithms: A 3D-Shield Approach (arXiv:2611.01144)](https://arxiv.org/abs/2611.01144)

# Optimal Key-Size and Cramer-Rao Lower-Bound Guarantees for Sensing Privacy in Noisy 6G ISAC Localization

## Question

Consider a 6G Integrated Sensing and Communication (ISAC) localization link in which an $N_t$-antenna transmitter Alice broadcasts pilot symbols over a noisy MIMO channel to a legitimate single-antenna receiver Bob while hiding her angle-of-departure (AOD) $\theta \in [-\pi/2, \pi/2]$ from a passive eavesdropper Eve. Zhang, Hu, Gao, Zhang, Cao, and Liu (arXiv:2608.21064v1) introduce a secret transmit-antenna selection and permutation scheme that lets Bob uniquely recover $\theta$ while forcing Eve to face multiple indistinguishable AOD solutions in the noiseless regime, while highlighting that preserving sensing privacy in general remains an open problem. For arbitrary additive white Gaussian noise power $\sigma_B^2, \sigma_E^2 > 0$, array geometry, and shared secret key entropy $H(K)$ bits per coherence block, derive: (1) sharp information-theoretic and Cramer-Rao lower-bound (CRLB) trade-offs relating Bob's minimum mean-squared localization error $\mathrm{MSE}_B(\theta)$ to Eve's worst-case estimation error $\mathrm{MSE}_E(\theta)$ as a function of $N_t$ and $H(K)$; and (2) the minimum secret key rate $R_K^*(N_t, \epsilon_B, \epsilon_E)$ needed to keep $\mathrm{MSE}_B \le \epsilon_B$ while guaranteeing $\mathrm{MSE}_E \ge \epsilon_E$ under multi-snapshot Bayesian attacks by Eve.

## Known

As 6G networks unify high-precision wireless sensing with data transmission, radio signals leak physical location even when communication payloads are encrypted. Zhang et al. (arXiv:2608.21064v1, Aug 2026) prove noiseless AOD confusion via antenna selection and permutation and state that preserving sensing privacy remains an open problem in the literature.

As stated in the primary source: "While techniques to preserve information privacy, such as cryptography, have been widely investigated, how to preserve sensing privacy is still an open problem in the literature."

## Sources

- [Privacy-Preserving Localization via Transmit Antenna Selection and Permutation (arXiv:2608.21064)](https://arxiv.org/abs/2608.21064)

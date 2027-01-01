# Information-Theoretic Rate-Distortion-Perception Bounds for Event-Guided Neural Video Compression Under Asynchronous Brightness-Change Side Information

## Question

Consider compressing a discrete-time RGB video source $X_1, \dots, X_T \in [0, 1]^{H \times W \times 3}$ driven by a continuous-time scene radiance field $I(u, t)$ when both encoder and decoder observe an asynchronous neuromorphic event stream $E_{(t-1, t]} = \{(u_k, t_k, p_k)\}$ recording log-intensity threshold crossings $|\log I(u_k, t_k) - \log I(u_k, t_k^-)| \ge \theta$ with polarity $p_k \in \{-1, +1\}$ and sensor noise rate $\eta$. Kong, Kim, Demirtas, Ebrahimi, and Lee (arXiv:2610.02265v1) introduce the Event-guided Neural Video Codec (ENVC), reporting empirical BD-rate reductions of 39.13% (PSNR-RGB) and 67.63% (LPIPS) over RGB-only neural codecs. Characterize the fundamental conditional rate-distortion-perception function $R(D, P \mid E; \theta, \eta)$ for event-guided video coding under stochastic motion-field models as a function of the contrast threshold $\theta$, inter-frame motion magnitude $v$, and event noise rate $\eta$, and determine the exact threshold regime in $(\theta, \eta, v)$ where asynchronous event side information strictly reduces the asymptotic coding rate relative to optimal RGB-only predictive coding at fixed distortion $D$ and perceptual divergence $P$.

## Known

Neuromorphic event cameras capture microsecond-scale brightness dynamics between RGB frames, enabling dramatic empirical compression gains in large-motion neural video codecs such as ENVC (arXiv:2610.02265v1). However, fundamental conditional rate-distortion-perception limits for hybrid frame-event sources remain open.

## Sources

- [Event-guided Neural Video Compression (arXiv:2610.02265)](https://arxiv.org/abs/2610.02265)

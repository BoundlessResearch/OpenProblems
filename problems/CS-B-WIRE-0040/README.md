# Minimax Probing-Complexity and Optimal Stopping Bounds for Closed-Loop Self-Interference Beam Refinement in Full-Duplex Massive MIMO

## Question

Motivated by Ge and Roberts (arXiv:2612.12723v1, Dec 2026), who avoid explicit high-dimensional self-interference channel estimation in in-band full-duplex massive MIMO by coupling a transformer neural process surrogate with upper-quantile scalar probing and correlation-calibrated early stopping (collecting roughly 11 probing measurements across 625 candidate beam pairs over a 100-slot coherence interval on 28 GHz phased-array data to achieve 86.7 percent median normalized effective sum spectral efficiency, or 1.59x half-duplex), formalize closed-loop local beam refinement as a finite-horizon explore-then-commit optimal stopping problem on correlated spatial channels. Given a finite codebook of $M$ transmit-receive beam pairs with spatially correlated Gaussian or Rician self-interference gains governed by covariance kernel $K$ over a $T$-slot service interval, derive tight minimax upper and lower bounds on the expected effective sum spectral efficiency regret relative to an oracle knowing the full self-interference channel matrix, and characterize the optimal adaptive probing count $n^*(M, T, K)$ when service is restricted strictly to directly measured beam pairs.

## Known

Characterizing optimal probing-versus-service tradeoffs under correlated self-interference kernels provides theoretical foundations for AI-native millimeter-wave and 6G full-duplex beam management.

## Sources

- [Learned Beam Refinement for Full-Duplex Wireless Communication Systems (arXiv:2612.12723)](https://arxiv.org/abs/2612.12723)

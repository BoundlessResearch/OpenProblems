# Statistical Optimality of Spectrally Initialized Orthogonal Approximate Message Passing Among General Iterative Estimators for Rectangular Spiked Matrix Models

## Question

Consider low-rank signal estimation in the high-dimensional rectangular spiked matrix model $Y = \frac{\lambda}{n} u v^\top + W \in \mathbb{R}^{m \times n}$ as $m, n \to \infty$ with $m/n \to \alpha \in (0, \infty)$, where $W$ is a general bi-rotationally invariant (RI) noise matrix with compactly supported limiting singular-value distribution and $u, v$ have i.i.d. non-Gaussian priors. Chen, Liu, and Ma (arXiv:2512.19334v1, Dec 2025; IEEE Trans. Inf. Theory, Oct 2026) design a spectrally initialized orthogonal approximate message passing (OAMP) algorithm that combines multiple informative singular-value outliers, derive its rigorous state evolution, and show that its asymptotic mean squared error matches replica-symmetric predictions for the Bayes-optimal estimator. Prove or disprove their statistical optimality conjecture: establish whether no general first-order iterative estimation algorithm (or constant-degree polynomial / Krylov-type iterative method) running for $T = O(1)$ iterations can strictly outperform the asymptotic MSE achieved by optimal spectrally initialized OAMP across general bi-RI noise spectra, or construct a bi-RI noise ensemble and iterative scheme that surpasses its fixed-point MSE.

## Known

Certifying computational-statistical optimality of OAMP under rotationally invariant noise governs high-dimensional inverse problems, scientific signal recovery, and structured matrix denoising across physics and genomics.

As stated in the primary source: "For general RI noise models, the predicted performance of the proposed optimal OAMP algorithm agrees with replica-symmetric predictions for the associated Bayes-optimal estimator, and we conjecture that it is statistically optimal within a broad class of iterative estimation methods."

## Sources

- [Orthogonal Approximate Message Passing with Optimal Spectral Initializations for Rectangular Spiked Matrix Models (arXiv:2512.19334)](https://arxiv.org/abs/2512.19334)

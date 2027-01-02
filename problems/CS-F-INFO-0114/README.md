# Statistical and Bayes Optimality of Optimal Orthogonal Approximate Message Passing for Rectangular Spiked Matrices Under Rotationally Invariant Noise

## Question

Consider low-rank signal estimation in the high-dimensional rectangular spiked matrix model $Y = \frac{1}{\sqrt{n}} U \Sigma V^\top + W$, where $W \in \mathbb{R}^{m \times n}$ is a general bi-rotationally invariant (RI) random noise matrix with limiting singular-value distribution $\mu_W$ and aspect ratio $m/n \to \delta \in (0, \infty)$. Chen, Liu, and Ma (ICASSP 2026, arXiv:2602.03283v1) introduce an orthogonal approximate message passing (OAMP) algorithm with rigorous state evolution and derive an iteration-wise MSE-minimizing variant whose fixed point matches standard AMP under i.i.d. Gaussian noise. Prove or disprove their optimality conjecture: characterize the exact class of general first-order (GFOM) iterative estimators over which optimal OAMP achieves the minimum asymptotic mean-squared error for arbitrary RI noise spectra $\mu_W$, and determine the precise signal-to-noise and spectral regimes in which the optimal OAMP fixed point attains the information-theoretic Bayes-optimal MMSE.

## Known

Establishing tight computational-versus-statistical optimality for OAMP under correlated rotationally invariant noise is central to high-dimensional signal processing, compressed sensing, and random-matrix inference in scientific imaging.

As stated in the primary source: "For general RI noise models, we conjecture that the optimal OAMP algorithm is statistically optimal within a broad class of iterative methods, and achieves Bayes-optimal performance in certain regimes."

## Sources

- [Orthogonal Approximate Message Passing Algorithms for Rectangular Spiked Matrix Models with Rotationally Invariant Noise (arXiv:2602.03283)](https://arxiv.org/abs/2602.03283)

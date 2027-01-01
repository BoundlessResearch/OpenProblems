# Finite-Sample Error and Coupling Identifiability of Minibatch-OT Paired Neural Schrodinger Bridges for Unpaired Single-Cell Perturbations

## Question

Because single-cell sequencing is destructive, control and perturbed cell populations are observed only as unpaired empirical distributions $\hat{\mu}_n$ and $\hat{\nu}_n$ over a hybrid state space $\{0, 1\}^{d_1} \times \mathbb{R}^{d_2}$ encoding discrete gene activation states and continuous expression levels. Chi et al. (arXiv:2511.13124v1, Nov 2025) approximate the entropy-regularized optimal transport Schrodinger Bridge (SB) between control and perturbed single-cell populations by replacing bidirectional iterative proportional fitting with Minibatch-OT sample pairing of batch size $m \ll n$ to train coupled discrete and continuous neural bridge models. Establish tight finite-sample convergence rates and identifiability conditions quantifying the Wasserstein and KL-divergence bias between the learned Minibatch-OT neural Schrodinger bridge coupling $\hat{\pi}_{m,n}$ and the true population entropy-regularized Schrodinger bridge coupling $\pi^*_\varepsilon$ on the hybrid discrete-continuous space $\{0,1\}^{d_1} \times \mathbb{R}^{d_2}$ as a function of minibatch size $m$, sample size $n$, ambient gene dimension $d = d_1 + d_2$, and entropic regularization $\varepsilon > 0$, and characterize when minibatch pairing fails to recover true single-cell perturbation heterogeneity even as $n \to \infty$ for fixed $m$.

## Known

Neural Schrodinger bridges and minibatch optimal transport have become core generative models for unpaired single-cell perturbation prediction in computational biology, yet minibatch-OT introduces systematic pairing bias relative to the population entropic coupling. Chi et al. (arXiv:2511.13124v1) demonstrate strong empirical performance of joint discrete-continuous minibatch-OT neural SBs, leaving rigorous hybrid-space identifiability and finite-sample bias-variance bounds open.

## Sources

- [Departures: Distributional Transport for Single-Cell Perturbation Prediction with Neural Schrödinger Bridges (arXiv:2511.13124)](https://arxiv.org/abs/2511.13124)

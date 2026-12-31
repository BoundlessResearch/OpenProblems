# Is AMP-BP Asymptotically Bayes-Optimal for Semi-Supervised Node Classification in the Sparse Contextual Stochastic Block Model?

## Question

Consider the balanced two-community sparse high-dimensional semi-supervised contextual stochastic block model (CSBM) on $N$ nodes with $P$-dimensional Gaussian node covariates ($N / P = \alpha = \mathcal{O}(1)$):
- Latent labels $u_1, \dots, u_N \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{-1, +1\}$ and latent feature vector $v_1, \dots, v_P \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$.
- Sparse symmetric graph $A \in \{0, 1\}^{N \times N}$ with independent edges ($i < j$) drawn with probability $c_i / N$ if $u_i = u_j$ and $c_o / N$ if $u_i \neq u_j$, where $c_i = d + \lambda\sqrt{d}$, $c_o = d - \lambda\sqrt{d}$ for fixed average degree $d = \mathcal{O}(1) > 0$ and $|\lambda| < \sqrt{d}$.
- Node covariates $B_{\beta i} = \sqrt{\mu / N}\, v_\beta u_i + Z_{\beta i}$ with $Z_{\beta i} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ independent of $(u, v, A)$ and fixed $\mu = \mathcal{O}(1) \ge 0$.
- Semi-supervised observations: a random subset $\Xi \subseteq [N]$ of fraction $\rho = |\Xi|/N \in (0, 1)$ (or $\rho = 0$ unsupervised) whose true labels are revealed, giving node prior $P_{U,i}(s) = \delta_{s, u_i}$ for $i \in \Xi$ and $1/2$ otherwise.

Let $\hat{u}_i^{\mathrm{MMO}} = \arg\max_{t \in \{-1, +1\}} P(u_i = t \mid A, B, \Xi)$ be the Bayes-optimal maximum-marginal-overlap estimator and $\hat{v}_\beta^{\mathrm{MMSE}} = \mathbb{E}[v_\beta \mid A, B, \Xi]$ be the Bayes-optimal MMSE feature estimator. Does the coupled approximate message passing and belief propagation algorithm (AMP–BP, Algorithm 1 of Duranthon & Zdeborová 2024) asymptotically achieve Bayes-optimal inference in the sparse high-dimensional limit $N, P \to \infty$ ($N/P = \alpha$ fixed, $d = \mathcal{O}(1)$)? Specifically, for every $\epsilon > 0$, do its fixed-point estimators $(\hat{u}, \hat{v})$ satisfy
$$\mathbb{P}\!\left(\frac{1}{N}\sum_{i=1}^N \mathbf{1}_{\hat{u}_i^{\mathrm{MMO}} = \hat{u}_i} < 1 - \epsilon\right) \xrightarrow{N \to \infty} 0 \qquad \text{and} \qquad \mathbb{P}\!\left(\frac{1}{P}\sum_{\beta=1}^P (\hat{v}_\beta^{\mathrm{MMSE}} - \hat{v}_\beta)^2 > \epsilon\right) \xrightarrow{N \to \infty} 0,$$
and does the Bethe free entropy $\phi^{\mathrm{Bethe}}$ converge in probability to the true free entropy $\phi$?

> "We consider a probabilistic Bayes-optimal formulation of the inference problem and we derive a belief-propagation-based algorithm for the semi-supervised CSBM; we conjecture it is optimal in the considered setting and we provide its implementation."
> "We conjecture that the BP algorithm is asymptotically exact for CSBM. ... in the absence of first-order phase transitions, the algorithm iterated from random initialization reaches a fixed point whose marginals are equal to the true marginals of the posterior in the leading order in $N$."
> — O. Duranthon and L. Zdeborová, *Optimal Inference in Contextual Stochastic Block Models* (`arXiv:2306.07948v2`, Abstract & Section 3).

*Note on formalization status:* Staged prose-only (no `formal` block). The conjecture is a high-importance multi-paper problem extending the Decelle–Krzakala–Moore–Zdeborová (2011) sparse-SBM BP optimality conjecture to coupled sparse graphs and high-dimensional Gaussian mixtures, and its statement relies on statistical-physics asymptotic fixed-point convergence from small random initializations without a fixed finite stopping rule.

## Known

From the source abstract (arXiv:2306.07948):

> "The contextual stochastic block model (cSBM) was proposed for unsupervised community detection on attributed graphs where both the graph and the high-dimensional node information correlate with node labels."


- In the **dense limit** ($d \to \infty$, e.g., $d = \Theta(N)$), the SBM reduces to a noisy rank-one matrix factorization problem; gluing the two AMPs yields an AMP–AMP algorithm whose asymptotic Bayes-optimality is provable (Duranthon & Zdeborová, `arXiv:2306.07948v2` Appendix C; also analyzed for deep GCNs in `arXiv:2503.01361v3`, Phys. Rev. X 2025).
- For the two decoupled submodels individually, asymptotic optimality of AMP for the spiked Gaussian mixture was established by Dia et al. (2016), and asymptotic optimality of BP for the binary semi-supervised sparse SBM was proved by Yu and Polyanskiy (2022), while the unsupervised sparse SBM BP optimality conjecture (Decelle et al. 2011) and the coupled sparse CSBM AMP–BP conjecture remain open.
- Numerically, Duranthon and Zdeborová (`arXiv:2306.07948v2`) verify close agreement between AMP–BP and Metropolis posterior sampling and demonstrate a substantial accuracy gap between AMP–BP and standard GNN architectures on sparse CSBM benchmarks.

## Sources

- O. Duranthon and L. Zdeborová, *Optimal Inference in Contextual Stochastic Block Models*, `arXiv:2306.07948v2` [cs.LG], 05 Mar 2024, https://arxiv.org/abs/2306.07948.
- O. Duranthon and L. Zdeborová, *Statistical Physics Analysis of Graph Neural Networks: Approaching Optimality in the Contextual Stochastic Block Model*, `arXiv:2503.01361v3` [cond-mat.dis-nn], 21 Nov 2025 (Phys. Rev. X, 2025), https://arxiv.org/abs/2503.01361.

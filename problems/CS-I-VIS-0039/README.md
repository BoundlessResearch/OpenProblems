# Sample-Complexity and Information-Theoretic Distortion Lower Bounds for Predicting Optimal Dimensionality Reduction Embeddings from Intrinsic Structural Complexity Metrics

## Question

Given a finite high-dimensional dataset $X = \{x_1, \dots, x_n\} \subset \mathbb{R}^D$ sampled from a low-dimensional manifold or union of clusters, visual analytics relies on nonlinear dimensionality reduction (DR) maps $\phi : X \to \mathbb{R}^d$ (typically $d \in \{2, 3\}$) evaluated by neighborhood- or distance-preservation accuracy $A(\phi; X)$. Jeon, Park, Lee, Kim, Shin, and Seo (arXiv:2507.11984v1, IEEE VIS 2025 / TVCG) introduce structural complexity metrics $C(X)$ that predict the maximum achievable DR accuracy $\sup_{\phi \in \mathcal{F}} A(\phi; X)$ prior to running expensive hyperparameter sweeps, showing strong empirical workflow speedups. Establish rigorous theoretical guarantees connecting intrinsic dataset complexity to achievable low-dimensional visual embedding accuracy: (a) derive sharp minimax upper and lower bounds on $\sup_{\phi \in \mathcal{F}} A(\phi; X)$ in terms of computable geometric invariants (such as intrinsic doubling dimension, persistent homology betti complexity, or reach) for target dimensions $d = 2, 3$, and (b) determine the minimum subsampling complexity $m(\epsilon, \delta, C(X))$ needed to estimate the optimal achievable projection accuracy within additive error $\epsilon$ without executing the full DR optimization.

## Known

Predicting whether a 2D or 3D projection can faithfully represent a scientific dataset before costly hyperparameter search prevents misleading visual analytics in genomics, materials science, and AI interpretability. Jeon et al. (arXiv:2507.11984v1, IEEE VIS 2025 / TVCG) validate structural complexity predictors empirically, leaving sharp information-theoretic distortion bounds and sublinear predictability sample complexity open.

## Sources

- [Dataset-Adaptive Dimensionality Reduction (arXiv:2507.11984)](https://arxiv.org/abs/2507.11984)

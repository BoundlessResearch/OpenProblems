# Directional Sensitivity of Grassmannian-Frame Generalization Under Generalized Neural Collapse

## Question

Under Generalized Neural Collapse (Gao et al., arXiv:2304.08914v2), penultimate-layer class means of a deep classifier with feature dimension $d$ and $K$ classes (including the under-dimensional regime $d < K - 1$) converge to a spherical Grassmannian frame $M = [\mu_1, \dots, \mu_K] \in \mathbb{R}^{d \times K}$ that maximizes minimum pairwise angular separation on $S^{d-1}$. While Gao et al. prove a Symmetric Generalization theorem showing that class-label permutations of a fixed Grassmannian frame leave generalization invariant, their experiments reveal that distinct orthogonal rotations $Q M$ ($Q \in O(d)$) of the same Grassmannian frame produce markedly different test generalization despite identical spherical geometry and training-loss optimality. Derive a data- and architecture-aware generalization theory explaining why orthogonal rotations $Q \in O(d)$ of an optimal Grassmannian classifier frame yield substantially different test errors under SGD/Adam, characterizing the exact alignment invariants between the frame orientation $Q M$, the input-data covariance spectrum, and network inductive bias (e.g., ReLU/BatchNorm axis alignment) that determine the optimal frame orientation.

## Known

Unconstrained Feature Models predict full $O(d)$ rotational symmetry of Neural Collapse optima, yet real deep networks break rotational invariance through coordinate-wise nonlinearities and optimization dynamics. Explaining directional generalization gaps is essential for connecting Neural Collapse geometry to out-of-sample risk.

As stated in the primary source: "However, the question of why different directions of features can lead to such different generalization is still open for future investigation."

## Sources

- [A Study of Neural Collapse Phenomenon: Grassmannian Frame, Symmetry and Generalization (arXiv:2304.08914)](https://arxiv.org/abs/2304.08914)

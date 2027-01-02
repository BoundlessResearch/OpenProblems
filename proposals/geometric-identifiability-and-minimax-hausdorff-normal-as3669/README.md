# Geometric Identifiability and Minimax Hausdorff-Normal Error Bounds for Self-Supervised Sparse-View 2D Gaussian Splatting Surface Reconstruction

## Question

Feed-forward sparse-view surface reconstruction via 2D Gaussian Splatting (2DGS), exemplified by MeshSplat (Chang et al., arXiv:2508.17811v2, AAAI 2026), represents a smooth 2-manifold surface $S \subset \mathbb{R}^3$ as a union of $M$ pixel-aligned oriented 2D Gaussian surfels $\{g_i\}_{i=1}^M$ trained without 3D ground-truth supervision using multi-view photometric rendering loss, Weighted Chamfer Distance between cross-view depth projections, and monocular normal alignment. Establish rigorous geometric identifiability and minimax estimation bounds for this self-supervised 2DGS inverse problem: specifically, (1) determine necessary and sufficient conditions on the number of calibrated input views $V$, minimum baseline parallax $\beta$, surface reach (inverse maximum principal curvature $\kappa_{\max}$), and texture gradient energy ensuring that the global minimizer of the photometric-plus-Chamfer objective uniquely recovers $S$ up to resolution $\epsilon$; and (2) prove matching upper and lower minimax bounds on the expected Hausdorff distance $d_H(\hat{S}, S)$ and surface normal angular error as functions of $(V, M, \beta, \kappa_{\max})$ under bounded monocular normal bias $\delta_n$.

## Known

Sparse-view 2D Gaussian Splatting achieves rapid mesh extraction without 3D supervision, yet suffers from depth-normal ambiguity and floating surfel artifacts in low-texture or high-curvature regions. Sharp identifiability and minimax bounds would guide camera placement and regularization design.

## Sources

- [MeshSplat: Generalizable Sparse-View Surface Reconstruction via Gaussian Splatting (arXiv:2508.17811)](https://arxiv.org/abs/2508.17811)

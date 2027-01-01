# Exact Approximation-Error and Sample-Complexity Bounds for Order-Independent Neural Transmittance Estimation in 3D Gaussian Splatting

## Question

In 3D Gaussian Splatting (3DGS), rendering a pixel $p$ from $M$ overlapping 2D-projected Gaussians with opacities $\alpha_i \in [0, 1]$, colors $c_i \in [0, 1]^3$, and camera depths $z_i > 0$ requires front-to-back sorting by $z_i$ to evaluate exact accumulated transmittance $T_i = \prod_{j : z_j < z_i} (1 - \alpha_j)$ and pixel color $C(p) = \sum_{i=1}^M c_i \alpha_i T_i$. To eliminate the $O(M \log M)$ sorting bottleneck on resource-constrained hardware, Wang et al. (arXiv:2506.07069v2) propose an order-independent transmittance method that uses a lightweight multilayer perceptron (MLP) $f_\theta$ to approximate each Gaussian's transmittance $\hat{T}_i$ directly without explicit depth sorting. Characterize the tight approximation-error lower and upper bounds $\sup_{p} \|C(p) - \hat{C}_\theta(p)\|_2$ for permutation-invariant / order-independent neural transmittance estimators of width $W$, depth $L$, and parameter count $P$ as a function of the per-pixel Gaussian overlap multiplicity $M$, depth-separation margin $\delta_z$, and opacity-distribution entropy, and determine the minimum network capacity $P^*(M, \epsilon)$ and training-view sample complexity required to guarantee worst-case per-pixel rendering error at most $\epsilon$ across all novel camera viewpoints.

## Known

Eliminating per-tile depth sorting is a central algorithmic and hardware bottleneck for real-time 3DGS in AR/VR, robotics, and scientific visualization. Wang et al. (arXiv:2506.07069v2) demonstrate empirical rendering quality preservation and 1.33x-1.88x hardware speedups via MLP transmittance approximation, leaving rigorous worst-case approximation-capacity and view-generalization bounds open.

## Sources

- [Efficient 3D Gaussian Splatting with Axis-Shared Rasterization and Order-independent Transmittance (arXiv:2506.07069)](https://arxiv.org/abs/2506.07069)

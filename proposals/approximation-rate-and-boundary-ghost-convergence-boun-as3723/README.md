# Approximation-Rate and Boundary-Ghost Convergence Bounds for Bounded-Support 3D Ellipsoidal Sparse Volume Representations

## Question

ESVR (Jeon, Kim, Park, Lee, and Jeong, arXiv:2608.05564v1, IEEE VIS 2026) directly learns compact, bounded-support differentiable 3D ellipsoidal primitives over raw sparse scientific volumes with structure-aware pruning, per-primitive ray sampling, and chunk-based optimization using ghost ellipsoids for boundary context, achieving up to $10^4\times$ compression and 43-223 FPS rendering under interactive transfer functions. Establish a rigorous geometric approximation theory for bounded-support 3D ellipsoidal volumetric representations of sparse scalar fields $f : \Omega \to \mathbb{R}$ supported on a low-dimensional or $s$-sparse domain $\Omega_s \subset \mathbb{R}^3$: (1) prove tight $N$-term $L^2$ and $L^\infty$ approximation-rate bounds for $N$ bounded-support ellipsoids as a function of field smoothness and domain sparsity, together with uniform error stability under arbitrary Lipschitz transfer-function re-mapping; and (2) determine the minimum ghost-ellipsoid halo width required to guarantee seamless $C^0$/$C^1$ reconstruction continuity across chunk boundaries.

## Known

Compact differentiable geometric primitives enable interactive exploration of terascale cryo-EM, tomography, and astrophysical fluid volumes without losing transfer-function flexibility.

## Sources

- [ESVR: 3D Ellipsoid-based Sparse Volume Rendering via Structure-aware Primitive Learning and Per-primitive Ray Sampling (arXiv:2608.05564)](https://arxiv.org/abs/2608.05564)

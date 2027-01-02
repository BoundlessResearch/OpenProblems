# Worst-Case Traversal Complexity and Error-Bounded Ray-Cluster Reuse for Hybrid 3D Gaussian Ray Tracing

## Question

H2-Ray (Zhao et al., arXiv:2610.13498v1, Oct 2026) accelerates ray-traced 3D Gaussian Splatting (3DGS) via a Load-Balanced Spatial BVH (LB-SBVH), Ray-Cluster Path Reuse (RCPR) using proxy rays, and a unified Gaussian-triangle intersection engine, achieving 3.77x geometric-mean speedup over RaySplats. Establish rigorous computational-graphics guarantees for hierarchical ray tracing of $N$ anisotropic 3D Gaussian primitives with condition numbers up to $\kappa$ and opacity distribution $\alpha_i \in (0, 1]$: (1) prove tight expected and worst-case traversal-step complexity bounds for hybrid grid-BVH structures under non-uniform spatial densities and high-aspect-ratio ellipsoids; and (2) derive sharp radiometric L2/L-infinity image error bounds for proxy-ray cluster reuse as an explicit function of ray-bundle angular spread, Gaussian covariance anisotropy, and transmittance truncation threshold $\tau$.

## Known

Physically based ray tracing of 3D Gaussian representations enables differentiable inverse rendering, secondary lighting, and scientific visualization of volumetric fields, where provable accuracy-speedup trade-offs prevent visual bias.

## Sources

- [A Hybrid and Hierarchical Ray Tracing Method for Efficient 3D Gaussian Rendering (arXiv:2610.13498)](https://arxiv.org/abs/2610.13498)

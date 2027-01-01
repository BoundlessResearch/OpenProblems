# Convergence Guarantees and Sample-Complexity Bounds for Anisotropic Structure-Aware 3D Gaussian Splatting Densification

## Question

In 3D Gaussian Splatting (3DGS) for multi-view novel-view synthesis, a 3D scene is approximated by $M$ anisotropic 3D Gaussians with means, covariances, opacities, and view-dependent color coefficients optimized via differentiable alpha-blending against $V$ calibrated views. Lyu, Tewari, Chen, Leimkuhler, and Theobalt (arXiv:2604.28016v1, SIGGRAPH 2026) replace screen-space positional-gradient densification with an anisotropic structure-aware splitting criterion driven by a multi-scale structure-tensor and Laplacian scale-space per-axis frequency violation metric $\eta$ aggregated across views, achieving markedly faster empirical convergence and sharper high-frequency texture recovery. Establish rigorous theoretical approximation and optimization guarantees for anisotropic frequency-guided 3DGS densification: (a) determine the minimum primitive count $M(\epsilon, \Omega)$ and view count $V(\epsilon, \Omega)$ required to reconstruct a bandlimited or Besov-regular textured 3D surface within photometric $L_2$ error $\epsilon$ without aliasing or over-densification, and (b) prove global or local convergence-rate bounds for alternating anisotropic splitting and gradient descent under multiview visibility occlusion.

## Known

3D Gaussian Splatting has rapidly become the dominant explicit representation for real-time inverse rendering and scientific 3D reconstruction, yet adaptive densification remains almost entirely heuristic. Lyu et al. (arXiv:2604.28016v1, SIGGRAPH 2026) introduce principled multi-scale frequency-violation anisotropic splitting empirically, leaving rigorous primitive-count optimality and convergence-rate theory open.

## Sources

- [Faster 3D Gaussian Splatting Convergence via Structure-Aware Densification (arXiv:2604.28016)](https://arxiv.org/abs/2604.28016)

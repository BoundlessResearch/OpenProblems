# Non-Local Uncertainty Lower Bounds for Differentiable Rendering Pose Estimation Across Visibility Discontinuities

## Question

Consider $K$-agent camera pose estimation of a rigid pose $T \in \mathrm{SE}(3)$ from noisy rendered observations $I_k = R(T_k; \theta) + \eta_k$, where $R(\cdot; \theta)$ is a differentiable renderer over a 3D scene representation $\theta$ (such as triangular meshes, neural radiance fields, or 3D Gaussian splats) containing occlusion boundaries and silhouette visibility discontinuities. Muthukkumar (arXiv:2510.21785v1, ICCV/IROS 2025) derives a linearized local manifold render-aware Cramer-Rao covariance lower bound on $\mathrm{SE}(3)$ and fuses multi-agent Fisher information matrices, assuming local differentiability and fixed scene geometry $\theta$. Establish a tight, computable non-asymptotic and non-local uncertainty lower bound (such as a Barankin, Weiss-Weinstein, or Ziv-Zakai bound on $\mathrm{SE}(3)$) for differentiable rendering pose estimation that explicitly accounts for (a) non-differentiable visibility jumps and self-occlusion transitions across finite pose perturbations, and (b) coupled estimation uncertainty between camera pose $T$ and learned scene-representation error $\Delta \theta$, and characterize the exact signal-to-noise threshold at which the local Fisher-information Cramer-Rao bound fails to predict true multi-agent pose covariance.

## Known

Differentiable rendering bridges computer graphics, inverse vision, and autonomous multi-robot localization, where reliable pose uncertainty quantification is critical for safety-aware active view planning. Muthukkumar (arXiv:2510.21785v1, Oct 2025) establishes the local manifold Cramer-Rao lower bound for multi-agent differentiable rendering, leaving non-local occlusion-aware and coupled scene-geometry uncertainty lower bounds open.

## Sources

- [Multi-Agent Pose Uncertainty: A Differentiable Rendering Cramér-Rao Bound (arXiv:2510.21785)](https://arxiv.org/abs/2510.21785)

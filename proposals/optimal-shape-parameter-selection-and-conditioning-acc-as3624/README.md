# Optimal Shape-Parameter Selection and Conditioning-Accuracy Trade-Offs for Meshless RBF and Method-of-Fundamental-Solutions 3D Surface and Volume Reconstruction

## Question

Given a scattered 3D point cloud $X = \{x_1, \dots, x_N\} \subset \mathcal{S}$ sampled from the boundary surface $\mathcal{S} = \mathrm{bd}(\Omega)$ of an irregular bounded 3D domain $\Omega \subset \mathbb{R}^3$ with fill distance $h_X$ and separation distance $q_X$, meshless implicit reconstruction methods -- including radial basis function (RBF) interpolation, Kansa's PDE collocation method, and the Method of Fundamental Solutions (MFS) -- reconstruct $\mathcal{S}$ as a zero level set and estimate the enclosed volume $\mathrm{Vol}(\Omega)$. Li, Lei, Snead, and Chen (arXiv:2503.07644v1, Mar 2025) compare RBF, Kansa, and MFS reconstructions and propose empirical distance-based free-parameter selection heuristics that outperform classical shape-parameter tuning on irregular 3D shapes. Derive sharp a priori error bounds for both Hausdorff surface reconstruction error $d_H(\hat{\mathcal{S}}, \mathcal{S})$ and enclosed volume error $|\mathrm{Vol}(\hat{\Omega}) - \mathrm{Vol}(\Omega)|$ under non-uniform noisy point clouds as a joint function of fill distance $h_X$, shape parameter (or fictitious boundary offset in MFS), and collocation matrix condition number $\kappa(A)$, and establish an algorithmically computable, provably near-optimal parameter-selection rule that resolves the conditioning-versus-accuracy uncertainty principle for non-convex irregular 3D domains.

## Known

Meshless implicit surface and volume reconstruction from scattered 3D point clouds avoids brittle mesh generation in computational geometry, biomedical imaging, and PDE simulation, but suffers from severe ill-conditioning and heuristic shape-parameter or fictitious-boundary placement. Li et al. (arXiv:2503.07644v1) provide empirical distance criteria across RBF, Kansa, and MFS methods, leaving sharp conditioning-accuracy theory and provably optimal parameter selection for irregular 3D domains open.

## Sources

- [3D Surface Reconstruction and Volume Approximation via the meshless methods (arXiv:2503.07644)](https://arxiv.org/abs/2503.07644)

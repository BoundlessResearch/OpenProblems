# Convergence, FFT Field Approximation Thresholds, and Stability-Fidelity Pareto Frontiers for Coherent Synchronous Field-Based UMAP Optimization

## Question

1. **Interpolation-Based FFT Error Thresholds and Stationary Convergence**: For a fuzzy simplicial graph $G = (V, E, w)$ on $n$ points embedded in $\mathbb{R}^2$ under the coherent degree-weighted UMAP objective $\mathcal{L}_{\mathrm{coh}}(Y)$ with repulsive force approximated by three scalar moments on an $M \times M$ FFT interpolation grid of order $p$, determine the sharp grid-resolution and interpolation-order scaling $M(n, \varepsilon, p)$ required to guarantee $O(1/T)$ convergence to an $\varepsilon$-stationary layout (or matching the exact $O(n^2)$ pairwise repulsive gradient within relative error $\varepsilon$) without cluster collapse or boundary aliasing.
2. **Run-to-Run Stability versus Local-Global Fidelity Pareto Frontier**: Characterize the fundamental trade-off between initialization/sampling-induced layout stability (measured by Procrustes-aligned dispersion across random seeds) and joint local-neighborhood preservation plus global metric distortion for synchronous field-based UMAP versus stochastic negative-sampling UMAP, determining whether coherent synchronous repulsive evaluation strictly dominates stochastic negative sampling on the stability-fidelity Pareto frontier across multi-scale clustered manifolds or incurs an unavoidable global-distortion lower bound at fixed repulsive-to-attractive weight ratio.

## Known

Uniform Manifold Approximation and Projection (UMAP) is a foundational nonlinear dimensionality reduction and visualization algorithm for high-dimensional data, but its standard stochastic negative-sampling optimization introduces high gradient variance, run-to-run layout instability, and distorted effective repulsive weights. In `arXiv:2610.01445v1`, Chen et al. introduce ibUMAP, which replaces stochastic negative sampling with a synchronous, coherent degree-weighted repulsive field represented by three scalar moments and evaluated via interpolation-based Fast Fourier Transform (FFT) on a regular grid. Empirically, ibUMAP achieves median speedups of $3.29\times$ (unseeded) and $5.79\times$ (seeded) over `umap-learn` on CPU and $1.44\times$ over `cuML` on million-scale datasets on GPU, while exhibiting greater run-to-run stability and measurable local-global fidelity trade-offs.

This field-based reformulation exposes two fundamental open theoretical problems in visualization layout optimization:

## Sources

- [ibUMAP: Coherent and Scalable Field Evaluation for UMAP Optimization (arXiv:2610.01445)](https://arxiv.org/abs/2610.01445)

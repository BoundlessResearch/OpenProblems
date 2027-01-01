# Discontinuity, Stability, and Sample-Complexity Bounds for Spectral Canonicalization in S_n x SE(3)-Symmetric Molecular Diffusion

## Question

Consider 3D molecular graph generation over $n$-atom configurations $X \in \mathbb{R}^{n \times 3}$ invariant under the symmetry group $G = S_n \times SE(3)$. In canonical diffusion on quotient spaces $\mathcal{X}/G$ (Zhou et al., arXiv:2602.15022v1, CanonFlow), a canonicalization map $\Phi: \mathcal{X} \to \mathcal{X}$ projects each molecule to a canonical pose and atom ordering via geometric spectral coordinates, an unconstrained diffusion or flow-matching model is trained on the canonicalized distribution $\Phi_{\#} p$, and a random $g \sim \mathrm{Unif}(G)$ is applied at sampling time. However, spectral canonicalization maps are inherently discontinuous near symmetry-degenerate molecular strata (where principal-axis eigenvalues collide or graph-Laplacian eigenspaces have multiplicity $> 1$, causing sign flips and permutation jumps). Establish sharp Wasserstein or total-variation approximation and sample-complexity bounds for canonical diffusion and flow matching as a function of the probability mass near the spectral-degeneracy locus $\Sigma_{\mathrm{deg}} \subset \mathcal{X}/G$, and determine the exact statistical regime in which canonicalization with unconstrained denoisers strictly dominates $G$-equivariant diffusion models.

## Known

Breaking architectural equivariance via quotient-space canonicalization yields major speed and few-step generation gains on 3D drug-like molecular benchmarks such as GEOM-DRUG, but the statistical price of canonicalization discontinuities near symmetric conformations remains unquantified.

## Sources

- [Rethinking Diffusion Models with Symmetries through Canonicalization with Applications to Molecular Graph Generation (arXiv:2602.15022)](https://arxiv.org/abs/2602.15022)

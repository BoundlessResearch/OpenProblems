# Asymptotic Fill-In and Parallelism Trade-Off Bounds for Patch-Quotient Sparse Matrix Permutations on Irregular Surface and Volumetric Meshes

## Question

Motivated by Zarebavami et al. (ACM SIGGRAPH 2026, arXiv:2602.00898v2), which accelerates mesh-based direct sparse Cholesky solvers by up to 6.27x on CPUs and GPUs by relaxing strict nested-dissection separator optimality via patch-level local orderings combined with a compact quotient-graph separator ordering, formalize the ordering-time versus factorization-work trade-off for sparse symmetric positive-definite matrices supported on $n$-vertex planar triangle meshes and 3D tetrahedral meshes of bounded aspect ratio. Given a patch-size parameter $p$ and quotient-graph contraction ratio $\gamma$, derive tight upper and lower bounds on both the Cholesky fill-in $\mathrm{nnz}(L)$ and the elimination-tree critical-path height (parallel span) relative to optimal nested dissection, and identify the exact threshold in $(p, \gamma)$ beyond which relaxed patch-quotient orderings incur super-constant fill-in overhead on adaptive meshes with graded element sizes.

## Known

Direct sparse linear solvers underpin interactive geometry processing, elastodynamics simulation, and finite-element PDE pipelines where ordering latency often dominates total solve time on dynamic meshes.

## Sources

- [Fast Sparse Matrix Permutation for Mesh-Based Direct Solvers (arXiv:2602.00898)](https://arxiv.org/abs/2602.00898)

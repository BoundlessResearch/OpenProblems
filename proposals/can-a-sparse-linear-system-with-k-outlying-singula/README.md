# Can a sparse linear system with $k$ outlying singular values be solved in $\tilde O(k^\omega+\mathrm{nnz}(A)\kappa)$ arithmetic operations?

## Question

Let $A\in\mathbb R^{n\times n}$ define an $(n,k,0,\kappa)$ system: at most $k$ of its singular values lie above a bulk whose condition number is $\kappa=\sigma_{k+1}/\sigma_n$, and $b\in\mathbb R^n$. Is there an algorithm in the Real-RAM arithmetic model (with sparse COO input and indirect addressing) that solves $Ax=b$ to high accuracy (relative residual $\le\varepsilon$) using $\tilde O\!\left(k^\omega+\mathrm{nnz}(A)\,\kappa\right)$ arithmetic operations, where $\omega$ is the matrix-multiplication exponent, $\mathrm{nnz}(A)$ is the number of nonzero entries, and $\tilde O$ hides factors polylogarithmic in $n$, $\kappa$ and $1/\varepsilon$? The point is to decouple the $k$-dimensional outlier deflation ($k^\omega$) from the per-matrix-vector sparsity cost ($\mathrm{nnz}(A)\,\kappa$).

## Known

Posed by M. Dereziński as Problem 2.5 in Amsel et al. (Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop, arXiv:2602.05394v3, Complexity and Linear Algebra program, Fall 2025), quoted verbatim: "Can we solve an $(n,k,0,\kappa)$ linear system $Ax=b$ to high accuracy using $\tilde O(k^\omega+\mathrm{nnz}(A)\kappa)$ arithmetic operations?" Classical Krylov methods (conjugate gradient / LSQR) require about $O(\mathrm{nnz}(A)(k+\kappa))$ operations, and deflation-style variants about $O(\mathrm{nnz}(A)\kappa+nk^2)$; neither reaches the decoupled $k^\omega+\mathrm{nnz}(A)\kappa$ target. Dereziński, Musco, and Yang (arXiv:2405.05865, Theorem 1.1) achieve $\tilde O(n^{2.065}+k^\omega)$ for dense linear systems (with no $\kappa$ factor, though with a dense $n^{2.065}$ term rather than $\mathrm{nnz}(A)\kappa$), while Dereziński and Yang (arXiv:2312.08893, STOC 2024) achieve $\tilde O((n^2+nk^{\omega-1})\log(1/\varepsilon))$; neither reaches the sparse $\tilde O(k^\omega+\mathrm{nnz}(A)\kappa)$ target, nor does arXiv:2507.11724. The same Simons report is the source of the Gaussian dense linear-solve question (CS-F-SCI-0040, Problem 2.8) and the nonnormal dominant-eigenvalue question (Problem 3.9), both distinct from this one. arXiv searches in December 2026 found no resolution.

## Sources

- [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/abs/2602.05394)

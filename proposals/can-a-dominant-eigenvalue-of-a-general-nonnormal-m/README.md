# Can a dominant eigenvalue of a general nonnormal matrix be approximated with $\mathrm{poly}(\log(n\kappa),1/\epsilon)$ matrix-vector products?

## Question

Let $A\in\mathbb C^{n\times n}$ be diagonalizable with eigenvector condition number $\kappa_V$ and eigenvalues ordered so that $|\lambda_1|$ is largest. Is there an algorithm that uses $\mathrm{poly}(\log(n\kappa_V),1/\epsilon)$ matrix-vector products with $A$ and returns $\lambda$ so that $|\lambda-\lambda'|\le\epsilon|\lambda_1|$, where $\lambda'$ is any eigenvalue of $A$ with $|\lambda'|\ge(1-\epsilon)|\lambda_1|$ (with success probability at least $2/3$)?

## Known

Posed by R. Shah as Problem 3.9 in Amsel et al. (Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop, arXiv:2602.05394v3, Complexity and Linear Algebra program, Fall 2025). Standard Krylov / power methods and known analyses degrade with the nonnormality (condition number $\kappa_V$); related work (arXiv:2410.21919, arXiv:2602.04842) gives only lower bounds for matrix-vector query models, and no polylogarithmic upper bound is known for the nonnormal dominant-eigenvalue problem. The same Simons report is the source of the Gaussian linear-solve question (CS-F-SCI-0040) and the cubic-time diagonalization question (CS-F-SCI-0033). arXiv searches in December 2026 found no resolution.

In the primary source ([arXiv:2602.05394](https://arxiv.org/abs/2602.05394)), the authors state verbatim: "This document presents a series of open questions arising in matrix computations, i.e., the numerical solution of linear algebra problems."

## Sources

- [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/abs/2602.05394)

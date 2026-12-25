# What is the complexity of computing a minimum-size computation-friendly matrix factorization $A=P(I-Q)^{-1}T+T'$?

## Question

A computation-friendly factorization of an $m\times n$ Boolean matrix $A$ is $A=P(I-Q)^{-1}T+T' $ over $\mathbb Z$, where $Q$ is strictly upper-triangular (so $(I-Q)^{-1}=\sum_{t\ge0}Q^t$ is a finite sum) and the size is the total number of nonzeros $\mathrm{nnz}(P)+\mathrm{nnz}(Q)+\mathrm{nnz}(T)+\mathrm{nnz}(T')$. Can the decision problem "does $A$ admit such a factorization of size at most $k$?" (equivalently, computing the minimum size) be solved in polynomial time, or is it intractable?

## Known

Navarro, "Computation-Friendly Compression of Matrices: Speeding up Linear and Boolean Algebra" (arXiv:2610.35362v2, 2026), is a survey that, per its abstract, studies "the size of the smallest factorization: worst-case bounds, separations from each family, and parallelism" and closes "with a cross-family comparison and a list of open problems". Its open-problems list (Section 9) records that, for the sparse straight-line factorization $A=P(I-Q)^{-1}T+T'$ (whose size can be logarithmically smaller than a biclique cover), the complexity of computing the minimum size, its approximability, and the minimum depth for a given size remain open. The nearest site entry, CS-E-DB-0048 (size of union-product circuits for join results), concerns a related but distinct circuit model. arXiv and web searches (December 2026) found no resolution.

## Sources

- [Computation-Friendly Compression of Matrices: Speeding up Linear and Boolean Algebra](https://arxiv.org/abs/2610.35362)

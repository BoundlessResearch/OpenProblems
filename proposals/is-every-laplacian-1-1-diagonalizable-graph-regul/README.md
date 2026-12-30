# Is every connected Laplacian $\{-1,1\}$-diagonalizable graph regular?

## Question

A finite simple graph $G$ on $n$ vertices with Laplacian $L=D-A$ is Laplacian $\{-1,1\}$-diagonalizable if there are an invertible $n\times n$ matrix $P$ with all entries in $\{-1,1\}$ and a diagonal matrix $\Lambda$ with $LP=P\Lambda$. Must every **connected** such graph be regular?

## Known

Johnston and Plosker (arXiv:2308.15611v2, Section 6) write: "All $\{-1,1\}$-diagonalizable graphs that we have found are regular. Are they indeed all regular?" They note that [Barik, Fallat, Kirkland 2011, Theorem 5] proves it for Hadamard-diagonalizable graphs (where $P$ has orthogonal columns), but it is unclear whether that proof works without orthogonality. Without connectedness, the unconstrained question from Section 6 of `arXiv:2308.15611v2` (published in *Linear Algebra Appl.* 704 (2025), 309–339) is **false**: the disconnected 24-vertex graph $(K_4 \square K_4) \sqcup K_{4,4}$ has degrees 6 and 4 yet is Laplacian $\{-1,1\}$-diagonalizable (pairing $\{-1,1\}$-eigenvectors for the shared nonzero eigenvalues $\{4, 8\}$). For **connected** graphs, the general $\{-1,1\}$ case remains open. The 2026 follow-up of Johnston, Plosker and Varona (arXiv:2607.06336) proves regularity only for bipartite $\{-1,0,1\}$-diagonalizable graphs, a different class, so it does not settle the question. Nearest site entry CS-F-SCI-0010 is a different graph conjecture.

## Sources

- [Laplacian $\{-1,0,1\}$- and $\{-1,1\}$-diagonalizable graphs](https://arxiv.org/abs/2308.15611)
- [Enumeration of Laplacian integral and {-1,0,1}-diagonalizable graphs](https://arxiv.org/abs/2607.06336)

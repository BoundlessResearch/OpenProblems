# Does an $n\times n$ $\{-1,0,1\}$-matrix with nonzero mutually orthogonal columns and an all-ones column exist exactly for $n\in\{1,2\}\cup4\mathbb Z_+$?

## Question

Call an $n\times n$ matrix $P$ with entries in $\{-1,0,1\}$ admissible if its columns are nonzero, pairwise orthogonal, and at least one column is the all-ones vector $\mathbf 1$. Is it true that, for every positive integer $n$, an admissible $n\times n$ matrix exists if and only if $n\in\{1,2\}\cup\{4k:k\in\mathbb Z_+\}$?

## Known

Johnston and Plosker (arXiv:2308.15611v2, Conjecture 2) state: "The (equivalent) statements of Theorem 3 hold if and only if $n\in\{1,2\}\cup\{4k:k\in\mathbb{Z}_{+}\}$" and note that "Both the 'if' and 'only if' directions of this conjecture are unsolved." Statement (a) of their Theorem 3 is exactly the admissible-matrix condition, which is equivalent to the complete graph $K_n$ having $\{-1,0,1\}$-bandwidth $1$. They call the conjecture "a natural variant of the well-known Hadamard conjecture": a Hadamard matrix of order $4k$ gives an example, so the "if" direction for $4\mid n$ follows from the Hadamard conjecture and is known whenever a Hadamard matrix of order $n$ exists. The conjecture was posed on MathOverflow, and Alekseyev, Bogdanov and Tikhomirov proved it for $n\le20$, for $n=p^k$ and for $n=2p^k$ with $p$ an odd prime. The 2026 follow-up of Johnston, Plosker and Varona (arXiv:2607.06336) only extends enumerations (to prime order $\le23$) and does not resolve it. Nearest site entry CS-F-SCI-0010 concerns a different graph-complement conjecture. A web search in December 2026 found only an unverified AI-annotated mirror of the MathOverflow thread, and no confirmed resolution.

## Sources

- [Laplacian $\{-1,0,1\}$- and $\{-1,1\}$-diagonalizable graphs](https://arxiv.org/abs/2308.15611)
- [Enumeration of Laplacian integral and {-1,0,1}-diagonalizable graphs](https://arxiv.org/abs/2607.06336)

# Exact Bilinear Tensor Rank of 3x3 Matrix Multiplication over Characteristic-Zero Fields and Classification of 23-Multiplication Schemes

## Question

Let $\langle 3, 3, 3 \rangle \in K^9 \otimes K^9 \otimes K^9$ be the $3 \times 3$ matrix multiplication tensor over a field $K$ of characteristic zero (such as $K = \mathbb{Q}, \mathbb{R}$, or $\mathbb{C}$), whose tensor rank $R_K(\langle 3, 3, 3 \rangle)$ equals the minimum number of noncommutative bilinear multiplications required to compute the product of two $3 \times 3$ matrices. Laderman (1976) gave a 23-multiplication scheme, and Heule, Kauers, and Seidl (arXiv:1903.11391v2) used SAT-based local search to discover thousands of inequivalent 23-multiplication schemes. While subsequent 2026 computer-assisted work (arXiv:2610.11823) settled the binary and integer coefficient cases by proving $R_{\mathbb{F}_2}(\langle 3,3,3 \rangle) = R_{\mathbb{Z}}(\langle 3,3,3 \rangle) = 23$, the rank over fields of characteristic zero remains bracketed between Blaser's lower bound $19$ and Laderman's upper bound $23$. Determine the exact tensor rank $R_K(\langle 3, 3, 3 \rangle) \in \{19, 20, 21, 22, 23\}$ over $\mathbb{Q}$ (and over $\mathbb{R}$ and $\mathbb{C}$), specifically whether any bilinear scheme with fewer than 23 multiplications exists in characteristic zero, and classify the orbits of minimal-rank schemes under the de Groote symmetry group.

## Known

Determining the exact bilinear rank of $3 \times 3$ matrix multiplication is a landmark problem in algebraic complexity, numerical linear algebra, and automated discovery of fast algorithms (spanning SAT search and reinforcement learning). Even after the 2026 resolution over $\mathbb{F}_2$ and $\mathbb{Z}$, the characteristic-zero rank in $\{19, 20, 21, 22, 23\}$ and the classification of inequivalent schemes remain open.

As stated in the primary source: "Since then, some more such schemes were proposed, but it remains open how many there are and whether there exist schemes with fewer than 23 multiplications."

## Sources

- [Local Search for Fast Matrix Multiplication (arXiv:1903.11391)](https://arxiv.org/abs/1903.11391)

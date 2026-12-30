# Matrix-Multiplication Optimality of Rectangular Rank Computation and Approximate Linear Systems

## Question

Let $\omega \ge 2$ denote the matrix-multiplication exponent. Given a rectangular integer matrix $A \in \mathbb{Z}^{m \times n}$ with $1 \le m \le 2n$ and entries bounded by $|A_{i,j}| \le n$, its exact rank over $\mathbb{Q}$ can be computed in randomized time $\tilde{O}(n^\omega)$ using fast matrix multiplication (Ibarra–Moran–Hui / Cheung–Kwok–Lau).

Is $O(n^{\omega - o(1)})$ optimal for exact rectangular rank computation in the randomized Word-RAM model? Specifically, if there exists a randomized bounded-error ($\ge 2/3$) Word-RAM algorithm computing the exact rank of $m \times n$ ($1 \le m \le 2n$) bounded-entry integer matrices in time $O(n^{p/q})$ (for rational $p/q \ge 2$), does it follow that for every $\delta = a/b > 0$ there is a randomized bounded-error Word-RAM algorithm multiplying two $n \times n$ bounded-entry integer matrices in time $O(n^{p/q + a/b})$?

## Known

Mitali Bafna and Nikhil Vyas (*Optimal Fine-grained Hardness of Approximation of Linear Equations*, ICALP 2021, arXiv:2106.13210) proved a fine-grained reduction from computing the exact rank of $n \times O(n)$ matrices to finding $\varepsilon$-approximate solutions (in $\ell_p$ / $\ell_2$ norm) to dense linear systems $Ax = b$, even when $\varepsilon = 1 - 1/\operatorname{poly}(n)$. Consequently, under the conjecture that $O(n^\omega)$ is optimal for rectangular matrix rank computation (no $O(n^{\omega - \delta})$ algorithm exists for any $\delta > 0$), approximating dense linear systems also requires $\tilde{\Omega}(n^\omega)$ time.

From the abstract of arXiv:2106.13210: "The current best algorithms for solving dense linear systems reduce the problem to matrix multiplication, and run in time $O(n^{\omega})$."

## Lean statement

Formalized standalone in `TC1087.lean` as `DriveCurated.Batch207.TC1087.MatrixRankMatrixMultiplicationOptimality` against Mathlib `v4.36.0`, inlining the `WordRAMInstr`..`runWordRAM` machine model with logarithmic word bit-width `logWordBits`. Defines bounded-entry integer matrices `BoundedEntries`, offset encodings `encodeRectIntMatrix` and `encodeSquarePair`, randomized bounded-error ($\ge 2/3$) Word-RAM time complexity classes `RandWordRAMRankInExp` (comparing against Mathlib's `Matrix.rank (A.map (Int.cast : ℤ → ℚ))`) and `RandWordRAMMatMulInExp`, and four proved sanity theorems (`boundedEntries_mul_abs_le`, `matrix_rank_le_cols`, `offset_entry_nonneg`, `logWordBits_pos`).

## Sources

- [Optimal Fine-grained Hardness of Approximation of Linear Equations (Bafna and Vyas, 2021)](https://arxiv.org/abs/2106.13210)

# Optimal Locality-Sensitive Hashing Exponent in Hyperbolic Space

## Question
For $c$-approximate nearest-neighbor search in $d$-dimensional hyperbolic space $\mathbb{H}^d$ ($d \ge 2$) via $(r, cr, p_1, p_2)$-locality-sensitive hashing (LSH), what is the optimal LSH exponent $\rho = \frac{\log(1/p_1)}{\log(1/p_2)}$ as a function of the approximation factor $c > 1$? In particular, can the gap between the upper bound $O(1/c)$ and the lower bound $\Omega(1/c^2)$ be closed?

## Known

From the source abstract (DOI:10.4230/LIPIcs.SoCG.2026.39):

> "For a metric space (X, d), a family ℋ of locality sensitive hash functions is called (r, cr, p₁, p₂) sensitive if a randomly chosen function h ∈ ℋ has probability at least p₁ (at most p₂) to map any a, b ∈ X in the same hash bucket if d(a, b) ≤ r (or d(a, b) ≥ cr)."

Deng, Gao, Lu, Luo, and Xin (SoCG 2026) gave the first native LSH constructions in hyperbolic space, achieving $\rho \le 1/c$ in $\mathbb{H}^2$ via hyperplane rounding and $\rho \le 1.59/c$ in $\mathbb{H}^d$ ($d \ge 3$) via dimension reduction to $\mathbb{H}^2$. Via local isometry from Euclidean lower bounds, they also established $\rho \ge 1/c^2 - o_d(1)$. Closing the quadratic gap between $O(1/c)$ and $\Omega(1/c^2)$ remains open.

## Sources
- Chengyuan Deng, Jie Gao, Kevin Lu, Feng Luo, and Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", SoCG 2026, LIPIcs Vol. 367, Article 39. https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.39/LIPIcs.SoCG.2026.39.pdf

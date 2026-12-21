# Bérczi–Liu–Reis–Tarnawski Conjecture 5: is prefix-constrained matroid-basis discrepancy bounded by a universal constant?

## Question

Let $M$ be a matroid on $[n]$ with nonnegative weights $w\in\mathbb{R}_{\ge0}^n$, and let $x$ lie in the base polytope $P(M)$ (the convex hull of indicator vectors of bases). Is there a universal constant $C>0$, independent of everything including $n$, such that for every such $M$, $w$ and $x$ there is a basis $B$ of $M$ with $\bigl|\sum_{i\le t} w_i(\mathbf{1}[i\in B]-x_i)\bigr|\le C\cdot\max_i w_i$ for every prefix length $t$?

## Known

Bérczi, Liu, Reis and Tarnawski, "Weighted Equitability and Matroid-Constrained Discrepancy" (arXiv:2608.13983, August 2026), Conjecture 5. The abstract confirms they "formulate a conjecture on prefix-constrained matroid bases and prove a discrepancy bound $O(\log n)$"; they also obtain $C=1$ for binary weights and for uniform matroids, but the universal-constant case is open, with no 2025–2026 resolution found. It sits in the Beck–Fiala / Komlós discrepancy line. It is distinct from the site entries CS-F-OPT-0014 and CS-F-OPT-0012 (prefix Komlós for unit vectors in $\mathbb{R}^d$), which are not matroid-constrained. The problem also fits combinatorics.

## Sources

- [Weighted Equitability and Matroid-Constrained Discrepancy](https://arxiv.org/abs/2608.13983)

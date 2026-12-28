# Sun Power-Ordering Conjecture on Finite Subsets of Groups Without Small Torsion

## Question

Let $n \ge 1$ be a positive integer and let $G$ be a group (not necessarily finite or abelian) containing no element of exact multiplicative order among $2, 3, \dots, n + 1$.

For every $n$-element subset $A \subseteq G$ with $|A| = n$, is it always possible to enumerate $A = \{a_1, a_2, \dots, a_n\}$ such that the powers
$$a_1,\, a_2^2,\, a_3^3,\, \dots,\, a_n^n$$
are pairwise distinct?

## Known

Zhi-Wei Sun posed this question as **Conjecture 4.1** in *On permutations of $\{1, \dots, n\}$ and related topics* (`arXiv:1811.10503v6`, *J. Algebraic Combin.* 2021): *"Let $n$ be a positive integer, and let $G$ be a group containing no element of order among $2, \dots, n+1$. Then, for any $A \subseteq G$ with $|A| = n$, we may write $A = \{a_1, \dots, a_n\}$ with $a_1, a_2^2, \dots, a_n^n$ pairwise distinct."* It also appears in the Kourovka Notebook as **Problem 20.100**.

In the same paper (Theorem 1.4 & Remark 4.1), Sun established the conjecture for all $n \le 3$ in arbitrary groups, for all $n \ge 1$ when $G$ is a torsion-free abelian group, and verified cyclic groups $\mathbb{Z}/m\mathbb{Z}$ computationally for $n = 4, \dots, 9$ up to bounded $m$. Recently, Dingying Ma (*On Distinct Powers in Finite Groups*, `arXiv:2611.13582v1`, November 2026) proved the conjecture for finite groups with $n = 4, 5, 6$ (combining collision counting with finite-field assignment reductions and exhaustive checks) as well as for arbitrary $n$ whenever no four elements of $A$ generate the same cyclic subgroup (and for finite groups of order $> n!$). As noted in Section 9 of `arXiv:2611.13582`, the conjecture remains open for finite groups with $n \ge 7$ and for general (infinite or non-abelian) groups with $n \ge 4$. (Note: a December 19, 2026 preprint by Haobo Ma and Wenlin Zhang, `doi:10.5281/zenodo.25425279`, claims to settle the $n = 7$ finite-group case, leaving finite $n \ge 8$ and general $n \ge 4$ open.)

## Lean statement

Formalized in `Statement.lean` as `DriveCurated.Batch185.FM566.SunPowerOrderingConjecture`, adapted cleanly for Lean `v4.36.0` / Mathlib `v4.36.0` (generalizing `HasExactOrder` to `{G : Type*}`, fixing `g ^ j != 1` to `g ^ j ≠ 1`, with zero free fields). Includes four proved sanity theorems: `not_hasExactOrder_one`, `sunPowerOrdering_one` (the `n = 1` base case for every group), `multiplicative_zmod5_no_small_order` (showing `Multiplicative (ZMod 5)` avoids orders `2..4`), and `multiplicative_zmod5_pair_example` (verifying a concrete 2-element subset in `Multiplicative (ZMod 5)`).

## Sources

- [On permutations of {1, ..., n} and related topics (Sun, J. Algebraic Combin. 2021)](https://arxiv.org/abs/1811.10503)
- [On Distinct Powers in Finite Groups (Ma, 2026)](https://arxiv.org/abs/2611.13582)

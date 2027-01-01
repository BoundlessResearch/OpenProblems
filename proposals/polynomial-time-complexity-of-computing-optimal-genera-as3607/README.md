# Polynomial-Time Complexity of Computing Optimal Generalized Binary Split Trees

## Question

Given $n$ linearly ordered database keys $k_1 < k_2 < \dots < k_n$ with nonnegative successful-search weights $p_1, \dots, p_n$ (and optionally unsuccessful-search weights $q_0, \dots, q_n$), a generalized binary split tree (GBST) is a binary search structure in which each internal node stores both an equality-test key $e$ (any key remaining in its subproblem) and a split key $s$ that partitions the remaining keys into left ($< s$) and right ($> s$) subtrees whenever the equality test fails, with the goal of minimizing expected comparison cost. Chrobak, Golin, Munro, and Young (arXiv:1901.03783v4, Acta Informatica 2022) refute the long-standing polynomial-time dynamic programming algorithm of Huang and Wong (1984) by exhibiting counterexample weight distributions where the optimal GBST violates the assumed subproblem-decomposition property. Determine whether an exact minimum-cost generalized binary split tree can be computed in time polynomial in $n$, or prove that optimal GBST construction is NP-hard.

## Known

Optimal static search-tree indexing under skewed query workloads underpins database key-value stores and dictionary compression, and generalized binary split trees decouple high-frequency equality checks from range splits. After Chrobak, Golin, Munro, and Young (arXiv:1901.03783v4) invalidated Huang and Wong's 1984 algorithm, subsequent work on two-way-comparison search trees (arXiv:2302.09692v2, Jan 2025) confirmed that polynomial-time exact computation of optimal generalized binary split trees remains open.

As stated in the primary source: "Thus, it remains open whether such trees can be computed in polynomial time."

## Sources

- [On Huang and Wong's Algorithm for Generalized Binary Split Trees (arXiv:1901.03783)](https://arxiv.org/abs/1901.03783)

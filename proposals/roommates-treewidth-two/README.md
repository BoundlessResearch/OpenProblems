# Is finding two edge-disjoint stable roommates matchings fixed-parameter tractable in treewidth alone?

## Question

An undirected graph specifies mutually acceptable partners. Each vertex strictly ranks its neighbors and prefers each to being unmatched. A matching is stable if no edge outside it has both endpoints preferring each other to their assignments. Decide whether two distinct stable matchings exist that have no common edge, both tested against the entire graph.

Writing $w$ for treewidth of the acceptability graph and $N$ for input length, can this decision problem be solved in time $f(w)N^{O(1)}$ for a computable $f$, with no list-length restriction? A parameterized hardness result excluding such an algorithm under standard assumptions would also settle the tractability question conditionally.

## Known

The source obtains fixed-parameter tractability with both treewidth and maximum list length, and XP time in treewidth alone. Its appendix explains the restriction imposed by alternating cycles on the two partners of a vertex.

This asks about an exact decision problem with the requested family size fixed at two. Even a constant-factor approximation to the maximum packing size would not generally distinguish one from two. Long rankings at a small separator are the missing case.

## Sources

- [Edge-Disjoint Stable Matchings in the Stable Roommates Problem: A Complexity Dichotomy](https://arxiv.org/abs/2612.40845), arXiv:2612.40845 (2026), Section 6.2 and Appendix H, Remark 2.

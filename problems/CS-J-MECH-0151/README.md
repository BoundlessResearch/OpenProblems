# Is there a constant-factor approximation for packing edge-disjoint stable roommates matchings?

## Question

An undirected acceptability graph has at least one edge. Each vertex strictly ranks its neighbors above being unmatched. A matching is stable if no unused edge has both endpoints preferring each other to their current assignments. Let OPT be the maximum number of pairwise edge-disjoint stable matchings of this same instance, zero if none exists.

Does a polynomial-time algorithm return at least $\mathrm{OPT}/C$ such matchings for some absolute constant $C$? Every matching must be stable in the original graph, including with respect to edges used by other matchings.

## Known

The paper rules out approximation factors below three unless P equals NP. Its upper bound depends on maximum list length and graph treewidth. A single stable matching, when one exists, does not yield a universal constant by that argument.

This asks whether repeated assignments can avoid reusing partnerships while remaining stable against the full preference lists. Deleting used edges changes the blocking condition, so repeated ordinary stable matching is insufficient.

## Sources

- [Edge-Disjoint Stable Matchings in the Stable Roommates Problem: A Complexity Dichotomy](https://arxiv.org/abs/2612.40845), arXiv:2612.40845 (2026), open problems following the algorithmic results, Theorems 20 and 23.

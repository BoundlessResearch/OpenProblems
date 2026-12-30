# Can a prescribed matching be made popular at minimum adjacent-swap cost in polynomial time?

## Question

Given a finite undirected graph, strict neighbor rankings and a matching $M$, each vertex prefers any neighbor to being unmatched. Between two matchings a vertex votes for its better assignment and abstains on equality. A matching is popular if no rival receives strictly more votes in their head-to-head comparison.

Allow a step to exchange two consecutive neighbors in a single ranking at unit cost, leaving acceptability fixed. What is the complexity of deciding whether at most $B$ steps can make $M$ popular? This takes the fixed per-swap price in the source question to be one, equivalently measuring total adjacent-swap distance.

## Known

The source studies paying once per modified vertex for an arbitrary permutation, which is NP-hard even in bipartite instances. That result cannot be applied simply by counting changed vertices: moving a matched partner past several better alternatives may now consume several units.

An efficient inverse algorithm would measure how robust a specified assignment is to local preference corrections. Each swap may change how a vertex votes against many different challengers.

## Sources

- [How to secure general acceptance for a matching? - Inverse Popular Matchings](https://arxiv.org/abs/2612.33581), arXiv:2612.33581 (2026), Section 5, first question on consecutive swaps.

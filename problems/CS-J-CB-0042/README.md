# Does a broom tree minimise the universal phylogenetic tree-balance index $J^1$ among leafy trees with no unary nodes (Conjecture 5)?

## Question

For a rooted leafy tree $T$ in which every internal node has outdegree at least two and each leaf has unit size, let $S_i = S_i^*$ be the number of leaves below internal node $i$, let $d_i$ be its outdegree, and define the universal tree-balance index $J^1(T)=\bigl(\sum_i S_i W_i\bigr)/\bigl(\sum_i S_i\bigr)$ where $W_i=\sum_{j\in C(i)}-\frac{S_j}{S_i}\frac{\log(S_j/S_i)}{\log d_i}$ is the normalised Shannon entropy of the children's leaf shares. A broom tree is a binary caterpillar stem ending in a star. Is it true that, among all leafy trees with a fixed number $n$ of equally sized (unit-size) leaves and no unary nodes, a broom tree minimises $J^1$?

## Known

Manojlović, Ahmed, Viossat and Noble ("Expected and minimal values of a universal tree balance index", arXiv:2507.08615, July 2025) pose this as Conjecture 5: "Among leafy trees with a given number of equally sized leaves and no nodes of outdegree 1, the tree that minimizes $J^1$ is a broom tree." For strictly bifurcating trees the caterpillar minimises $J^1$, but with multifurcations allowed the caterpillar is no longer optimal from $n=6$ leaves on and a broom tree takes over. The conjecture has been verified exhaustively for all $n\le 12$ leaves and is open in general; no 2026 proof is known. The accompanying Lean 4 formalization matches equations (4)–(5) and the closed-form broom-tree formula (eq. 12) of arXiv:2507.08615v1.

## Sources

- [Expected and minimal values of a universal tree balance index](https://arxiv.org/abs/2507.08615)

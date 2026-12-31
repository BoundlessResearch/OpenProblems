# Linial's Generalized Gallai–Milgram and Gallai–Hasse–Roy–Vitaver Digraph Conjectures

## Question

Let $D = (V, A)$ be a finite loopless digraph with underlying undirected graph $U(D)$, and let $k \ge 1$ be a positive integer.

1. **Path-partition $k$-norm vs. partial $k$-colorings (Linial's Conjecture, 1981):** For a partition $\mathcal{P}$ of $V(D)$ into vertex-disjoint directed paths, define its $k$-norm by $|\mathcal{P}|_k = \sum_{P \in \mathcal{P}} \min(|V(P)|, k)$, and let $\pi_k(D) = \min_{\mathcal{P}} |\mathcal{P}|_k$. Let $\alpha_k(D)$ be the maximum number of vertices covered by $k$ pairwise disjoint stable sets (independent sets in $U(D)$). Does $\pi_k(D) \le \alpha_k(D)$ hold for every finite digraph $D$ and every $k \ge 1$?

2. **Coloring $k$-norm vs. path $k$-packs (Linial's Dual Conjecture, 1981):** For a proper vertex coloring $\mathcal{C}$ of $U(D)$ (a partition of $V(D)$ into stable sets), define its $k$-norm by $|\mathcal{C}|_k = \sum_{S \in \mathcal{C}} \min(|S|, k)$, and let $\chi_k(D) = \min_{\mathcal{C}} |\mathcal{C}|_k$. Let $\lambda_k(D)$ be the maximum number of vertices covered by at most $k$ vertex-disjoint directed paths in $D$. Does $\chi_k(D) \le \lambda_k(D)$ hold for every finite digraph $D$ and every $k \ge 1$?

> "In 1981, Linial proposed two generalizations of Gallai-Milgram and Gallai-Hasse-Roy-Vitaver results using a positive integer $k$ as a measure of optimality for the path partition and the coloring, respectively. These generalizations have led to two conjectures that remain open. Using the same strategy of replacing stable sets by induced acyclic subdigraphs, we prove relaxations of both conjectures."
> — Caroline A. de Paula Silva, Cândida Nunes da Silva, and Orlando Lee, *Orthogonality between acyclic subdigraphs and paths in digraphs* (`arXiv:2603.17115v2`, Abstract & Section 1 Conjectures 1.3 and 1.4).

The formalization in [TC1162.lean](../../Boundless/Problems/Curated/TC1162.lean) defines finite loopless digraphs [`FinDigraph`](../../Boundless/Problems/Curated/TC1162.lean#L43), stable sets [`FinDigraph.IsStable`](../../Boundless/Problems/Curated/TC1162.lean#L53), directed paths [`FinDigraph.IsDirPath`](../../Boundless/Problems/Curated/TC1162.lean#L58), path partitions and their $k$-norm [`pathPartitionNorm`](../../Boundless/Problems/Curated/TC1162.lean#L71), partial $k$-colorings [`FinDigraph.IsPartialColoring`](../../Boundless/Problems/Curated/TC1162.lean#L75), proper colorings and their $k$-norm [`coloringNorm`](../../Boundless/Problems/Curated/TC1162.lean#L87), and path $k$-packs [`FinDigraph.IsPathPack`](../../Boundless/Problems/Curated/TC1162.lean#L92). It states [`LinialPathPartitionConjecture`](../../Boundless/Problems/Curated/TC1162.lean#L101), [`LinialDualColoringConjecture`](../../Boundless/Problems/Curated/TC1162.lean#L112), and their conjunction [`LinialDigraphConjectures`](../../Boundless/Problems/Curated/TC1162.lean#L120), with concrete sanity checks [`sanity_C3_linial1`](../../Boundless/Problems/Curated/TC1162.lean#L148) and [`sanity_C3_linial2`](../../Boundless/Problems/Curated/TC1162.lean#L179) on the directed $3$-cycle at $k = 2$.

## Known

From the source abstract (arXiv:2603.17115):

> "A collection of disjoint sets of vertices (respec., collection of disjoint subdigraphs) $\mathcal{H}$ of $D$ and a vertex subset (or subdigraph) $Q$ of $D$ are orthogonal if every set (respec., subdigraph) $H \in \mathcal{H}$ contains exactly one vertex of $Q$."


- At $k = 1$, Conjecture 1.3 reduces to the Gallai–Milgram Theorem ($\pi(D) \le \alpha(D)$) and Conjecture 1.4 reduces to the Gallai–Hasse–Roy–Vitaver Theorem ($\chi(D) \le \lambda(D)$).
- Both conjectures are known to hold for acyclic digraphs (Greene–Kleitman / Linial 1981), bipartite digraphs, traceable digraphs, $k = 1$, $k = 2$, and several structured families (e.g., spine, arc-spine, and path-spine digraphs), while remaining open in full generality.
- De Paula Silva, Nunes da Silva, and Lee (`arXiv:2603.17115v2`, May 2026, Theorem 1.5) prove the dicoloring relaxations $\pi_k(D) \le \vec{\alpha}_k(D)$ and $\vec{\chi}_k(D) \le \lambda_k(D)$ obtained by replacing stable sets with induced acyclic subdigraphs, leaving Linial's original stable-set Conjectures 1.3 and 1.4 open.

## Sources

- Caroline A. de Paula Silva, Cândida Nunes da Silva, and Orlando Lee, *Orthogonality between acyclic subdigraphs and paths in digraphs*, `arXiv:2603.17115v2` [math.CO], 11 May 2026, https://arxiv.org/abs/2603.17115.
- Nati Linial, *Extending the Greene–Kleitman theorem to directed graphs*, *Journal of Combinatorial Theory, Series A* 30(3) (1981), 331–334, https://www.cs.huji.ac.il/~nati/PAPERS/greene_kleitman.pdf.

# Insufficiency of Two Firefighters on the Infinite Square Grid Under Distance Restriction d = 2

## Question

Consider the distance-restricted firefighter game on the infinite square grid $G_\square = \mathbb{Z}^2$ with movement bound $d = 2$ and $k = 2$ firefighters (the standard variant $f_2(G_\square)$, where firefighters cannot pass through burning vertices). On turn $0$, a fire breaks out at $(0, 0)$ and the two firefighters are placed on two unburnt vertices, permanently protecting them. On each subsequent turn $t \ge 1$, the fire first spreads to all unprotected neighbors of burning vertices; then each firefighter moves along a path of length at most $2$ in the subgraph induced by the currently unburnt vertices and permanently protects their new vertex.

Is it true that two firefighters cannot contain the fire on $\mathbb{Z}^2$ in any finite number of turns when $d = 2$ (i.e., $f_2(G_\square) > 2$)?

> "We conjecture that two firefighters are insufficient on the infinite square grid when $d = 2$, and we pose some questions about how many firefighters are required in general when $d = 1$."
> — Andrea Burgess, John Marcoux, and David Pike, *Firefighting with a Distance-Based Restriction* (`arXiv:2204.01908v2`, Abstract & Conjecture 3.6).

The formalization in [DB970.lean](../../Boundless/Problems/Curated/DB970.lean) defines grid adjacency [`gridAdj`](../../Boundless/Problems/Curated/DB970.lean#L41), unburnt-subgraph distance $\le 2$ [`UnburntDistLe2`](../../Boundless/Problems/Curated/DB970.lean#L53), turn-$0$ setup [`IsValidInitialState`](../../Boundless/Problems/Curated/DB970.lean#L61), the fire-spread-then-move transition [`ValidFireStep`](../../Boundless/Problems/Curated/DB970.lean#L71), containment [`FireContained`](../../Boundless/Problems/Curated/DB970.lean#L80), finite-turn containability [`CanContainFire`](../../Boundless/Problems/Curated/DB970.lean#L84), and the conjecture [`TwoFirefightersInsufficientGridD2`](../../Boundless/Problems/Curated/DB970.lean#L95), with sanity proofs [`sanity_turn0_not_contained`](../../Boundless/Problems/Curated/DB970.lean#L101) and [`sanity_turn1_spreads_first`](../../Boundless/Problems/Curated/DB970.lean#L119).

## Known

From the source abstract (arXiv:2204.01908):

> "In the classic version of the game of firefighter, on the first turn a fire breaks out on a vertex in a graph $G$ and then $k$ firefighters protect $k$ vertices."


- In the unrestricted firefighter game on the infinite square grid $\mathbb{Z}^2$ ($d = \infty$), $2$ firefighters suffice to contain a fire from a single source (Wang and Moeller, 2002), whereas $1$ firefighter does not.
- Under distance restriction $d$, Burgess, Marcoux, and Pike (`arXiv:2204.01908v2`, published in *Discrete Applied Mathematics* 378, 2026) determine $f_d(G_\square)$ for larger $d$ (showing $2$ firefighters still suffice when $d \ge 3$ or in various grid geometries), and leave $d = 2$ on $\mathbb{Z}^2$ open as Conjecture 3.6. Follow-up work (`arXiv:2306.12575v3`, 2025) studies complexity and integer programming on finite graphs without resolving Conjecture 3.6 on the infinite square grid.

## Sources

- Andrea Burgess, John Marcoux, and David Pike, *Firefighting with a Distance-Based Restriction*, *Discrete Applied Mathematics* 378 (2026), `arXiv:2204.01908v2` [math.CO], 31 Jul 2024, https://arxiv.org/abs/2204.01908.
- Andrea C. Burgess, John Hawkin, Alexander Howse, John Marcoux, and David A. Pike, *Distance-Restricted Firefighting on Finite Graphs*, *Theoretical Computer Science* (2025), `arXiv:2306.12575v3`, https://arxiv.org/abs/2306.12575.

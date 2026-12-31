# Does Local Hadwiger's Conjecture Hold for Locally K_t-Minor-Free Graphs?

## Question

For a finite simple graph $G = (V, E)$, a vertex $v \in V$, and a positive integer $c$, let $B_c[v]$ denote the subgraph induced by all vertices at graph distance at most $c$ from $v$. A graph $G$ is *$c$-locally-$K_t$-minor-free* if $B_c[v]$ contains no $K_t$-minor for every $v \in V(G)$. Let $v(G) = |V(G)|$.

Does there exist, for every integer $t \ge 1$, a constant $c_t > 0$ depending only on $t$ such that every finite graph $G$ that is $\lceil c_t \log(v(G)) \rceil$-locally-$K_t$-minor-free is proper $t$-colourable?

> "Conjecture 1.9 (Local Hadwiger's Conjecture). Let $t$ be a positive integer. There exists a constant $c_t > 0$ depending on $t$ such that every graph $G$ which is $\lceil c_t \log(v(G)) \rceil$-locally-$K_t$-minor-free is $t$-colourable. ... Note one cannot replace $t$ with $t - 1$ in Conjecture 1.9."
> — Benjamin Moore, Luke Postle, and Lise Turner, *Local Hadwiger's Conjecture* (`arXiv:2203.06718v3`, Section 1, Sep 2023).

The formalization in [SE986.lean](../../Boundless/Problems/Curated/SE986.lean) defines graph distance balls [`ballSet`](../../Boundless/Problems/Curated/SE986.lean#L31), clique minors [`HasCliqueMinor`](../../Boundless/Problems/Curated/SE986.lean#L37), local minor-freeness [`LocallyMinorFree`](../../Boundless/Problems/Curated/SE986.lean#L46), Conjecture 1.9 [`LocalHadwigerConjecture`](../../Boundless/Problems/Curated/SE986.lean#L52), and the complete-graph minor sanity check [`sanity_top_hasCliqueMinor`](../../Boundless/Problems/Curated/SE986.lean#L58).

## Known

From the source abstract (arXiv:2203.06718):

> "We propose local versions of Hadwiger's Conjecture, where only balls of radius $\Omega(\log(v(G)))$ around each vertex are required to be $K_{t}$-minor-free."


- Moore, Postle, and Turner (`arXiv:2203.06718v3`, Theorem 1.11) proved Local Hadwiger's Conjecture for $t \in \{3, 4, 5\}$ even for list-colouring (together with $O(\log v(G))$-round distributed LOCAL algorithms), while small cases $t \le 2$ hold directly.
- Using Delcourt–Postle bounds for global $K_t$-minor-free colouring, Theorem 1.12 shows that if $K_t$-minor-free graphs are $h(t)$-list-colourable, then $\lceil c_t \log(v(G)) \rceil$-locally-$K_t$-minor-free graphs are $13 \max\{h(t), \lceil \frac{31}{2}(t - 1) \rceil\}$-list-colourable.
- Observation 1.13 shows $t$ colours cannot be lowered to $t - 1$: even $\lfloor k/2 \rfloor$-locally-$K_t$-minor-free graphs on $k(t - 1) + 1$ vertices can fail to be $(t - 1)$-colourable. Whether every $\lceil c_t \log(v(G)) \rceil$-locally-$K_t$-minor-free graph is $t$-colourable remains open for all $t \ge 6$.

## Sources

- Benjamin Moore, Luke Postle, and Lise Turner, *Local Hadwiger's Conjecture*, `arXiv:2203.06718v3` [math.CO], Sep 2023, https://arxiv.org/abs/2203.06718.

# Computing Critical Prices for Monotone Distributed Greedy Set Cover in CONGEST

## Question

Let $G = (V, E)$ be an $n$-vertex simple undirected graph of maximum degree at most $\Delta$ with injective polynomial-range vertex identifiers $\mathrm{uid}(v) \in \{0, \dots, n^{c_{\mathrm{id}}} + 1\}$, private integer vertex costs $w(v) \in \{1, \dots, W\}$, and a proper $G^2$-coloring $\varphi : V \to \{0, \dots, \Delta^2\}$ (assigning distinct colors to every pair of distinct vertices at graph distance at most $2$).

Consider the deterministic monotone distributed greedy set-cover / minimum-weight dominating-set allocation rule `greedyDomSet` of Hirvonen and Ranjbaran (`arXiv:2411.06788v2`, Section 6.2): starting from $D_0 = \emptyset$, at each step $t \ge 1$, every active vertex $v$ (having at least one uncovered vertex in its closed neighborhood $\mathrm{uncov}(D_{t-1}, v) := \{x \in N_G^+(v) : x \notin N_G^+(D_{t-1})\}$) compares its ineffectiveness $w(v) / |\mathrm{uncov}(D_{t-1}, v)|$ (breaking ties by $\varphi(v)$) against all active vertices within distance $2$ in $G$, and all local minima join $D_t$. By monotonicity (Lemma 11), each selected vertex $v \in D$ has a well-defined Myerson threshold bid (critical price $p(v) = -b^*(v)$)
$$b^*(v) := \max\bigl\{b \in \{1, \dots, W\} : v \in \mathrm{greedyDomSet}(G, \varphi, (b, w_{-v}))\bigr\},$$
and $b^*(v) = 0$ if $v \notin \mathrm{greedyDomSet}(G, \varphi, w)$.

In the synchronous deterministic trusted $\mathsf{CONGEST}$ model with $O(\log n + \log W)$-bit messages per edge per round, does there exist a distributed algorithm computing both the allocation indicator $\mathbf{1}[v \in \mathrm{greedyDomSet}]$ and the exact Myerson critical price $b^*(v)$ at every vertex $v \in V$ in
$$\mathrm{poly}(\Delta, W) + O(\log^* n)$$
rounds (matching the allocation round complexity up to polynomial factors in $\Delta$ and $W$)?

## Known

Juho Hirvonen and Sara Ranjbaran (*Designing Local Distributed Mechanisms*, `arXiv:2411.06788v2`, June 26, 2026; *DISC 2026*) introduced local distributed mechanisms via Myerson's lemma: any monotone distributed optimization algorithm yields an incentive-compatible mechanism using critical-price payments. In the trusted $\mathsf{LOCAL}$ model with unbounded message sizes, every $T(n, \Delta, W)$-round monotone algorithm automatically supports critical-price computation in $T(n, \Delta, W)$ rounds because each node can gather its $T$-hop neighborhood and simulate all bids (Lemma 2, Theorem 2).

For maximum-weight independent set, Hirvonen and Ranjbaran give a $\Delta$-approximation in $O(\Delta W + \log^* n)$ rounds in the trusted $\mathsf{CONGEST}$ model (Theorem 3, Section 4.1) by exploiting a direct $1$-hop characterization of critical prices (Lemma 5). For minimum-weight dominating set via distributed greedy set cover (Section 6.2), they prove monotonicity (Lemma 11), $(1 + \ln(\Delta + 1))$-approximation (Lemma 12), and $O(\Delta^3 W + \log^* n)$-round complexity in the $\mathsf{LOCAL}$ model (Theorem 7, Lemma 13), but leave efficient small-message ($\mathsf{CONGEST}$) computation of the critical prices open in Section 1.2 (*Open questions*, #1):

> *"1. Mechanisms with small messages. We show that there is general method for computing the critical prices defined by a monotone distributed optimisation algorithm. However, this general method relies on the unbounded bandwidth provided by the LOCAL model. For most applications this is not practical, and it would be important to understand e.g. if the critical prices of the classical greedy set cover algorithm, used in Section 6.2, can be computed efficiently in the CONGEST model."*

## Lean statement

Formalized cleanly in [`AR1000.lean`](../../Boundless/Problems/Curated/AR1000.lean) as [`DriveCurated.Batch143.AR1000.CongestCriticalPricesGreedySetCover`](../../Boundless/Problems/Curated/AR1000.lean). Models finite simple graphs `G : SimpleGraph (Fin n)` with degree bound `≤ Δ`, injective polynomial IDs `uid v < n ^ c_id + 2`, integer weights `1 ≤ w v ≤ W`, proper bounded $G^2$-colorings `ProperG2Coloring G φ` (`φ v ≤ Δ ^ 2`), the exact Section 6.2 distributed greedy dominating-set algorithm (`uncov`, cross-multiplied tie-broken `beats`, `greedyStep`, and `greedyDomSet`), and Myerson threshold bids `criticalPrice` over `Finset.Icc 1 W`. Synchronous port-numbered `CONGEST` execution (`CongestProtocol`, `runCongest`) enforces `B_msg * (Nat.log 2 (n + 2) + Nat.log 2 (W + 2) + 1)`-bit per-edge message bounds at every round `r < rounds n Δ W` and requires `rounds n Δ W ≤ C * (Δ + 1) ^ c * (W + 1) ^ d + C * (logStar n + 1)`. Proved sanity theorems establish `greedyStep_subset`, `w_le_criticalPrice`, `criticalPrice_le_W`, `logStar` base values (`logStar_two`, `logStar_four`), and a complete two-node path (`P_2`) witness (`path2_properG2`, `path2_greedy_zero_iff`, `path2_criticalPrice_zero`) verifying that the lighter node (`w 0 = 1`) joins and obtains exact critical price `3 = w 1`.

## Sources

- [Designing Local Distributed Mechanisms (Hirvonen and Ranjbaran, 2026)](https://arxiv.org/abs/2411.06788)

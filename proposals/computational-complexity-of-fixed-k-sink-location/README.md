# Computational Complexity of Fixed-k Sink Location on Undirected Dynamic Networks

## Question

Let $N = (G, c, \tau, S)$ be an undirected dynamic network (`arXiv:1503.02835v1`, Section 2), where $G = (V, E)$ is a simple undirected graph, each edge $e = \{u, v\} \in E$ has capacity $c(e) \in \mathbb{N}$ and transit time $\tau(e) \in \mathbb{N}_{>0}$, each vertex $u \in V$ has initial supply $\sigma(u) \in \mathbb{N}$, and $T \in \mathbb{N}$ is a target evacuation time horizon.

A **$k$-sink placement** chooses a set $X$ of at most $k$ sinks on $G$, where each sink lies either at a vertex $u \in V$ or at an interior position $x = (uv, \tau(ux), \tau(vx))$ splitting an edge $e = \{u, v\}$ into sub-segments of positive integer transit times $\tau(ux) + \tau(vx) = \tau(e)$ and capacity $c(e)$ (without loss of generality at most one sink on the interior of any single edge, as Lemma 1 notes two outermost interior sinks can move to endpoints $u, v$). An evacuation to $X$ within time horizon $T$ is a feasible integral discrete-time dynamic transshipment on the subdivided network $G' = (V', A')$ ($V' = V \cup X_E$, with opposite directed arcs of capacity $c(e)$) moving every non-sink supply $\sigma(u)$ into sinks in $X$ by time step $T$.

For every fixed integer $k \ge 1$, can the decision problem **$k$-Sink Location on undirected dynamic networks** — determining whether $N$ admits a $k$-sink placement evacuating all supplies by time $T$ — be solved in **polynomial time** (`arXiv:1503.02835v1`, Abstract & Section 4 Problem 1)?

## Known

From the source abstract (arXiv:1503.02835):

> "A dynamic network ${\cal N} = (G,c,\tau,S)$ where $G=(V,E)$ is a graph, integers $\tau(e)$ and $c(e)$ represent, for each edge $e\in E$, the time required to traverse edge $e$ and its nonnegative capacity, and the set $S\subseteq V$ is a set of sources."


- **Directed graphs vs. undirected graphs (`arXiv:1503.02835v1`, Abstract & Section 2):** On *directed* graphs, $k$-Sink Location is solvable in polynomial time for every fixed $k$ by testing all $O(|V|^k)$ vertex subsets using Hoppe and Tardos's polynomial-time dynamic transshipment algorithm (Lemma 1). On *undirected* graphs, optimal sinks may lie in edge interiors at fractional/split positions rather than at vertices alone, leaving polynomial-time solvability for fixed $k \ge 1$ open (even for small fixed $k$; cf. Section 4 Problem 1).
- **Parameterized & approximation results (`arXiv:1503.02835v1`, Theorems 1–4):** Rémy Belmonte, Yuya Higashikawa, Naoki Katoh, and Yoshio Okamoto prove that for general variable $k$ (given in the input), $k$-Sink Location is $W[2]$-hard / $W[1]$-hard parameterized by $k$, while for every fixed $k$ the optimization version admits a fully polynomial-time approximation scheme (FPTAS).
- **Restricted graph classes:** Polynomial-time algorithms are known for special graph topologies such as trees (Mamada et al., 2006) and dynamic path/cycle/cacti variants, whereas general undirected graphs remain open for fixed $k \ge 1$.

## Lean statement

Formalized in [DB964.lean](../../Boundless/Problems/Curated/DB964.lean) via:

- A standalone unbounded-tape deterministic one-tape Turing machine ([`TM`](../../Boundless/Problems/Curated/DB964.lean#L97-L103), [`run`](../../Boundless/Problems/Curated/DB964.lean#L106-L113), [`polyBound`](../../Boundless/Problems/Curated/DB964.lean#L122-L123), [`InP`](../../Boundless/Problems/Curated/DB964.lean#L126-L131)) with proved-injective prefix-free binary instance encoding [`encodeSinkLocInst`](../../Boundless/Problems/Curated/DB964.lean#L380-L384);
- Undirected dynamic networks [`UndirEdge`](../../Boundless/Problems/Curated/DB964.lean#L243-L250) (canonical `u < v` endpoints, capacity `cap`, positive transit time `0 < transit`) and [`SinkLocInst`](../../Boundless/Problems/Curated/DB964.lean#L258-L263) with strictly sorted simple edge list, vertex supplies, and horizon;
- Sink placements [`SinkPlacement`](../../Boundless/Problems/Curated/DB964.lean#L279-L283) combining vertex sinks `vSinks` and distinct-edge interior splits [`EdgeSink`](../../Boundless/Problems/Curated/DB964.lean#L267-L274), Lemma 1 subdivided arc network [`subdivArcs`](../../Boundless/Problems/Curated/DB964.lean#L303-L316) on `Fin inst.n ⊕ Fin pl.eSinks.length`, and discrete-time Hoppe–Tardos dynamic transshipment [`HasDynamicTransshipment`](../../Boundless/Problems/Curated/DB964.lean#L340-L350);
- Open problem statement [`FixedKSinkLocationUndirectedInP`](../../Boundless/Problems/Curated/DB964.lean#L416-L417) quantifying over every fixed `k ≥ 1` outside [`InP`](../../Boundless/Problems/Curated/DB964.lean#L126-L131).
- Sanity theorems verify [`encodeSinkLocInst_injective`](../../Boundless/Problems/Curated/DB964.lean#L386-L403), [`singleEdgeInst_hasEvacuation_one`](../../Boundless/Problems/Curated/DB964.lean#L446-L466) (midpoint interior sink on `n=2, cap=1, transit=2, supply=[1,1], horizon=1, k=1`), and [`singleEdgeInst_noVertexOnlyEvacuation`](../../Boundless/Problems/Curated/DB964.lean#L470-L528) (no vertex-only `1`-sink suffices).

## Sources

- Rémy Belmonte, Yuya Higashikawa, Naoki Katoh, and Yoshio Okamoto, *Polynomial-time approximability of the k-Sink Location problem*, [arXiv:1503.02835](https://arxiv.org/abs/1503.02835) (v1, Mar 2015, Abstract, Sections 1–2, Lemma 1, Section 4 Problem 1).

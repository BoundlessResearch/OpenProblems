# Non-Existence of Universal Congestion-k Depth-k Planar Minor Models for Toroidal Graphs

## Question

A graph $H$ is a *congestion-$c$ depth-$d$ minor* of a graph $G$ if there is a mapping $\eta$ sending each vertex $u \in V(H)$ to a connected subgraph $\eta(u) \subseteq G$ of radius at most $d$ such that:
1. for every edge $uv \in E(H)$, either $\eta(u)$ and $\eta(v)$ share a vertex, or there is an edge in $G$ between $\eta(u)$ and $\eta(v)$; and
2. every vertex $w \in V(G)$ belongs to $\eta(u)$ for at most $c$ vertices $u \in V(H)$.

**Conjecture 7 (`arXiv:2501.04166v1`, Section 5):** There is no constant $k \in \mathbb{N}$ such that every toroidal graph (i.e., graph embeddable in the torus) is a congestion-$k$ depth-$k$ minor of a planar graph.

## Known

From the source abstract (arXiv:2501.04166):

> "Graph transformations definable in logic can be described using the notion of transductions."


- Pilipczuk (*Graph classes through the lens of logic*, `arXiv:2501.04166v1`, January 2025, Section 5 *Outlook*) posed this conjecture—attributed to joint discussions with Jakub Gajarský and Szymon Toruńczyk—as a purely combinatorial stepping stone toward Conjecture 6, which conjectures that for closed surfaces $\Sigma, \Gamma$ with $\Sigma \npreceq \Gamma$, the class $\mathcal{E}_\Sigma$ of $\Sigma$-embeddable graphs is not $\mathrm{FO}$-transducible from $\mathcal{E}_\Gamma$ (in particular, toroidal graphs are not $\mathrm{FO}$-transducible from planar graphs).
- For any graph class $\mathcal{C}$ of bounded expansion and fixed constants $c, d \in \mathbb{N}$, there is a first-order transduction (with copying) from $\mathcal{C}$ producing all congestion-$c$ depth-$d$ minors of graphs in $\mathcal{C}$; hence a negative answer to the $\mathrm{FO}$-transducibility question requires ruling out universal $(k, k)$-congested shallow planar minor models for toroidal graphs (`arXiv:2501.04166v1`, Section 5).
- Follow-up work by Hliněný and Jedelský (*$k$-Planar and Fan-Crossing Drawings and Transductions of Embeddable Graphs*, SOFSEM 2026 / `arXiv:2506.08585v5`, September 2026) establishes transductions among $k$-planar, fan-crossing, and surface-embeddable classes, and explicitly re-states (`Problem 14`) that both $\mathrm{FO}$-transducibility of toroidal graphs from planar graphs and the congested shallow planar minor conjecture remain open.
- Related problems from the same survey (`arXiv:2501.04166v1`): Conjecture 1 characterizing bounded linear cliquewidth via $\mathrm{CMSO}$-transducibility from trees was subsequently resolved by Bojańczyk and Ohlmann (`arXiv:2501.17556v5`), while the subquadratic-exponential constant-factor treedepth approximation question (`Section 3.1.1`) remains open.

## Sources

- Michał Pilipczuk (2025), *Graph classes through the lens of logic* ([arXiv:2501.04166v1](https://arxiv.org/abs/2501.04166)), Section 5 (Outlook, Conjecture 7).
- Petr Hliněný and Jan Jedelský (2025 / 2026), *$k$-Planar and Fan-Crossing Drawings and Transductions of Embeddable Graphs* (SOFSEM 2026 / [arXiv:2506.08585v5](https://arxiv.org/abs/2506.08585)), Problem 14.

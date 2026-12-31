# Theta^p_2-Hardness of Unrestricted Domatic Criticality

## Question

The *domatic number* $\mathrm{dom}(G)$ of a nonempty undirected graph $G = (V, E)$ is the maximum number of pairwise disjoint dominating sets into which $V$ can be partitioned. A graph $G$ is *domatically critical* ($G \in \textsc{DomCrit}$) if deleting any single edge strictly reduces its domatic number, i.e., $\mathrm{dom}(G - e) < \mathrm{dom}(G)$ (equivalently $\mathrm{dom}(G - e) = \mathrm{dom}(G) - 1$) for every $e \in E(G)$. For a fixed integer $k \ge 1$, $\textsc{DomCrit}_k$ restricts to graphs with $\mathrm{dom}(G) = k$, while $\textsc{DomCrit}$ is the unrestricted recognition problem without a prescribed target $k$. Recall that $\Theta_2^p = \mathrm{P}^{\mathrm{NP}}_{\parallel} = \mathrm{P}^{\mathrm{NP}[O(\log n)]}$.

**Open Problem (`arXiv:2607.18878v1`, Section 3.3 and Section 4):** Is the unrestricted domatic criticality recognition problem $\textsc{DomCrit}$ $\Theta_2^p$-hard under polynomial-time many-one reductions (and consequently $\Theta_2^p$-complete)?

## Known

From the source abstract (arXiv:2607.18878):

> "The domatic number dom(G) of a graph G is the maximum number of dominating sets in a partition of its vertex set."


- Spakowski (`arXiv:2607.18878v1`) completely classified the fixed-target problems $\textsc{DomCrit}_k$: $\textsc{DomCrit}_1$ (nonempty edgeless graphs) and $\textsc{DomCrit}_2$ (nonempty disjoint unions of nontrivial stars) are in $\mathrm{P}$, whereas for every fixed integer $k \ge 3$, $\textsc{DomCrit}_k$ is $\mathrm{DP}$-complete under $\le_m^p$-reductions.
- For the unrestricted problem $\textsc{DomCrit}$, Spakowski proved $\mathrm{DP}$-hardness (via reduction from edge-minimal $3$-uncolorability) and membership in $\Theta_2^p$ (binary search for $\mathrm{dom}(G) \in \{1, \dots, \delta(G)+1\}$ using $O(\log n)$ $\mathrm{NP}$ queries, plus one query asking whether any edge-deleted graph $G - e$ retains domatic number $\mathrm{dom}(G)$).
- Whether $\textsc{DomCrit}$ is $\Theta_2^p$-hard (or instead collapses inside $\mathrm{DP}$ or an intermediate level of the Boolean hierarchy) remains open.

## Sources

- Holger Spakowski, "The Complexity of Domatic Criticality", [arXiv:2607.18878v1](https://arxiv.org/abs/2607.18878), Jul 2026, Definition 2.2, Section 3.3, and Section 4.

# Existence of Graphs with Logarithmic Upper Directed Location-Domination Number over All Orientations

## Question

Given an oriented graph $D = (V, A)$, a vertex subset $S \subseteq V$ is a locating-dominating set of $D$ if every vertex $u \in V \setminus S$ has a non-empty in-neighborhood $N_D^-(u) \cap S$ in $S$ and all pairs of distinct vertices $u, v \in V \setminus S$ satisfy $N_D^-(u) \cap S \ne N_D^-(v) \cap S$. Let $\gamma_{LD}(D)$ denote the minimum cardinality of a locating-dominating set of $D$, and for an undirected $n$-vertex graph $G$, let $\vec{\Gamma}_{LD}(G) = \max_{D \in \mathcal{O}(G)} \gamma_{LD}(D)$ denote the upper directed location-domination number -- the maximum of $\gamma_{LD}(D)$ over all orientations $D$ of $G$. Bousquet, Deschamps, Lehtila, and Parreau (arXiv:2112.01910v2) prove that $\vec{\Gamma}_{LD}(G)$ grows polynomially in $n$ across many structured graph classes, while the information-theoretic lower bound for any $n$-vertex graph is $\Omega(\log n)$. Determine whether there exists an infinite family of undirected $n$-vertex graphs $G_n$ satisfying $\vec{\Gamma}_{LD}(G_n) = O(\log n)$, or prove a super-logarithmic universal lower bound on $\vec{\Gamma}_{LD}(G)$ over all $n$-vertex graphs $G$.

## Known

Locating-dominating sets model fault-detection and sensor-identification codes in networks, and their worst-case orientation parameter $\vec{\Gamma}_{LD}(G)$ captures adversarial directional sensing capacity. Bousquet et al. (arXiv:2112.01910v2; Discrete Mathematics 2023) established polynomial lower bounds on $\vec{\Gamma}_{LD}(G)$ for numerous graph classes while leaving open whether any graph family achieves the information-theoretic $O(\log n)$ optimum across all orientations.

As stated in the primary source: "Finally, we show that for many graph classes \overset{\rightarrow}{\Gamma}_{LD}(G) is polynomial on n but we leave open the question whether there exist graphs with \overset{\rightarrow}{\Gamma}_{LD}(G)\in O(\log n)."

## Sources

- [Locating-dominating sets: from graphs to oriented graphs (arXiv:2112.01910)](https://arxiv.org/abs/2112.01910)

# Khot's Unique Games Conjecture (UGC)

## Question

For every pair of constants $\varepsilon, \delta > 0$, does there exist an alphabet size $k = k(\varepsilon, \delta) \in \mathbb{N}$ such that given a Unique Games instance $U = (G(V, E), [k], \{\pi_e\}_{e \in E})$ where each constraint $\pi_e : [k] \to [k]$ is a bijection, it is NP-hard to distinguish between the case where at least a $(1 - \varepsilon)$-fraction of edges are simultaneously satisfiable and the case where at most a $\delta$-fraction of edges are simultaneously satisfiable?

## Known

Proposed by Subhash Khot (STOC 2002), the Unique Games Conjecture implies tight inapproximability bounds for Max-Cut, Vertex Cover, Sparsest Cut, and general CSPs. Arora, Barak, and Steurer (FOCS 2010) gave a subexponential-time algorithm running in time $\exp(n^{\varepsilon^{O(1)}})$, and Khot–Minzer–Safra (FOCS 2018) proved the 2-to-2 Games Theorem (establishing the $1/2$-completeness analogue), leaving the full $(1 - \varepsilon, \delta)$ Unique Games Conjecture open.

From the source abstract (arXiv:1305.4581):

> "Surprisingly, our construction is inspired by the Unique Games Conjecture (UGC) of Khot, establishing a previously unsuspected connection between probabilistically checkable proof systems (PCPs) and the theory of metric embeddings. We first prove that the UGC implies a super-constant hardness result for the (non-uniform) Sparsest Cut problem."

Indexed in `BoundlessResearch/Awesome-Open-Problem-Lists` under **Complexity Zoo / Wikipedia List of Unsolved Problems in Computer Science**.

## Sources

- [On the power of unique 2-prover 1-round games](https://doi.org/10.1145/509907.510017) (Khot, STOC 2002)
- [The Unique Games Conjecture, Integrality Gap for Cut Problems and Embeddability of Negative Type Metrics into $\ell_1$](https://arxiv.org/abs/1305.4581) (arXiv:1305.4581)
- [Complexity Zoo / Wikipedia List of Unsolved Problems in Computer Science](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science)

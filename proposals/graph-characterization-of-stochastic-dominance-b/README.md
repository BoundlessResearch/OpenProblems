# Graph Characterization of Stochastic Dominance Between Random Sequential Adsorption and Uniform Jammed Ensembles

## Question

Let $G = (V, E)$ be a finite simple graph, and let $\mathcal{M}(G)$ denote the set of all **jammed configurations** (maximal independent sets) of $G$. Compare two random variables measuring the number of occupied vertices:

1. **Sequential model ($N_G^{\mathrm{seq}}$):** Under Random Sequential Adsorption (RSA) with nearest-neighbor exclusion (equivalently, the discrete parking process or greedy maximal independent set under a uniformly random permutation $\pi$ of $V$), vertices are processed in the order of $\pi$ and each vertex is occupied if none of its neighbors is already occupied. Let $N_G^{\mathrm{seq}}$ be the cardinality of the resulting maximal independent set.
2. **Static model ($N_G^{\mathrm{stat}}$):** Choose a jammed configuration $I \in \mathcal{M}(G)$ uniformly at random, and let $N_G^{\mathrm{stat}} := |I|$.

The sequential model **first-order stochastically dominates** the static model ($N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$) if
$$\mathbb{P}(N_G^{\mathrm{seq}} \ge k) \ge \mathbb{P}(N_G^{\mathrm{stat}} \ge k) \quad \text{for every } k \in \mathbb{Z}_{\ge 0}.$$

**Open Problem (Higuita-Diaz, López, and Roldán-Correa, 2026, Abstract & Section 5.5):**
1. Characterize the finite simple graphs $G$ on which the sequential model first-order stochastically dominates the static model ($N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$), and identify structural graph properties guaranteeing this dominance.
2. More modestly, characterize the graphs $G$ satisfying the mean-occupancy inequality $\mathbb{E}[N_G^{\mathrm{stat}}] \le \mathbb{E}[N_G^{\mathrm{seq}}]$.
3. As a concrete test family, determine whether $N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$ holds for every $2 \times n$ ladder (grid) graph $P_2 \square P_n$ ($n \ge 1$).

## Known

- **Paths, cycles, and small graphs:** Higuita-Diaz, López, and Roldán-Correa (`arXiv:2611.14718v3`, December 2, 2026) proved that $N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$ holds for every path graph $P_n$ (settling the conjecture left open after the corrigendum to their earlier 1D study) and every cycle graph $C_n$. Exact computations confirm sequential dominance on all $31$ connected graphs with at most $5$ vertices.
- **Failure of universality and comparability:** Dominance is not universal: there exist connected graphs with $n \ge 6$ vertices and maximum degree $\Delta(G) \ge 4$ on which the static model strictly dominates the sequential one. While the two models are stochastically comparable on all connected graphs with at most $7$ vertices, incomparability appears starting at $8$ vertices.
- **Failure of bounded maximum degree $\Delta(G) \le 3$:** Exhaustive computations confirm that $N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$ holds for every connected graph with $\Delta(G) \le 3$ and at most $14$ vertices (and no violation was found among connected $3$-regular graphs with at most $18$ vertices). However, among connected graphs with $\Delta(G) \le 3$ and $15$ vertices, there are exactly three counterexamples (including a tree and a unicyclic graph whose mean occupancy satisfies $\mathbb{E}[N_G^{\mathrm{stat}}] > \mathbb{E}[N_G^{\mathrm{seq}}]$) on which static dominance or incomparability occurs.
- **Ladder graphs ($2 \times n$ grids):** For $2 \times n$ ladder graphs, the asymptotic sequential density $(2 - e^{-1})/4 \approx 0.4080$ strictly exceeds the asymptotic uniform-jammed density $1/(5 - \sqrt{5}) \approx 0.3618$, and exhaustive search confirms $N_G^{\mathrm{stat}} \le_{\mathrm{st}} N_G^{\mathrm{seq}}$ for all $n \le 7$, but whether dominance holds for all $n \ge 1$ remains open.
- **Disconnected graphs:** Dominance is preserved under disjoint unions whose connected components share the same dominance direction (Corollary 6.3), whereas mixed disjoint unions can yield sequential dominance, static dominance, or incomparability.
- **Lean 4 formalization note:** Staged prose-only; the supplied `FoundationalMathematics.lean` (`OpenProblem_FM703_RSADominanceGraphCharacterization`) asks for the existence of an isomorphism-invariant predicate `CharPred` satisfying `CharPred G <-> rsaDominatesStatic G`, which is tautologically provable by taking `CharPred := rsaDominatesStatic`.

In the primary source ([arXiv:2611.14718](https://arxiv.org/abs/2611.14718)), the authors state verbatim: "Characterizing the graphs on which the sequential model dominates the static one remains an open problem."

## Sources

- Robinson Higuita-Diaz, Lykos López, and Alejandro Roldán-Correa, *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*, [`arXiv:2611.14718v3`](https://arxiv.org/abs/2611.14718) [math.PR], December 2, 2026 (Abstract, p. 1; Section 5.5, p. 20; Section 6, pp. 20–24).
- Robinson Higuita-Diaz, Lykos López, and Alejandro Roldán-Correa, *Combinatorial aspects of a discrete parking process*, *Statistics & Probability Letters* 233 (2026), 110682; Corrigendum, *Statistics & Probability Letters* (2026), 111009, [`doi:10.1016/j.spl.2026.111009`](https://doi.org/10.1016/j.spl.2026.111009).
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders*, Springer, New York, 2007, [`doi:10.1007/978-0-387-34675-5`](https://doi.org/10.1007/978-0-387-34675-5).

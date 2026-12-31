# NP-Hardness of Minimum Eternal Vertex Cover on Series-Parallel Graphs

## Question

In the *all-guards-move eternal vertex cover* game on a graph $G = (V, E)$, a defender places $k$ guards at most one per vertex on an initial vertex cover $S_0 \subseteq V$. On each turn, an attacker picks an edge $e = uv \in E$, and the defender moves guards simultaneously along edges (via an injection $\phi : S_t \to V$ with $\phi(x) \in \{x\} \cup N(x)$) such that some guard traverses $uv$ and $\phi(S_t)$ remains a vertex cover. The *eternal vertex cover number* $\operatorname{evc}(G)$ ($\alpha_m^\infty(G)$) is the minimum number of guards for which the defender can defend against any infinite sequence of edge attacks.

Is computing $\operatorname{evc}(G)$ (**Minimum Eternal Vertex Cover**) **NP-hard** when $G$ is restricted to **series-parallel graphs** (equivalently connected partial $2$-trees)? (`arXiv:2504.04897v1`, Abstract, Section 1.2 & Section 4 Conjecture.)

## Known

From the source abstract (arXiv:2504.04897):

> "Eternal vertex cover is the following two-player game between a defender and an attacker on a graph."


- **Melon graphs & bounded-treewidth frontier (`arXiv:2504.04897v1`):** Tiziana Calamoneri, Federico Corò, and Giacomo Paesani prove that Minimum Eternal Vertex Cover is solvable in linear time on *melon graphs* (a proper subclass of series-parallel graphs), while conjecturing NP-hardness for general series-parallel graphs (treewidth $\le 2$).
- **Linear-time subclasses & open status confirmed in 2026:** Linear- or polynomial-time algorithms are known for trees, cactus graphs, chordal graphs, and maximal outerplanar graphs; general bipartite graphs and general series-parallel / treewidth-$2$ graphs remain open. Recent work by Babu, Ghosal, and Simoes (`arXiv:2607.23155v3`, November 2026, on Halin graphs `a related open problem`) and Misra, Ordyniak, Paesani, and Rychlicki (`arXiv:2609.17891v1`, September 2026) confirms that series-parallel complexity remains unresolved.

## mathematical formulation

Formalized in [DB965.lean](../../Boundless/Problems/Curated/DB965.lean) via:

- A standalone unbounded-tape deterministic one-tape Turing machine defining [`InP`](../../Boundless/Problems/Curated/DB965.lean#L108-L112), [`InNP`](../../Boundless/Problems/Curated/DB965.lean#L184-L188), and polynomial-time many-one reductions [`KarpReduces`](../../Boundless/Problems/Curated/DB965.lean#L205-L207), paired with prefix-free binary instance encoding [`encodeSPInst`](../../Boundless/Problems/Curated/DB965.lean#L277-L280);
- Connected partial $2$-trees [`IsSeriesParallel`](../../Boundless/Problems/Curated/DB965.lean#L239-L241) and all-guards-move defense strategies [`CanMove`](../../Boundless/Problems/Curated/DB965.lean#L253-L259) / [`HasEternalVertexCover`](../../Boundless/Problems/Curated/DB965.lean#L263-L269);
- Target proposition [`EVCSeriesParallelNPHard`](../../Boundless/Problems/Curated/DB965.lean#L315-L317) (`∀ L, InNP L → KarpReduces L EVCSeriesParallelLang`), plus sanity theorems [`encodeSPInst_injective`](../../Boundless/Problems/Curated/DB965.lean#L282-L306) and [`evc_K2_le_one`](../../Boundless/Problems/Curated/DB965.lean#L320-L392).

## Sources

- Tiziana Calamoneri, Federico Corò, and Giacomo Paesani, *The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs*, MFCS 2025 / [arXiv:2504.04897](https://arxiv.org/abs/2504.04897) (v1, April 2025, Abstract, Section 1.2 & Section 4).
- Jasine Babu, Pratik Ghosal, and Cipriyano Simoes, *Eternal Vertex Cover Problem on Halin Graphs*, [arXiv:2607.23155](https://arxiv.org/abs/2607.23155) (v3, November 2026).
- Neeldhara Misra, Sebastian Ordyniak, Giacomo Paesani, and Mateusz Rychlicki, *Structural Parameterizations for Eternal Vertex Cover*, [arXiv:2609.17891](https://arxiv.org/abs/2609.17891) (v1, September 2026).

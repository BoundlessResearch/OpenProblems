# FO-Transduction Characterization of Strongly Flip-Flat Graph Classes via Uniformly Almost-Wide Preimages

## Question

A class $\mathcal{C}$ of finite undirected graphs is **uniformly almost-wide** if there exist a constant $s \in \mathbb{N}$ (independent of the radius $r$) and a function $N : \mathbb{N}^2 \to \mathbb{N}$ such that for every $G \in \mathcal{C}$, every $r, m \in \mathbb{N}$, and every vertex subset $A \subseteq V(G)$ with $|A| \ge N(r, m)$, there exist a set $S \subseteq V(G)$ of size $|S| \le s$ and a subset $B \subseteq A \setminus S$ of size $|B| = m$ whose vertices are pairwise at distance strictly greater than $r$ in $G - S$. Allowing $s = s(r)$ to depend on $r$ yields **uniformly quasi-wide** classes, which coincide with **nowhere dense** classes.

Replacing vertex deletions by bounded-cardinality flips yields the dense analogue: a class $\mathcal{C}$ is **strongly flip-flat** if there exist a constant $k \in \mathbb{N}$ (independent of $r$) and a function $N : \mathbb{N}^2 \to \mathbb{N}$ such that for every $G \in \mathcal{C}$, every $r, m \in \mathbb{N}$, and every $A \subseteq V(G)$ with $|A| \ge N(r, m)$, there exist a $k$-flip $F$ of $G$ and a subset $B \subseteq A$ of size $|B| = m$ that is $r$-independent in $G \oplus F$.

For first-order formulas $\delta(x)$ and $\varphi(x, y)$ over $c$-colored graphs, the non-copying **FO-transduction** $T_{\delta,\varphi}$ maps a graph $H$ to the graphs $G$ definable on $\{v \in V(H) : H^+ \models \delta(v)\}$ with edge relation $\{(u, v) : u \neq v \land H^+ \models \varphi(u, v) \lor \varphi(v, u)\}$ for some $c$-coloring $H^+$ of $H$.

**Open Problem (Conjecture 16 of Ghasemi, Grange, Kanté, and Madelaine, CSL 2026):** Let $\mathcal{C}$ be a strongly flip-flat class of graphs and $\mathcal{D}$ be a nowhere dense class of graphs. If there exists an FO-transduction $T_{\delta,\varphi}$ such that $\mathcal{C} \subseteq T_{\delta,\varphi}(\mathcal{D})$, does there necessarily exist a uniformly almost-wide class $\mathcal{D}'$ of graphs and an FO-transduction $T'_{\delta,\varphi}$ such that $\mathcal{C} \subseteq T'_{\delta,\varphi}(\mathcal{D}')$?

## Known

From the source abstract (arXiv:2512.04610):

> "In this work we take a step towards characterising strongly flip-flat classes of graphs."


- **Weakly-sparse equivalence (Main Theorem of Ghasemi et al., CSL 2026):** A class of graphs $\mathcal{C}$ is both weakly sparse (excluding some biclique $K_{t,t}$ as a subgraph) and strongly flip-flat if and only if $\mathcal{C}$ is uniformly almost-wide.
- **Preservation under FO-transductions (Proposition 11):** Every FO-transduction of a uniformly almost-wide class of graphs is strongly flip-flat. Thus, the full conjecture (Conjecture 2 of Ghasemi et al.) asks whether strongly flip-flat classes are *precisely* the FO-transductions of uniformly almost-wide classes.
- **Relation to the Sparsification Conjecture:** Every strongly flip-flat class is flip-flat and therefore monadically stable. The Sparsification Conjecture (Conjecture 15) posits that every monadically stable class is structurally nowhere dense (an FO-transduction of a nowhere dense class). Conjecture 16 is the natural conditional/weak version of Conjecture 2 assuming $\mathcal{C}$ is already known to be transduced from a nowhere dense class $\mathcal{D}$.
- **Strict separation from nowhere dense classes (Theorem 17):** The class $\mathcal{C} = \{K_{s, N}^s \mid s, N \in \mathbb{N}\}$ of $s$-subdivided complete bipartite graphs is weakly sparse and nowhere dense, yet not strongly flip-flat.

## Sources

- Fatemeh Ghasemi, Julien Grange, Mamadou Moustapha Kanté, and Florent Madelaine, *"Weakly-Sparse and Strongly Flip-Flat Classes of Graphs Are Uniformly Almost-Wide"*, 34th EACSL Annual Conference on Computer Science Logic (CSL 2026), LIPIcs Vol. 363, Article 41, pp. 41:1–41:14 (Conjecture 16). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.41/LIPIcs.CSL.2026.41.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol363-csl2026/LIPIcs.CSL.2026.41/LIPIcs.CSL.2026.41.pdf)
- Fatemeh Ghasemi, Julien Grange, Mamadou Moustapha Kanté, and Florent Madelaine, *"Weakly-sparse and strongly flip-flat classes of graphs are uniformly almost-wide"*, `arXiv:2512.04610v1` [cs.DM], December 4, 2025. [https://arxiv.org/abs/2512.04610](https://arxiv.org/abs/2512.04610)

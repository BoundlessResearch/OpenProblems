# Girth Bounds for Connected Well-ve-Covered Graphs

## Question

Let $G = (V, E)$ be a finite simple graph. A vertex $x \in V$ *ve-dominates* an edge $uv \in E$ if $x$ is incident to $uv$ or adjacent to at least one of its endpoints ($x \in \{u,v\}$ or $N(x) \cap \{u,v\} \neq \emptyset$). A subset $D \subseteq V$ is a *ve-dominating set* if every edge of $G$ is ve-dominated by some vertex in $D$, and $G$ is *well-ve-covered* if every minimal **independent** ve-dominating set of $G$ has the same cardinality. Let $\delta(G)$ denote minimum degree and $g(G)$ denote girth.

Do **Conjectures 5.5 and 5.6** (`arXiv:2612.08962v1`, Section 5) hold:
1. There is no connected well-ve-covered graph $G$ with $\delta(G) \ge 2$ and $g(G) = 8$.
2. There is no connected well-ve-covered graph $G$ with $\delta(G) \ge 3$ and $g(G) = 7$.

## Known

- **Upper bounds proved (`arXiv:2612.08962v1`, Yasemin Büyükçolak and Kirsti Kuenzel, December 2026):** Every connected well-ve-covered graph with $\delta(G) \ge 2$ has girth at most $9$, with $C_9$ as the unique graph attaining $g(G) = 9$. For connected bipartite well-ve-covered graphs with $\delta(G) \ge 2$, the sharp girth upper bound drops to $6$ (attained only by $C_6$).
- **Gap between well-ve-covered and well-ve-dominated (§5 Prop. 5.4):** *Well-ve-dominated* graphs (all minimal ve-dominating sets have equal size, dropping independence) form a strictly narrower subclass than well-ve-covered graphs.
- **Consequences of Conjecture 5.5:** If Conjecture 5.5 holds, then $C_9$ is the unique connected well-ve-covered graph with $\delta(G) \ge 2$ and $g(G) > 7$, and the girth bound drops to $7$ for all proper well-ve-covered graphs other than $C_9$.

From the abstract of arXiv:2612.08962: "Whether girth eight (under minimum degree at least two) and girth seven (under minimum degree at least three) can occur remains open; we conjecture that neither does."

## Lean statement

Formalized in [TC1157.lean](../../Boundless/Problems/Curated/TC1157.lean) via:

- Graph connectivity [`IsConnected`](../../Boundless/Problems/Curated/TC1157.lean#L44-L45), independence [`IsIndependent`](../../Boundless/Problems/Curated/TC1157.lean#L68-L69), and minimal independent ve-dominating sets [`IsMinimalIndepVeDomSet`](../../Boundless/Problems/Curated/TC1157.lean#L78-L81) defining [`IsWellVeCovered`](../../Boundless/Problems/Curated/TC1157.lean#L84-L86);
- Target conjunction [`NoGirth8Or7WellVeCovered`](../../Boundless/Problems/Curated/TC1157.lean#L91-L95) formalizing Conjectures 5.5 and 5.6;
- Sanity witness [`sanity_K3_well_ve_covered`](../../Boundless/Problems/Curated/TC1157.lean#L98-L159).

## Sources

- Yasemin Büyükçolak and Kirsti Kuenzel, *Girth Bounds for Well-ve-Covered Graphs*, [arXiv:2612.08962](https://arxiv.org/abs/2612.08962) (v1, December 2026, Abstract & Section 5 Conjectures 5.5–5.6).

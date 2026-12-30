# Girth 7 Bound for Connected Well-ve-Covered Graphs with Minimum Degree at Least 3

## Question

Let $G = (V, E)$ be a finite simple graph. A vertex $x \in V$ *ve-dominates* an edge $uv \in E$ if $x$ is incident to $uv$ or adjacent to at least one of its endpoints ($x \in \{u,v\}$ or $N(x) \cap \{u,v\} \neq \emptyset$). A subset $D \subseteq V$ is a *ve-dominating set* if every edge of $G$ is ve-dominated by some vertex in $D$, and $G$ is *well-ve-covered* if every minimal **independent** ve-dominating set of $G$ has the same cardinality. Let $\delta(G)$ denote minimum degree and $g(G)$ denote girth.

Does **Conjecture 5.6** of Büyükçolak and Kuenzel (`arXiv:2612.08962v1`, Section 5) hold: is there no connected well-ve-covered graph $G$ with $\delta(G) \ge 3$ and $g(G) = 7$?

## Known

- **Upper bounds proved (`arXiv:2612.08962v1`, Yasemin Büyükçolak and Kirsti Kuenzel, December 5, 2026):** Every connected well-ve-covered graph with $\delta(G) \ge 2$ has girth at most $9$, with $C_9$ as the unique graph attaining $g(G) = 9$. For connected bipartite well-ve-covered graphs with $\delta(G) \ge 2$, the sharp girth upper bound drops to $6$ (attained only by $C_6$).
- **Resolution of Conjecture 5.5 (girth 8 case):** Büyükçolak and Kuenzel also conjectured (Conjecture 5.5) that no connected well-ve-covered graph with $\delta(G) \ge 2$ has girth $8$. That girth-8 conjecture was resolved positively on December 13, 2026 by sakusakushiitake (*Well-ve-covered graphs of girth at least eight*). Consequently, this proposal isolates the remaining open problem, **Conjecture 5.6** (girth $7$ with $\delta(G) \ge 3$).
- **Gap between well-ve-covered and well-ve-dominated (§5 Prop. 5.4):** *Well-ve-dominated* graphs (all minimal ve-dominating sets have equal size, dropping independence) form a strictly narrower subclass than well-ve-covered graphs.

From the abstract of `arXiv:2612.08962v1`: "Whether girth eight (under minimum degree at least two) and girth seven (under minimum degree at least three) can occur remains open; we conjecture that neither does."

## Lean statement

Formalized in [`Statement.lean`](./Statement.lean) via:

- Graph connectivity `IsConnected`, independence `IsIndependent`, and minimal independent ve-dominating sets `IsMinimalIndepVeDomSet` defining `IsWellVeCovered`;
- Target proposition `DriveCurated.Batch225.TC1157.NoGirth7WellVeCovered` formalizing Conjecture 5.6 alone (`n ≥ 1 ∧ IsConnected G ∧ MinDegAtLeast G 3 ∧ HasGirth G 7 ∧ IsWellVeCovered G → False`);
- Sanity witness `sanity_K3_well_ve_covered` on $K_3$.

## Sources

- Yasemin Büyükçolak and Kirsti Kuenzel, *Girth Bounds for Well-ve-Covered Graphs*, [arXiv:2612.08962](https://arxiv.org/abs/2612.08962) (v1, December 5, 2026, Abstract & Section 5 Conjecture 5.6).

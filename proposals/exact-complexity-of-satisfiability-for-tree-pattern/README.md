# Exact Complexity of Satisfiability for Tree Patterns over Undirected Example Graphs

## Question

Let $\Delta = (G^+, \bar{L})$ be a positive graph-example dataset consisting of finite vertex-labeled **undirected** graphs $G^+ = \{g_1, \dots, g_m\}$ together with a tuple $\bar{L}$ of distinguished vertex labels that must be covered. A **tree pattern** $p$ is a rooted tree whose vertices carry labels (possibly including wildcards) and whose edges represent child or descendant relationships, together with output variables/distinguished bindings corresponding to $\bar{L}$. Under either injective ($1{:}1$) or arbitrary ($1{:}m$) embedding semantics, the **satisfiability problem** asks whether there exists at least one tree pattern $p$ that embeds into every positive example $g_i \in G^+$ while covering the distinguished labels $\bar{L}$.

What is the exact computational complexity class of deciding satisfiability for tree patterns over positive datasets of undirected graphs?

**Open Problem (`LIPIcs.ICDT.2015.127`, Table 1 & Section 7):** *"For undirected graphs, the precise complexity of satisfiability is unknown; however satisfiability is at least NP-hard."*

## Known

From the source abstract (arXiv:2607.14617):

> "Unordered trees are useful for modeling hierarchical structures in which the order among siblings is irrelevant."


- Cohen and Weiss (`LIPIcs.ICDT.2015.127`; extended version *ACM Trans. Database Syst.* **41**(2), 2016) systematically classified the satisfiability, polynomial-time learnability, and minimal-pattern learning problems across example datasets (positive-only vs. positive-and-negative, label uniqueness constraints, wildcard/descendant edges, and $1{:}1$ vs. $1{:}m$ embeddings).
- For **directed** graphs, satisfiability is $\mathrm{PSPACE}$-complete in the general arbitrary-labeling setting with descendant edges, and falls to $\mathrm{P}$ or $\mathrm{NP}$-complete under uniqueness or structural restrictions.
- For **undirected** graphs, satisfiability is proved $\mathrm{NP}$-hard, but matching upper bounds (e.g., $\mathrm{NP}$ vs. $\mathrm{PSPACE}$) remain unresolved across ICDT 2015, the 2016 *TODS* journal version (`doi:10.1145/2890492`), and subsequent 2024–2026 tree-pattern reverse-engineering literature (`arXiv:2607.14617`, `arXiv:2607.01704`).

## Sources

- Sara Cohen and Yaacov Y. Weiss, "Learning Tree Patterns from Example Graphs", *18th International Conference on Database Theory (ICDT 2015)*, LIPIcs Vol. 31, pp. 127–143, [doi:10.4230/LIPIcs.ICDT.2015.127](https://doi.org/10.4230/LIPIcs.ICDT.2015.127).
- Sara Cohen and Yaacov Y. Weiss, "The Complexity of Learning Tree Patterns from Example Graphs", *ACM Transactions on Database Systems* **41**(2):14:1–14:44 (2016), [doi:10.1145/2890492](https://doi.org/10.1145/2890492).

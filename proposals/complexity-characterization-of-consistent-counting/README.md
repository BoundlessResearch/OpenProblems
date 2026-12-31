# Complexity Characterization of Consistent Counting Query Answering Beyond Cparsimony

## Question

Let $q(\vec{z}, \vec{w})$ be a full (quantifier-free) self-join-free conjunctive query with grouping variables $\vec{z}$ and remaining variables $\vec{w}$, over a relational schema with primary-key constraints. On an inconsistent database instance $\mathbf{db}$, under the range-consistent semantics of Arenas, Bertossi, and Chomicki (`ICDT 2001`), the query $\mathsf{cqacnt}(q(\vec{z}, \vec{w}), \vec{z})$ returns every pair $(\vec{c}, [m, n])$ such that $m \le i \le n$ are tight lower and upper bounds over all maximal primary-key repairs $r \subseteq \mathbf{db}$ on the number $i$ of distinct $\vec{w}$-tuples satisfying $r \models q(\vec{c}, \vec{w})$.

Amezian El Khalfioui and Wijsen (`LIPIcs.ICDT.2023.23` / `arXiv:2211.04134v3`) define **parsimonious counting** (computing $\mathsf{cqacnt}$ by executing two first-order queries—one for lower bounds and one for upper bounds—followed by simple group counting) and prove that a self-join-free conjunctive query $q'(\vec{z}) := \exists \vec{w}\,[q]$ admits parsimonious counting if and only if $q'(\vec{z}) \in \mathsf{C}_{\mathsf{parsimony}}$. What is the exact data complexity of $\mathsf{cqacnt}(q(\vec{z}, \vec{w}), \vec{z})$ when $q'(\vec{z})$ lies outside $\mathsf{C}_{\mathsf{parsimony}}$—even under the assumption that $q'(\vec{z})$ has a consistent first-order rewriting (equivalently, an acyclic attack graph)?

**Open Problem (`LIPIcs.ICDT.2023.23` / `arXiv:2211.04134v3`, Section 9 "Conclusion and Future Work"):** *"It remains an open question to characterize this complexity if $q'(\vec{z})$ is not in $\mathsf{C}_{\mathsf{parsimony}}$, even if it has a consistent first-order rewriting."*

## Known

From the source abstract (arXiv:2211.04134):

> "The problem of consistent query answering for primary keys and self-join-free conjunctive queries has been intensively studied in recent years and is by now well understood."


- By Koutris and Wijsen, consistent query answering $\mathsf{CERTAINTY}(q'(\vec{z}))$ for self-join-free conjunctive queries exhibits an FO / $\mathsf{L}$-complete / $\mathsf{coNP}$-complete trichotomy, and admits a consistent first-order rewriting iff the attack graph of $q'(\vec{z})$ is acyclic.
- Since $\mathbf{db} \models_{\mathsf{cqa}} q'(\vec{c})$ iff $\mathsf{cqacnt}$ returns $(\vec{c}, [m, n])$ with $m \ge 1$, computing $\mathsf{cqacnt}$ is at least as hard as $\mathsf{CERTAINTY}(q'(\vec{z}))$.
- Outside $\mathsf{C}_{\mathsf{parsimony}}$, FO-rewritability of $q'(\vec{z})$ does *not* ensure tractability of $\mathsf{cqacnt}$: Proposition 7 (`Proposition 4.1` in `arXiv:2211.04134v3`) constructs a query $q(z) = \exists x_1\exists x_2\exists x_3\exists y\, Z(z) \land \bigwedge_{i=1}^3 (R_i(x_i, y) \land S_i(x_i, y))$ whose attack graph is edgeless (hence FO-rewritable) yet computing $\mathsf{cqacnt}$ is $\mathsf{NP}$-hard by reduction from 3-Dimensional Matching; conversely, Example 9 (`Example 4.2`) exhibits a query $q(z) = \exists x\exists y\, R(z, x) \land S(x, y) \notin \mathsf{C}_{\mathsf{parsimony}}$ whose range bounds remain computable in first-order logic with nested group counting.
- Complete syntactic or graph-theoretic criteria classifying the complexity of $\mathsf{cqacnt}(q(\vec{z}, \vec{w}), \vec{z})$ outside $\mathsf{C}_{\mathsf{parsimony}}$ remain open.

## Sources

- Aziz Amezian El Khalfioui and Jef Wijsen, "Consistent Query Answering for Primary Keys and Conjunctive Queries with Counting", *26th International Conference on Database Theory (ICDT 2023)*, LIPIcs Vol. 255, pp. 23:1–23:19, [doi:10.4230/LIPIcs.ICDT.2023.23](https://doi.org/10.4230/LIPIcs.ICDT.2023.23); extended version [arXiv:2211.04134v3](https://arxiv.org/abs/2211.04134), Feb 9, 2024, Sections 4, 5, and 9.

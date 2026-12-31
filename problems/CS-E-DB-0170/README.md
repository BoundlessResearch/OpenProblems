# Polynomial-Time Containment for Conjunctive Queries with Semi-Interval Arithmetic Comparisons over Tractable CQ Classes

## Question

Consider conjunctive queries with arithmetic comparisons ($\mathrm{CQAC}$s) evaluated over an infinite, totally densely ordered domain (such as $\mathbb{Q}$ or $\mathbb{R}$), where comparisons have the form $X \theta Y$ for $\theta \in \{<, >, \le, \ge, =, \neq\}$, and left (resp. right) semi-interval comparisons ($\mathrm{LSI}$s, resp. $\mathrm{RSI}$s) restrict comparisons to the form $X < c$ or $X \le c$ (resp. $X > c$ or $X \ge c$). In `arXiv:2008.10986v3` (Section 5), the authors studied $\mathrm{RSI1}$ disjoint-AC pairs $(Q_1, Q_2)$ where $Q_1, Q_2$ have closed arithmetic comparisons, no comparison joins single-mapping variables of $Q_1$ with non-single-mapping variables of $Q_1$, and the comparisons on non-single-mapping variables are semi-interval with at most one $\mathrm{RSI}$.

**Open Conjecture (`arXiv:2008.10986v3`, Section 8):** For many classes of $\mathrm{CQAC}$ queries obtained by combining the Section 5 semi-interval restrictions with a containing query whose relational subgoals belong to a class of conjunctive queries ($\mathrm{CQ}$s) with polynomial-time containment testing—for instance, when the relational subgoals of the containing query $Q_1$ form an acyclic hypergraph and there are only several closed $\mathrm{LSI}$s and one closed $\mathrm{RSI}$ on the nondistinguished variables—can query containment $Q_2 \sqsubseteq Q_1$ be decided in polynomial time?

## Known

From the source abstract (arXiv:2008.10986):

> "We often add arithmetic to extend the expressiveness of query languages and study the complexity of problems such as testing query containment and finding certain answers in the framework of answering queries using views."


- Afrati and Damigos (`arXiv:2008.10986v3`, 2020) proved that when $(Q_1, Q_2)$ is an $\mathrm{RSI1}$ disjoint-AC pair (or symmetrically $\mathrm{LSI1}$ disjoint-AC pair) over general relational schemas, testing $Q_2 \sqsubseteq Q_1$ is in $\mathrm{NP}$ (and $\mathrm{NP}$-complete in general), and gave polynomial-time algorithms for computing certain answers via Datalog-with-AC maximally contained rewritings ($\mathrm{CQAC}^-$ views for $\mathrm{RSI1}^+$ queries in `arXiv:2008.10986v3`, Section 7; extended to arbitrary $\mathrm{CQAC}$ views for $\mathrm{RSI1}$ queries in `arXiv:2509.10138v3`, Section 12).
- In their May 2026 follow-up (`arXiv:2509.10138v3`, Section 16 Conclusions), Afrati and Damigos explicitly keep this open, noting specifically that when the relational subgoals of the containing query form an acyclic hypergraph (for which pure $\mathrm{CQ}$ containment is in $\mathrm{P}$) together with several closed $\mathrm{LSI}$s and a single closed $\mathrm{RSI}$, whether $\mathrm{CQAC}$ containment can be tested in polynomial time remains open.
- Earlier in `arXiv:2008.10986v3` (and in `arXiv:2509.10138v3`), they established a sharp boundary between $\mathrm{NP}$ and $\Pi_2^p$-completeness for open vs. closed $\mathrm{LSI}$ comparisons, while the complexity with two closed $\mathrm{LSI}$s and two closed $\mathrm{RSI}$s also remains open.

## Sources

- Foto N. Afrati and Matthew Damigos, "On the complexity of query containment and computing certain answers in the presence of ACs", [arXiv:2008.10986v3](https://arxiv.org/abs/2008.10986), Nov 2020, Section 5 and Section 8.
- Foto N. Afrati and Matthew Damigos, "Semi-interval Comparison Constraints in Query Containment and Their Impact on Certain Answer Computation", [arXiv:2509.10138v3](https://arxiv.org/abs/2509.10138), May 2026, Section 16.

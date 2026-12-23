# For fixed $k\ge2$, is deciding semantic tree-width at most $k$ of UC2RPQs ExpSpace-complete?

## Question

A UC2RPQ is a finite union of conjunctive two-way regular path queries over an edge-labelled graph alphabet (regular languages given by NFAs over the letters and their inverses). Its semantic tree-width is at most $k$ if it is equivalent, over all finite graph databases, to a UC2RPQ each of whose disjuncts has tree-width at most $k$ (tree-width of the graph on variables with atoms as edges). For a fixed $k$, the semantic tree-width $k$ problem takes a UC2RPQ and asks whether its semantic tree-width is at most $k$. For $k>1$, is this problem ExpSpace-complete, i.e. (since ExpSpace-hardness is known) is it in ExpSpace?

## Known

Figueira and Morvan (Semantic Tree-Width and Path-Width of Conjunctive Regular Path Queries, LMCS 21(1) 2025, arXiv:2212.01679v6), Theorem 1.3: for each $k\ge1$ the semantic tree-width $k$ problem (and its one-way variant) is decidable, in 2ExpSpace and ExpSpace-hard; for $k=1$ it is ExpSpace-complete (also shown by Barceló, Romero and Vardi, 2016). Their Question 10.1 asks: "For k > 1, is the semantic tree-width k problem ExpSpace-complete?" They note that ExpSpace containment between a C2RPQ and a summary query would give ExpSpace membership; for queries using only expressions $a^*$ and $a_1+\dots+a_n$ the problem is in $\Pi^p_2$. December 2026 arXiv searches (abstract and title queries on semantic tree-width and regular path queries) and a web search found no ExpSpace upper bound for $k\ge2$. Related but different site entries: CS-E-DB-0051 (CRPQ minimisation), CS-E-DB-0099 (semantic acyclicity under keys).

## Sources

- [Semantic Tree-Width and Path-Width of Conjunctive Regular Path Queries](https://arxiv.org/abs/2212.01679)

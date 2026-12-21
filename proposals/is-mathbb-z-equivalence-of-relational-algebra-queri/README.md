# Is $\mathbb{Z}$-equivalence of relational-algebra queries with respect to relational-algebra views in PSPACE?

## Question

Under $\mathbb{Z}$-semantics a relation is a function from tuples to signed integer multiplicities, and relational algebra (selection, projection, product, union and difference) acts on such $\mathbb{Z}$-relations. Given a base schema, a set of non-recursive relational-algebra view definitions over the base, and two relational-algebra queries $q_1,q_2$ over base and view relations, call $q_1$ and $q_2$ $\mathbb{Z}$-equivalent with respect to the views if they return equal tuple multiplicities on every schema-valid finite base $\mathbb{Z}$-instance (with the views materialized). Is deciding this $\mathbb{Z}$-equivalence with respect to views in $\mathsf{PSPACE}$?

## Known

Green, Ives and Tannen, "Reconcilable Differences" (Theory of Computing Systems 49(2), 2011; ICDT 2009), Remark 4.5 conjecture that $\mathbb{Z}$-equivalence of relational-algebra queries with respect to relational-algebra views can be checked in $\mathsf{PSPACE}$, by comparing counts of isomorphic conjunctive queries in the converted and unfolded representations. Plain $\mathbb{Z}$-equivalence (no views) is decidable, reducing to equivalence of unions of conjunctive queries, and the with-views problem is GI-hard (Proposition 3.8); the $\mathsf{PSPACE}$-membership conjecture is open, with no 2025–2026 resolution found. The site entries CS-E-DB-0003, CS-E-DB-0016 and CS-E-DB-0080 are bag-semantics conjunctive-query equivalence/containment, a different setting (no signed multiplicities, no views). Caveat: this is the $\mathsf{PSPACE}$-membership side only (a negative answer means the problem is harder than $\mathsf{PSPACE}$); and the exact Remark 4.5 sentence sits in a CID-font PDF that could not be verified verbatim — a reviewer should confirm against the TOCS 2011 paper.

## Sources

- [Reconcilable Differences](https://www.cis.upenn.edu/~zives/research/diffs-tocs.pdf)

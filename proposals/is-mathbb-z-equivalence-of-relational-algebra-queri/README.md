# Is $\mathbb{Z}$-equivalence of relational-algebra queries with respect to relational-algebra views in PSPACE?

## Question

Fix a domain $D$ and a base relational schema $\Sigma$. Under $\mathbb{Z}$-semantics, a $\mathbb{Z}$-relation is a finite-support function mapping tuples over $D$ to signed integer multiplicities in $\mathbb{Z}$. Consider positive-plus-difference relational algebra ($\mathrm{RA}$) built from base relations, the empty relation $\emptyset$, equality-only selections ($A = B$, $A = c$, $\mathrm{true}$, $\mathrm{false}$—excluding built-in inequalities/non-equalities), projection, renaming, Cartesian product (equivalently natural join), union, and difference, acting on $\mathbb{Z}$-relations.

Given a base schema $\Sigma$, a finite set of non-recursive $\mathrm{RA}$ view definitions defined purely over $\Sigma$ (as in Section 4.2 of Green, Ives, and Tannen, 2011), and two $\mathrm{RA}$ queries $q_1, q_2$ over base and view relations, $q_1$ and $q_2$ are *$\mathbb{Z}$-equivalent with respect to the views* if they evaluate to equal tuple multiplicities on every schema-valid finite-support base $\mathbb{Z}$-instance (with the views materialized). Is deciding $\mathbb{Z}$-equivalence of $\mathrm{RA}$ queries with respect to $\mathrm{RA}$ views in $\mathsf{PSPACE}$?

## Known

Todd J. Green, Zachary G. Ives, and Val Tannen ("Reconcilable Differences", *Theory of Computing Systems* 49(2):460–488, August 2011; preliminary version in ICDT 2009, pp. 212–224) prove that $\mathbb{Z}$-equivalence of differences of unions of conjunctive queries (DUCQs) without views is $\mathsf{GI}$-complete (Proposition 3.8, p. 10), note a $\mathsf{PSPACE}$ upper bound for plain $\mathrm{RA}$ $\mathbb{Z}$-equivalence without views (§3.1, p. 9, immediately after Corollary 3.4, with exact complexity open), and prove decidability of $\mathrm{RA}$ $\mathbb{Z}$-equivalence with respect to $\mathrm{RA}$ views (Corollary 4.4, p. 14).

In Remark 4.5 (pp. 14–15), they state verbatim: *"Proposition 3.8 gives a GI-hard lower bound on the problems, and we conjecture that Z-equivalence of RA queries w.r.t. RA views can be checked in PSPACE (by comparing counts of isomorphic CQs in the converted and unfolded DUCQs, without actually performing the full conversion and unfolding). Establishing the exact complexity may be difficult, for the same reasons we gave in Remark 3.5."* (Remark 3.5 highlights connections to Polynomial Identity Testing; the sentence immediately following Remark 4.5 on p. 15 reads: *"In addition to their use for showing decidability, the term rewrite rules can be very valuable in the search for reformulations."*)

Distinct from site entries CS-E-DB-0003, CS-E-DB-0010, CS-E-DB-0016, CS-E-DB-0080, and CS-E-DB-0094 (bag-semantics / other CQ equivalence settings without signed multiplicities and views). No published resolution of Remark 4.5 was found through December 2026.

## Sources

- [Reconcilable Differences (Theory of Computing Systems 49(2):460–488, August 2011)](https://www.cis.upenn.edu/~zives/research/diffs-tocs.pdf)
- [Reconcilable Differences (ICDT 2009, pp. 212–224)](https://openproceedings.org/2009/conf/icdt/GreenIT09.pdf)

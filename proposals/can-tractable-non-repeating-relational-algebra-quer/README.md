# Can tractable non-repeating relational algebra queries on tuple-independent databases be recognised in polynomial time?

## Question

A non-repeating relational algebra (1RA) query uses base relations, projection, equi-join, difference and union with non-repeating relation symbols and distinct base attribute names; a Boolean query has empty exported schema. Such a query is tractable iff its probability evaluation $\Pr(Q(D)=\text{true})$ has polynomial-time data complexity over tuple-independent probabilistic databases. Can the set of tractable Boolean 1RA queries be recognised in polynomial time in the size of the query?

## Known

Fink and Olteanu ("Dichotomies for Queries with Negation in Probabilistic Databases", ACM TODS 41(1), 2016, Section 7.2) give a characterisation of tractable 1RA queries and state verbatim: "It is open whether the characterisation of tractable non-repeating relational algebra queries can be done more efficiently than following this procedure via RC-hierarchical $\exists$-consistency, which incurs an exponential blowup in the size of the query." The source asks only for a more efficient procedure; the Lean record states the crisp sharpening "recognition is in P" (noted below). Distinct from CS-E-DB-0026 (equal power of intensional and extensional methods) and CS-E-DB-0038 (UCQ reliability classification). No 2025--2026 resolution was found.

## Sources

- [Dichotomies for Queries with Negation in Probabilistic Databases (ACM TODS 2016)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-tods16.pdf)

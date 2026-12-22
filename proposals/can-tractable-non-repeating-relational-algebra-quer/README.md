# Can tractable non-repeating relational algebra queries on tuple-independent databases be recognised in polynomial time?

## Question

Under set semantics, a non-repeating relational algebra (`1RA`) query is built from base relation symbols (each occurring at most once across the entire query, including across union branches, with distinct base attribute names), selection ($\sigma_{A \theta c}$, matching `fo-tods16` §2.1), projection, equi-join, difference, and union (with explicit attribute-renaming/mapping $\rho$ aligning schemas across difference and union). A Boolean `1RA` query has empty exported schema. Over tuple-independent probabilistic databases $D$ whose tuple probabilities are binary-encoded rationals in $[0, 1]$, a fixed Boolean query $Q$ is *tractable* if exact probability evaluation $\Pr(Q(D) = \mathrm{true})$ lies in $\mathsf{FP}$ under data complexity (polynomial time in $|D|$ for fixed $Q$).

Given a Boolean `1RA` query $Q$ (measured by syntactic query size $|Q|$), can the set of tractable Boolean `1RA` queries be recognized in polynomial time in $|Q|$?

## Known

Robert Fink and Dan Olteanu ("Dichotomies for Queries with Negation in Probabilistic Databases", *ACM Transactions on Database Systems* 41(1), Article 4, February 2016, doi:10.1145/2877203; author preprint `fo-tods16.pdf`, October 2015) establish a complete $\mathsf{FP}$ vs. $\mathsf{\#P}$-hard dichotomy for non-repeating relational algebra *without union* (`1RA-`), and in Section 7 (specifically Section 7.2) discuss the difficulties of extending this dichotomy to non-repeating relational calculus with negation and non-repeating relational algebra *with union* (`1RA`). In their PODS 2014 companion paper (`fo-pods14.pdf`) and slides (`fo-pods14-slides.pdf`, p. 26), translating queries into relational calculus with existential quantification (`RC∃`) and testing `RC`-hierarchicality together with `∃`-consistency is presented as a possible (though expensive) sufficient approach rather than a proven complete polynomial-time decision procedure for `1RA` with union; moreover, `fo-pods14.pdf` gives a conservative non-elementary upper bound on the `RC∃` translation size in general (singly exponential only when every projection $\pi_{-X}(Q)$ that is a right descendant of a difference operator has $X$ root in $Q$). Whether tractable Boolean `1RA` queries (with union) can be recognized in polynomial time in $|Q|$ remains open.

Distinct from site entries `CS-E-DB-0026` (intensional vs. extensional methods), `CS-E-DB-0038` (UCQ reliability classification), and `CS-E-DB-0057`. arXiv and web searches conducted in December 2026 found no polynomial-time recognition algorithm for tractable Boolean `1RA` queries on tuple-independent probabilistic databases.

## Sources

- [Dichotomies for Queries with Negation in Probabilistic Databases (ACM TODS 41(1), Art. 4, Feb 2016; doi:10.1145/2877203)](https://doi.org/10.1145/2877203)
- [Author Preprint (Oct 2015, fo-tods16.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-tods16.pdf)
- [PODS 2014 Companion Paper (fo-pods14.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-pods14.pdf)
- [PODS 2014 Slides (fo-pods14-slides.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-pods14-slides.pdf)

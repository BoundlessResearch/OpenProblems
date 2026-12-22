# Can tractable non-repeating relational algebra queries on tuple-independent databases be recognised in polynomial time?

## Question

Under set semantics, a non-repeating relational algebra (`1RA`) query is built from base relation symbols (each occurring at most once across the entire query, including across union branches, with distinct base attribute names), selection ($\sigma_{A \theta c}$, matching `fo-tods16` §2.1), projection, equi-join, difference, and union (with explicit attribute-renaming/mapping $\rho$ aligning schemas across difference and union). A Boolean `1RA` query has empty exported schema. Over tuple-independent probabilistic databases $D$ whose tuple probabilities are binary-encoded rationals in $[0, 1]$, a fixed Boolean query $Q$ is *tractable* if exact probability evaluation $\Pr(Q(D) = \mathrm{true})$ lies in $\mathsf{FP}$ under data complexity (polynomial time in $|D|$ for fixed $Q$).

Given a Boolean `1RA` query $Q$ (measured by syntactic query size $|Q|$), can the set of tractable Boolean `1RA` queries be recognized in polynomial time in $|Q|$?

## Known

Robert Fink and Dan Olteanu ("Dichotomies for Queries with Negation in Probabilistic Databases", *ACM Transactions on Database Systems* 41(1), Article 4, February 2016, doi:10.1145/2877203; author preprint `fo-tods16.pdf`, October 2015) establish a complete $\mathsf{FP}$ vs. $\mathsf{\#P}$-hard dichotomy for non-repeating relational algebra *without union* (`1RA-`). In **Section 7.1** (*"Non-repeating relational algebra"*, `fo-tods16.pdf`, p. 1:41), they discuss extending this result to non-repeating relational algebra *with union* (`1RA`)—while **Section 7.2** (*"Non-repeating `RC∃`"*) discusses differences between non-repeating `RA` and non-repeating `RC∃`—and note that translating into `RC∃` and testing `RC`-hierarchicality together with `∃`-consistency is a sufficient (though expensive) approach (citing the `#P`-hard example $\pi_\emptyset[S - (R \bowtie S_1 \cup T \bowtie S_2)]$, without proving a general `#P`-hardness converse for `1RA` with union). Section 7.1 closes verbatim: *"It is open whether the characterisation of tractable non-repeating relational algebra queries can be done more efficiently than following this procedure via RC-hierarchical $\exists$-consistency, which incurs an exponential blowup in the size of the query."* Section 7.1 cross-references the end of **Section 3.1** of `fo-tods16.pdf` (matching their PODS 2014 companion paper `fo-pods14.pdf` and slides `fo-pods14-slides.pdf`, p. 26), where the conservative non-elementary upper bound on the `RC∃` translation size is stated for `1RA-` in general (singly exponential when every projection $\pi_{-X}(Q)$ that is a right descendant of a difference operator has $X$ root in $Q$).

Distinct from site entries `CS-E-DB-0026` (intensional vs. extensional methods), `CS-E-DB-0038` (UCQ reliability classification), and `CS-E-DB-0057`. arXiv and web searches conducted in December 2026 found no polynomial-time recognition algorithm for tractable Boolean `1RA` queries on tuple-independent probabilistic databases.

## Sources

- [Dichotomies for Queries with Negation in Probabilistic Databases (ACM TODS 41(1), Art. 4, Feb 2016; doi:10.1145/2877203)](https://doi.org/10.1145/2877203)
- [Author Preprint (Oct 2015, fo-tods16.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-tods16.pdf)
- [PODS 2014 Companion Paper (fo-pods14.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-pods14.pdf)
- [PODS 2014 Slides (fo-pods14-slides.pdf)](https://www.cs.ox.ac.uk/people/dan.olteanu/papers/fo-pods14-slides.pdf)

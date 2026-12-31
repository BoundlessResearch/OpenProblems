# Finite Axiomatisability of Positive Relation Algebras with Constants Under Horn or First-Order Axioms

## Question

Consider the positive fragments of Tarski's calculus of binary relations over signatures with composition $(\cdot)$, intersection $(\cap)$, and constants: specifically $\mathrm{SP}1 = (\cdot, \cap, 1)$, $\mathrm{SP}\top = (\cdot, \cap, \top)$, and $\mathrm{SP}1\top = (\cdot, \cap, 1, \top)$, where $1$ denotes the identity relation and $\top$ denotes the universal relation. Let $\mathrm{Rel}$ denote the class of algebras representable as concrete algebras of binary relations over some set $U$.

Doumane and Pous (CONCUR 2020) proved that on $\mathrm{SP}1$, $\mathrm{SP}\top$, and $\mathrm{SP}1\top$, $\mathrm{Rel}$ is not finitely axiomatisable by any finite set of equations or inequations.

**Open Problem (Doumane and Pous, CONCUR 2020, Section 7, p. 29:15):** Does the finite axiomatisability status of $\mathrm{Rel}$ over $\mathrm{SP}1$, $\mathrm{SP}\top$, or $\mathrm{SP}1\top$ change if more flexible axiom shapes—specifically universal Horn sentences (quasi-equations) or arbitrary first-order formulas—are allowed?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CONCUR.2020.29):

> "We study the equational theories of composition and intersection on binary relations, with or without their associated neutral elements (identity and full relation)."


- **Non-finite equational basis:** Doumane and Pous (CONCUR 2020) established via graph homomorphism characterizations that the equational (and inequational) theories of binary relations over $\mathrm{SP}1$, $\mathrm{SP}\top$, and $\mathrm{SP}1\top$ have no finite equational axiomatisation, complementing Andréka and Bredikhin's (1995) and Andréka and Mikulás's (2011) work on positive relation algebras.
- **Subsequent progress:** Doumane (MFCS 2021) extended the graph homomorphism characterization to the full universal first-order theory of relations (showing decidability of the positive universal fragment), and Doumane (RAMiCS 2021) proved that the quasivariety of representable semilattice-ordered monoids is not a variety. Neither result settles whether $\mathrm{Rel}$ over $\mathrm{SP}1$, $\mathrm{SP}\top$, or $\mathrm{SP}1\top$ has a finite Horn or first-order axiomatisation.
- **Lean 4 formalization:** The canonical universal-Horn basis question for $\mathrm{SP}1$ is formalized constructively in `SE1135.lean` (`Boundless.Problems.Curated.SE1135.se1135_finite_horn_basis_sp1`) and verified on AXLE (`lean-4.36.0`).

## Sources

- Amina Doumane and Damien Pous, *Non Axiomatisability of Positive Relation Algebras with Constants, via Graph Homomorphisms*, CONCUR 2020, LIPIcs Vol. 171, Article 29, pp. 29:1–29:16, [`LIPIcs.CONCUR.2020.29`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol171-concur2020/LIPIcs.CONCUR.2020.29/LIPIcs.CONCUR.2020.29.pdf) (Section 7, p. 29:15).
- Amina Doumane, *Graph Characterization of the Universal Theory of Relations*, MFCS 2021, LIPIcs Vol. 202, Article 41, pp. 41:1–41:15, [`doi:10.4230/LIPIcs.MFCS.2021.41`](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2021.41).
- Amina Doumane, *The Class of Representable Semilattice-Ordered Monoids Is Not a Variety*, RAMiCS 2021, LNCS 13027, pp. 144–158, [`hal-03404551`](https://hal.science/hal-03404551).

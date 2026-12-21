# Is there a class of hypergraphs of unbounded fractional hypertree width whose CSP is solvable in polynomial time?

## Question

For a class $\mathcal H$ of hypergraphs, $\mathrm{CSP}(\mathcal H)$ is the constraint satisfaction problem restricted to instances whose constraint hypergraph lies in $\mathcal H$, with constraints given by explicit lists of allowed tuples. The fractional hypertree width of $H$ is the minimum over tree decompositions of the maximum fractional edge cover number of a bag. Is there a class $\mathcal H$ of unbounded fractional hypertree width such that $\mathrm{CSP}(\mathcal H)$ is solvable in polynomial time (on instances promised to have hypergraph in $\mathcal H$)?

## Known

Grohe and Marx (Constraint Solving via Fractional Edge Covers, SODA 2006 / ACM TALG 2014, arXiv:1711.04506) prove that $\mathrm{CSP}(\mathcal H)$ is polynomial-time solvable when $\mathcal H$ has bounded fractional hypertree width, and write: "with respect to polynomial-time solvability, bounded fractional hypertree width is still the most general known tractability condition and it is an open question whether there are classes H with unbounded fractional hypertree width such that Csp(H) is polynomial-time solvable." Marx (J. ACM 2013) showed that bounded submodular width characterises fixed-parameter tractability (under ETH); for bounded-arity classes Grohe (J. ACM 2007) showed polynomial time coincides with bounded treewidth (assuming FPT $\ne$ W[1]). Partial progress: Lanzinger (FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns, arXiv:2609.21840, 2026) proves, assuming FPT $\ne$ W[1], that for classes of bounded incidence degeneracy or bounded primal independence number polynomial-time solvability is characterised by bounded fractional hypertree width, and that for every r.e. class fixed-parameter tractability implies quasi-polynomial-time solvability; the general question remains open. The formulation is a promise problem (the class need not be decidable), as in Grohe–Marx. Alternative field: complexity. Related entries: recognising bounded sc-fhw (CS-E-DB-0101) and counting in time $m^{\mathrm{subw}(H)}$ (CS-E-DB-0108).

## Sources

- [Constraint Solving via Fractional Edge Covers](https://arxiv.org/abs/1711.04506)
- [FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns](https://arxiv.org/abs/2609.21840)

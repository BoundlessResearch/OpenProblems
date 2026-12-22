# Is there a class of hypergraphs of unbounded fractional hypertree width whose CSP is solvable in polynomial time?

## Question

Let $\mathcal{H}$ be a class of finite hypergraphs (each with nonempty hyperedges and no isolated vertices). The constraint satisfaction problem $\mathrm{CSP}(\mathcal{H})$ is restricted to instances over **finite domains** whose constraint hypergraph lies in $\mathcal{H}$, with constraints given by explicit lists of allowed tuples (Grohe and Marx, §2.1–2.2). For a hypergraph $H = (V(H), E(H))$, the fractional edge-cover number $\rho_H^*(B_t)$ of a bag $B_t \subseteq V(H)$ in a tree decomposition is the minimum total weight $\sum_{e \in E(H)} \gamma(e)$ of a fractional edge cover $\gamma : E(H) \to [0, 1]$ covering every vertex in $B_t$ (using hyperedges of $H$, equivalently $H[B_t]$, not only hyperedges contained inside $B_t$), and the fractional hypertree width of $H$ is the minimum over all tree decompositions of $\max_t \rho_H^*(B_t)$.

Is there a class $\mathcal{H}$ of finite hypergraphs of unbounded fractional hypertree width such that $\mathrm{CSP}(\mathcal{H})$ is solvable in polynomial time (on instances promised to have hypergraph in $\mathcal{H}$)? *(A negative answer naturally requires a standard complexity assumption such as $\mathrm{P} \ne \mathrm{NP}$ or $\mathrm{FPT} \ne \mathrm{W}[1]$.)*

## Known

Martin Grohe and Dániel Marx ("Constraint Solving via Fractional Edge Covers", SODA 2006 / *ACM Trans. Algorithms* 2014, `arXiv:1711.04506v1`, end of Section 1) prove that $\mathrm{CSP}(\mathcal{H})$ is polynomial-time solvable whenever $\mathcal{H}$ has bounded fractional hypertree width, and write verbatim: *"with respect to polynomial-time solvability, bounded fractional hypertree width is still the most general known tractability condition and it is an open question whether there are classes H with unbounded fractional hypertree width such that Csp(H) is polynomial-time solvable."*

For **recursively enumerable** classes $\mathcal{H}$, Marx (*J. ACM* 2013) showed that bounded submodular width characterizes fixed-parameter tractability (originally under ETH), and for recursively enumerable classes of bounded-arity relational structures, Grohe (*J. ACM* 2007) showed that polynomial-time solvability coincides with **bounded treewidth modulo homomorphic equivalence** (cores) assuming $\mathrm{FPT} \ne \mathrm{W}[1]$.

Recent partial progress by Matthias Lanzinger ("FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns", `arXiv:2609.21840v2`, 2 November 2026) proves for **recursively enumerable** classes $\mathcal{H}$ (Theorems 1.2, 1.3, and 4.1), assuming $\mathrm{FPT} \ne \mathrm{W}[1]$, that for classes of bounded incidence degeneracy or bounded primal independence number, polynomial-time solvability is characterized by bounded fractional hypertree width, and that for every r.e. class fixed-parameter tractability implies quasi-polynomial-time solvability. Notably, whereas `arXiv:2609.21840v1` (18 September 2026, titled *FPT=PTIME...*) assumed ETH, `v2` (2 November 2026) also proves Marx's characterization under $\mathrm{FPT} \ne \mathrm{W}[1]$ (Theorem 1.4) in light of October 2026 claimed ETH refutations (currently under independent review). The general question for arbitrary classes of unbounded fractional hypertree width remains open as of December 2026.

The formulation is a promise problem (the class need not be decidable), as in Grohe–Marx. Related site entries: recognizing bounded sc-fhw (`CS-E-DB-0101`) and counting in time $m^{\mathrm{subw}(H)}$ (`CS-E-DB-0108`).

## Sources

- [Grohe & Marx, Constraint Solving via Fractional Edge Covers (arXiv:1711.04506v1)](https://arxiv.org/abs/1711.04506)
- [Lanzinger, FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns (arXiv:2609.21840v2, 2 Nov 2026)](https://arxiv.org/abs/2609.21840)

# Can the CI-polymatroid bound on the output size of a join query be strictly smaller than the polymatroid bound?

## Question

For a full conjunctive query $Q$ with variable set $V$ and statistics given by degree constraints $h(Y)-h(X)\le d$ (with $X\subseteq Y$ inside an atom, and a cardinality constraint for each atom), the polymatroid bound is the maximum of $h(V)$ over polymatroids $h$ satisfying the constraints. The CI-polymatroid bound adds the constraints $I_h(A;B\mid S)=0$, i.e. $h(AS)+h(BS)=h(ABS)+h(S)$, whenever $S$ separates $A$ from $B$ in the primal graph of $Q$ (these hold for the uniform distribution on the query output, which factorises over the atoms). Are there a query and degree statistics for which the CI-polymatroid bound is strictly smaller than the polymatroid bound?

## Known

Abo Khamis, Ngo and Suciu ('Query Optimization and Evaluation via Information Theory: A Tutorial', arXiv:2604.04893, Section 10) ask: "Are there example queries and statistics where the CI-polymatroid bound (CI-submodular width) is strictly better than the polymatroid bound (submodular width)?", citing the question to Abo Khamis's open problem in Dagstuhl Seminar 22301 (Dagstuhl Reports 12(7), Section 3.1). Their footnote says that for the 4-cycle query adding CI constraints provably does not improve the bound, "but there is no general proof for any query". The follow-up question is whether PANDA can be extended to run in CI-submodular width time. Scope: this entry, and its Lean statement, uses degree constraints only; a "yes" answers the question, but a "no" for degree constraints would not cover the $\ell_p$-norm statistics the tutorial also allows. Related entries: complexity of the polymatroid bound and joins (CS-E-DB-0089, CS-E-DB-0103, CS-E-DB-0110) and CI implication (CS-E-DB-0095, CS-E-DB-0111). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Query Optimization and Evaluation via Information Theory: A Tutorial](https://arxiv.org/abs/2604.04893)
- [Dagstuhl Reports 12(7), Seminar 22301](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume12/issue07/22301/DagRep.12.7.180/DagRep.12.7.180.pdf)

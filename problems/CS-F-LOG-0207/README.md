# Does deletion substitution redundancy without new variables polynomially simulate extended resolution?

## Question

Let $\mathrm{DSR}^-$ denote the deletion substitution redundancy propositional proof system restricted to clauses and substitution witnesses over the input alphabet (zero new variables, $e = 0$). Does $\mathrm{DSR}^-$ polynomially simulate extended resolution ($\mathrm{ER}$)? Equivalently, since $\mathrm{DRAT}^- \equiv_p \mathrm{DPR}^- \equiv_p \mathrm{DSR}^-$ without new variables, can every $\mathrm{ER}$ refutation of a CNF formula $F_0$ on $n$ variables be translated in polynomial time into a generalized extended resolution with deletion ($\mathrm{DGER}^-$) refutation using at most $n + O(1)$ live variables?

## Known

From the source abstract (arXiv:2612.13640):

> "Clausal proof systems without new variables capture what SAT solvers can certify on the input alphabet."


- Buss and Thapen (SAT 2019) proved $\mathrm{DBC}^- \equiv_p \mathrm{DRAT}^- \equiv_p \mathrm{DSPR}^- \equiv_p \mathrm{DPR}^- \le_p \mathrm{DSR}^-$ and highlighted the relative strength of $\mathrm{DPR}^-$, $\mathrm{DSR}^-$, and $\mathrm{ER}$ as a central open problem.
- Shu Chi (2026) resolved the collapse $\mathrm{DSR}^- \equiv_p \mathrm{DPR}^- \equiv_p \mathrm{DRAT}^- \equiv_p \mathrm{DBC}^- \equiv_p \text{guarded }\mathrm{DSR}^-$, showing that deletion-enabled redundancy systems without new variables form a single polynomial-simulation class, and proved that $\mathrm{DSR}^-$ simulates $\mathrm{ER}$ refutations with logarithmically many live extension variables as well as Cook's pigeonhole refutation.
- Whether $\mathrm{DSR}^-$ (equivalently $\mathrm{DRAT}^-$ or $\mathrm{DPR}^-$) polynomially simulates full $\mathrm{ER}$ remains open.

## Sources

- Shu Chi, "Polynomial Equivalence of DRAT and Deletion Substitution Redundancy Without New Variables", [arXiv:2612.13640](https://arxiv.org/abs/2612.13640), Dec 2026, Section 1 and Corollary 1.2 (citing Samuel Buss and Neil Thapen, "DRAT Proofs, Propagation Redundancy, and Extended Resolution", SAT 2019, Section 6).

# Polynomial Simulation Versus Quasipolynomial Separation Between Tree-1-LK and Tree-LDT

## Question

In propositional proof complexity, let $\mathrm{LDT}$ be the sequent calculus whose lines are sequents of propositional decision-tree ($\mathrm{DT}$) formulas, and let $1\text{-}\mathrm{LK}$ be the depth-$1$ fragment of the propositional sequent calculus $\mathrm{LK}$ (whose formulas are literals, conjunctions of literals, and disjunctions of literals, corresponding to $DNF$/$CNF$ formulas of depth at most $1$). Restricting proofs to be tree-like (every derived sequent is used at most once as a premise) defines the proof systems $\mathrm{Tree}\text{-}\mathrm{LDT}$ and $\mathrm{Tree}\text{-}1\text{-}\mathrm{LK}$.

**Open Problem (Question 31 of Buss, Das, and Knop, CSL 2020):** Does $\mathrm{Tree}\text{-}1\text{-}\mathrm{LK}$ polynomially simulate $\mathrm{Tree}\text{-}\mathrm{LDT}$ (with respect to standard Boolean/$\mathrm{DT}$ translations of sequents), or is there a quasipolynomial separation between the two proof systems?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CSL.2020.12):

> "This paper studies propositional proof systems in which lines are sequents of decision trees or branching programs, deterministic or non-deterministic."


- **DAG-like polynomial equivalence (Theorems 13 and 14 of Buss, Das, and Knop, CSL 2020):** When proofs are allowed to be DAG-like, $\mathrm{LDT}$ and $1\text{-}\mathrm{LK}$ are polynomially equivalent ($\mathrm{LDT} \equiv_p 1\text{-}\mathrm{LK}$).
- **One direction in the tree-like setting (Theorem 13):** $\mathrm{Tree}\text{-}\mathrm{LDT}$ polynomially simulates $\mathrm{Tree}\text{-}1\text{-}\mathrm{LK}$ by replacing terms and clauses with their corresponding $\mathrm{DT}$ formulas and cutting against polynomial-size truth-condition proofs.
- **Quasipolynomial upper bound (Theorem 14):** $\mathrm{Tree}\text{-}1\text{-}\mathrm{LK}$ quasipolynomially simulates $\mathrm{Tree}\text{-}\mathrm{LDT}$, with size blow-up $n^{O(\log n)} = 2^{O(\log^2 n)}$. In the simulation, translating each cut rule in a $\mathrm{Tree}\text{-}\mathrm{LDT}$ proof requires duplicating one of the two subproofs polynomially many times; choosing the smaller subproof at each cut yields the $n^{O(\log n)}$ recursion.
- **Comparison with depth-2 and non-deterministic systems (Theorems 17 and 18):** $\mathrm{Tree}\text{-}2\text{-}\mathrm{LK}$ polynomially simulates $\mathrm{Tree}\text{-}\mathrm{LNDT}$ (and hence $\mathrm{Tree}\text{-}\mathrm{LDT}$), and in fact $\mathrm{Tree}\text{-}2\text{-}\mathrm{LK} \equiv_p \mathrm{Tree}\text{-}\mathrm{LNDT} \equiv_p 1\text{-}\mathrm{LK} \equiv_p \mathrm{LDT}$. Thus, any separation between $\mathrm{Tree}\text{-}1\text{-}\mathrm{LK}$ and $\mathrm{Tree}\text{-}\mathrm{LDT}$ must be at most quasipolynomial.

## Sources

- Sam Buss, Anupam Das, and Alexander Knop, *"Proof Complexity of Systems of (Non-Deterministic) Decision Trees and Branching Programs"*, 28th EACSL Annual Conference on Computer Science Logic (CSL 2020), LIPIcs Vol. 152, Article 12, pp. 12:1–12:17 (Question 31). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol152-csl2020/LIPIcs.CSL.2020.12/LIPIcs.CSL.2020.12.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol152-csl2020/LIPIcs.CSL.2020.12/LIPIcs.CSL.2020.12.pdf)

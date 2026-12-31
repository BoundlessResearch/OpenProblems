# Convergence Characterization for Multi-POPS Extended Datalog° Over Partially Ordered Pre-Semirings

## Question

Do the least-fixpoint convergence characterizations and step-count bounds proved for $\mathrm{datalog}^\circ$ over a single partially ordered pre-semiring (POPS) continue to hold when $\mathrm{datalog}^\circ$ is extended to multi-POPS programs (combining multiple POPS structures via monotone bridge mappings such as threshold/indicator operators $[T > c]$, relational predicates, negation/stratification, and aggregation)?

## Known

From the source abstract (arXiv:2105.14435):

> "Recursive queries have been traditionally studied in the framework of datalog, a language that restricts recursion to monotone queries over sets, which is guaranteed to converge in polynomial time in the size of the input."


- In *Convergence of Datalog over (Pre-) Semirings* (`arXiv:2105.14435v5`, Sections 4–8), Mahmoud Abo Khamis, Hung Q. Ngo, Reinhard Pichler, Dan Suciu, and Yisu Remy Wang formalize $\mathrm{datalog}^\circ$ over a single POPS $(S, \oplus, \otimes, \mathbf{0}, \mathbf{1}, \sqsubseteq)$ and prove that $p$-stability characterizes linear $\mathrm{datalog}^\circ$ convergence in $O(p n^3)$ or $O(p n)$ steps, while monotone distributive POPS with chain bounds / bounded height capture convergence of general non-linear $\mathrm{datalog}^\circ$ via greedy semi-naive evaluation (`Datalogo`).
- In Section 7 (`datalogo.tex`), the authors introduce practical extensions allowing multiple semirings/POPS in a single program (multi-POPS) linked by operators such as comparison/threshold bridges $[T > c]$ between numerical and Boolean domains, as well as stratified negation and cross-semiring aggregation, and note in Section 8 (`conclusion.tex` L33–39) that it remains open whether their convergence results extend to these settings.
- Subsequent papers have refined the single-POPS theory—for example, Im, Moseley, Ngo, and Pruhs (`arXiv:2311.17664v2`) on convergence rates for linear $\mathrm{datalog}^\circ$ over $p$-stable semirings, Zhao, Deep, Koutris, Roy, and Tannen (`arXiv:2403.12436v1`) on grounding-based evaluation, and Fan, Koutris, and Roy (`arXiv:2504.08914v1`) on circuits and formulas for Datalog over semirings—without resolving general convergence characterizations for multi-POPS extensions with bridge operators and aggregation.

## Sources

- Mahmoud Abo Khamis, Hung Q. Ngo, Reinhard Pichler, Dan Suciu, and Yisu Remy Wang (2021), *Convergence of Datalog over (Pre-) Semirings* ([arXiv:2105.14435v5](https://arxiv.org/abs/2105.14435)), Sections 7 and 8.
- Hangdong Zhao, Shaleen Deep, Paraschos Koutris, Sudeepa Roy, and Val Tannen (2024), *Evaluating Datalog over Semirings: A Grounding-based Approach* ([arXiv:2403.12436v1](https://arxiv.org/abs/2403.12436)).
- Austen Z. Fan, Paraschos Koutris, and Sudeepa Roy (2025), *Circuits and Formulas for Datalog over Semirings* ([arXiv:2504.08914v1](https://arxiv.org/abs/2504.08914)).

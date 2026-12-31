# Decidability of a Single Quadratic Word Equation with Length Equalities

## Question

Let $\Sigma$ be a finite alphabet of constants and $\mathcal{X}$ be a finite set of word variables. A *word equation* is an identity $U = V$ with $U, V \in (\Sigma \cup \mathcal{X})^*$, and it is *quadratic* if every variable $x \in \mathcal{X}$ occurs at most twice in $U V$ (i.e., $|U|_x + |V|_x \le 2$). A *length equality* is an arithmetic constraint $|L| = |R|$ over word terms $L, R \in (\Sigma \cup \mathcal{X})^*$. An assignment $\sigma \colon \mathcal{X} \to \Sigma^*$ satisfies the system if $\sigma(U) = \sigma(V)$ in $\Sigma^*$ and $|\sigma(L)| = |\sigma(R)|$ for every length equality in the conjunction.

**Open Problem (`arXiv:2612.13897v1`, Section 4 Conclusion):** Is satisfiability decidable for a single quadratic word equation together with a conjunction of length equalities?

## Known

From the source abstract (arXiv:2612.13897):

> "We prove that satisfiability of a finite conjunction of word equations and length equalities is undecidable over the binary alphabet, with variables ranging over possibly empty words."


- By Makanin's theorem and Plandowski's PSPACE algorithm (extended to linear integer length constraints in certain fragments), plain word equations without length constraints are decidable, while the satisfiability problem for quadratic word equations without length constraints is known to be NP-hard and remains famously open for membership in NP (with NP-completeness established when one side is linear by Yonemoto, `arXiv:2609.21785v3`, Oct 2026).
- For quadratic word equations with length constraints, Lin and Majumdar (LMCS 2021 / `arXiv:2007.15478v6`) showed that solution length abstractions need not be Presburger-definable and established decidability for regular-oriented and flat counter-system subclasses; Day and Konefal proved decidability for quadratic word equations in at most two unknowns via matrix reachability.
- Gambhir (`arXiv:2612.13897v1`, Dec 2026) resolved the longstanding general problem by proving that satisfiability is undecidable for word equations with linear length constraints (and even for a single word equation with a conjunction of length equalities via a return-graph reduction), which introduces more than two occurrences per variable and explicitly leaves the single quadratic case with length equalities open.

## Sources

- Sankalp Gambhir, "Satisfiability of Word Equations with Length Constraints Is Undecidable", [arXiv:2612.13897v1](https://arxiv.org/abs/2612.13897), Dec 2026, Section 2 and Section 4.
- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4), 2021 ([arXiv:2007.15478v6](https://arxiv.org/abs/2007.15478)).
- Yuki Yonemoto, "Quadratic Word Equations with a Linear Side: Polynomial Nielsen Graph Diameter and NP-Completeness", [arXiv:2609.21785v3](https://arxiv.org/abs/2609.21785), Oct 2026.

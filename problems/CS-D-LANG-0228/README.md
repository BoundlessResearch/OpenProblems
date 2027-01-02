# Decidability Boundaries and Bisimulation-Invariant Complexity for Optimal Predicate Pushdown over Stateful Fold Pipelines

## Question

Motivated by Pusharoo (Zhang, Campbell, Tang, and Dillig, PLDI 2026, arXiv:2604.13351v3), which formulates predicate pushdown across stateful fold-based UDF pipelines as a bisimulation-witnessed correspondence synthesizing the strongest admissible pre-filter $\phi_{\mathrm{pre}}$ and weakest residual post-filter $\phi_{\mathrm{post}}$, consider a fold transition function $f : \Sigma \times \mathcal{D} \to \Sigma$ and target output predicate $\psi$ defined in a decidable background theory $\mathcal{T}$ (such as linear integer/real arithmetic with uninterpreted functions or finite-map arrays). Determine the exact decidability frontier and worst-case synthesis complexity for computing an optimal pushdown pair $(\phi_{\mathrm{pre}}^*, \phi_{\mathrm{post}}^*)$ when $f$ is non-commutative and maintains unbounded loop-carried accumulator state, and characterize minimal algebraic or monotonicity conditions on $f$ guaranteeing that the optimal bisimulation invariant is expressible in $\mathcal{T}$ without quantifier alternation.

## Known

Automated semantic pushdown across stateful Python/Scala UDFs directly accelerates large-scale scientific data-engineering pipelines (pandas, Spark) and connects program synthesis with relational bisimulation verification.

## Sources

- [Optimal Predicate Pushdown Synthesis (arXiv:2604.13351)](https://arxiv.org/abs/2604.13351)

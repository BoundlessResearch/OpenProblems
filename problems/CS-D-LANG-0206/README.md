# Partial Correctness of the Context-Free Session Type Subtyping Procedure

## Question

In the theory of functional and higher-order context-free session types (CFSTs), let $\lesssim$ denote semantic subtyping defined via $\mathcal{X}\mathcal{Y}\mathcal{Z}\mathcal{W}$-simulation over the labeled transition system of session and functional types, and let $\mathrm{subT}(T, U)$ be the semi-decision procedure of Silva, Mordido, and Vasconcelos (CONCUR 2023) obtained by grammar translation $\mathrm{grm}$, unreachable-production pruning $\mathrm{prune}$, and breadth-first $\mathcal{X}\mathcal{Y}\mathcal{Z}\mathcal{W}$-expansion-tree search $\mathrm{subG}$.

Because CFST subtyping is undecidable, $\mathrm{subT}(T, U)$ cannot always terminate. Is $\mathrm{subT}$ **partially correct**—namely, whenever $\mathrm{subT}(T, U)$ terminates and returns $\mathrm{False}$, does $T \not\lesssim U$ necessarily hold (i.e., are false negatives impossible)?

## Known

- **Undecidability of CFST subtyping:** While bisimilarity (type equivalence) of context-free session types reduces to simple grammar equivalence and is decidable (Almeida, Mordido, and Vasconcelos, TACAS 2020), the induced subtyping relation $\lesssim$ for CFSTs is undecidable.
- **Soundness of $\mathrm{subT}$ (CONCUR 2023, Theorem 20):** Silva, Mordido, and Vasconcelos prove that $\mathcal{X}\mathcal{Y}\mathcal{Z}\mathcal{W}$-simulation coincides with coinductive syntactic subtyping and that $\mathrm{subT}$ is sound for positive verdicts: if $\mathrm{subT}(T, U) = \mathrm{True}$, then $T \lesssim U$.
- **Empirical evidence and 2026 journal status:** In FreeST compiler experiments across 2,000 valid and 2,000 invalid randomly generated pairs (with 188 timeouts at a 30s limit) plus 286 handwritten FreeST programs, $\mathrm{subT}$ never returned a false negative. The 2026 journal version (*Theoretical Computer Science* 1069, 115705) still establishes only soundness alongside empirical evaluation, leaving a formal proof (or refutation) of partial correctness—completeness on terminating negative runs—open.
- **Lean 4 formalization note:** Staged prose-only; faithful formalization requires encoding the full higher-order CFST labeled transition system, simple-grammar translation $\mathrm{grm}$, production pruning, and $\mathcal{X}\mathcal{Y}\mathcal{Z}\mathcal{W}$-expansion-tree simplification (`expand`, `simplify`, `explore`) without leaving unconstrained relations.

In the primary source ([arXiv:2307.05661](https://arxiv.org/abs/2307.05661)), the authors state verbatim: "Context-free session types describe structured patterns of communication on heterogeneously-typed channels, allowing the specification of protocols unconstrained by tail recursion."

## Sources

- Gil Silva, Andreia Mordido, and Vasco T. Vasconcelos, *Subtyping Context-Free Session Types*, 34th International Conference on Concurrency Theory (CONCUR 2023), LIPIcs Vol. 279, Article 11, pp. 11:1–11:19, Section 4 (Theorem 20) & Section 7: https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.11/LIPIcs.CONCUR.2023.11.pdf
- Gil Silva, Andreia Mordido, and Vasco T. Vasconcelos, *Subtyping Context-Free Session Types*, arXiv:2307.05661v2 (full version) / *Theoretical Computer Science* 1069 (2026), 115705 (DOI: 10.1016/j.tcs.2025.115705): https://arxiv.org/abs/2307.05661

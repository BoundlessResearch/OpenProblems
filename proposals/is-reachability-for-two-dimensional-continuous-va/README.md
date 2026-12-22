# Is reachability for unary-encoded two-dimensional continuous VASS with integer updates under non-negative semantics in polynomial time?

## Question

A two-dimensional continuous VASS (2-CVASS) with integer updates is a pair $(Q, T)$ with a finite set of control states $Q$ and a finite set of transitions $T \subseteq Q \times \mathbb{Z}^2 \times Q$. Under the non-negative ($\mathbb{Q}_+ = \mathbb{Q}_{\ge 0}$) continuous semantics, a firing of transition $(p, (dx, dy), q) \in T$ chooses a rational scaling factor $\alpha \in \mathbb{Q} \cap (0, 1]$ (chosen independently at each step) and moves configuration $(p, (u_1, u_2)) \in Q \times \mathbb{Q}_+^2$ to $(q, (u_1 + \alpha\,dx, u_2 + \alpha\,dy))$ provided both resulting coordinates remain in $\mathbb{Q}_+$. A run is a finite (possibly empty) sequence of valid transition firings.

Given a 2-CVASS $(Q, T)$ and source and target configurations $(p, (u_1, u_2)), (q, (v_1, v_2)) \in Q \times \mathbb{N}^2$ (or non-negative rationals encoded via unary numerators/denominators) with all integer updates and configuration numbers encoded in **unary**, the reachability problem `2-ReachQ+` asks whether $(q, (v_1, v_2))$ is reachable from $(p, (u_1, u_2))$. Is unary-encoded `2-ReachQ+` solvable in deterministic polynomial time (or is it $\mathsf{NP}$-complete or intermediate between $\mathsf{NL}$ and $\mathsf{NP}$)?

## Known

Michał Ajdarów, A. R. Balasubramanian, and Łukasz Orlikowski ("Reachability in Fixed-Dimensional Continuous VASS", CONCUR 2026 Best Paper Award, LIPIcs Vol. 391, pp. 7:1–7:18, 24 August 2026, doi:10.4230/LIPIcs.CONCUR.2026.7; arXiv:2606.30042) state verbatim in the final sentence of the abstract: *"Except for dimension 2, we classify the complexity of these problems over the non-negative semantics: For dimension 1, all of the problems are in AC1, whereas for dimensions 3 and above, all of the problems are NP-complete."*

Specifically, their main theorems establish:
- **Theorem 2** (rational updates): $\mathsf{NP}$-complete for all $d \ge 2$ in both unary and binary encoding.
- **Theorem 3** (integer updates, $d = 1$): $\mathsf{NL}$-complete in unary encoding and in $\mathsf{AC}^1$ in binary encoding.
- **Theorem 4** (integer updates, $d = 2$): `2-ReachQ`, `2-CoverQ`, `2-ReachQ+`, and `2-CoverQ+` are $\mathsf{NP}$-complete in **binary** encoding.
- **Theorem 5** (integer updates, $d \ge 3$ over $\mathbb{Q}_+$): $\mathsf{NP}$-complete even for acyclic systems (in unary and binary).
- **Remark 6**: coverability logspace-reduces to reachability.

Consequently, unary-encoded `2-ReachQ+` with integer updates lies between $\mathsf{NL}$ (inherited from $d = 1$ unary) and $\mathsf{NP}$, and whether it lies in $\mathsf{P}$, is $\mathsf{NP}$-complete, or is intermediate remains open. Post-CONCUR-2026 checks through December 2026 (e.g., Balasubramanian, Raskin, and Rubab, accepted ICALP 2027, which studies coverability in *affine* continuous VASS rather than unary integer-update 2-CVASS) found no resolution.

## Sources

- [Reachability in Fixed-Dimensional Continuous VASS (arXiv:2606.30042)](https://arxiv.org/abs/2606.30042)
- [CONCUR 2026 Proceedings (LIPIcs Vol. 391, pp. 7:1–7:18, doi:10.4230/LIPIcs.CONCUR.2026.7)](https://doi.org/10.4230/LIPIcs.CONCUR.2026.7)

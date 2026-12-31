# Subsumption of Recursive vs. Non-Recursive Collective Entity-Linking Frameworks

## Question

Under certain-link semantics (the intersection of all maximum-value link repairs), does the declarative framework $(\mathcal{L}_c, \mathcal{S}_1, V_1)$ of **non-recursive collective entity linking** subsume the framework $(\mathcal{L}_c, \mathcal{S}_2, V_2)$ of **recursive collective entity linking**?

In Burdick, Fagin, Kolaitis, Popa, and Tan (*ICDT 2017*, `LIPIcs.ICDT.2017.10` / *JCSS* 100, 2019), the authors conjecture a negative answer (strict separation in expressive power):

> "Specifically, we conjecture that the framework $(L_c, S_2, V_2)$ of recursive collective entity linking cannot be subsumed by the framework $(L_c, S_1, V_1)$ of non-recursive collective entity linking."

(In the concluding remarks, the next sentence begins *"Another next step has to do with Markov Logic..."* regarding the expressive power of frameworks with real-valued weights.)

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICDT.2017.10):

> "We develop a unifying approach to declarative entity linking by introducing the notion of an entity linking framework and an accompanying notion of the certain links in such a framework."


- **Declarative entity-linking frameworks (`LIPIcs.ICDT.2017.10`, *JCSS* 2019)**: Burdick et al. formalize an entity-linking framework $(L, S, W)$ via a constraint language $L$ over disjoint source and link schemas $(\mathbf{S}, \mathbf{L})$, admissible finite constraint sets $S$, and repair weight functions $W$. Expressive power is measured by *certain-link equivalence* across all source instances $\langle I, J \rangle$: framework $F_1$ subsumes $F_2$ if every specification $(L_2, \Sigma_2, w_{\Sigma_2})$ in $F_2$ has a certain-link equivalent specification in $F_1$ (modulo auxiliary symbols).
- **Known separations**: Theorem 19 establishes that the non-collective maximum-value framework $(L_0, S_0, V_0)$ is strictly subsumed by the non-recursive collective entity-linking framework $(L_c, S_1, V_1)$, where matching constraints for link symbol $L$ may reference strictly lower link symbols in a stratified hierarchy. The recursive collective framework $(L_c, S_2, V_2)$ generalizes $(L_c, S_1, V_1)$ by allowing cycles among link dependencies in matching constraints (coinciding with $L_2(\oplus)$ of Burdick et al. 2016).
- **Status**: Separating $(L_c, S_2, V_2)$ from $(L_c, S_1, V_1)$ under certain-link equivalence requires finite-model-theory techniques ruling out even auxiliary-predicate encodings of cyclic repair dependencies by stratified acyclic ones; no separation or subsumption proof has appeared in 2017–2026.

## Sources

- Douglas Burdick, Ronald Fagin, Phokion G. Kolaitis, Lucian Popa, and Wang-Chiew Tan, *"Expressive Power of Entity-Linking Frameworks"*, 20th International Conference on Database Theory (ICDT 2017), LIPIcs Vol. 68, Article 10, pp. 10:1–10:18. [DOI:10.4230/LIPIcs.ICDT.2017.10](https://doi.org/10.4230/LIPIcs.ICDT.2017.10)
- Journal version: *"Expressive power of entity-linking frameworks"*, J. Comput. Syst. Sci. 100 (2019), pp. 44–69. [DOI:10.1016/j.jcss.2018.09.004](https://doi.org/10.1016/j.jcss.2018.09.004)

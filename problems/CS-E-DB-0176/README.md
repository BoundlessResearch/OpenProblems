# Intractability of Probabilistic Query Evaluation for Unbounded UCQ^infty on Arbitrary-Arity Signatures

## Question

Let $\sigma$ be a finite relational signature of arbitrary maximum arity, and let $Q$ be a Boolean homomorphism-closed query over $\sigma$—equivalently, an infinite union of conjunctive queries ($\mathrm{UCQ}^\infty$). A query $Q \in \mathrm{UCQ}^\infty$ is **unbounded** if it is not semantically equivalent to any finite union of conjunctive queries ($\mathrm{UCQ}$). In data complexity for a fixed query $Q$, the **probabilistic query evaluation** problem $\mathrm{PQE}(Q)$ takes a tuple-independent probabilistic database (TID) $(I, \pi)$ over $\sigma$ and asks for the total probability $\sum_{I' \subseteq I,\, I' \models Q} \Pr_\pi(I')$ that a random possible world satisfies $Q$.

**Open Problem (`LIPIcs.ICDT.2020.5` / `LMCS` 2022 `arXiv:1910.02048`, Section 8):** *"Second, we could lift the arity restriction and work on signatures of arbitrary arity: we conjecture that PQE is still #P-hard for any unbounded $\mathrm{UCQ}^\infty$ in that case."*

## Known

From the source abstract (arXiv:1910.02048):

> "We study the problem of query evaluation on probabilistic graphs, namely, tuple-independent probabilistic databases over signatures of arity two."


- For finite unions of conjunctive queries ($\mathrm{UCQ}$s) over arbitrary-arity relational signatures, Dalvi and Suciu (*J. ACM*, 2012) established a complete data complexity dichotomy between $\mathrm{FP}$ (safe queries) and $\mathrm{\#P}$-hard (unsafe queries).
- Amarilli and Ceylan (`LIPIcs.ICDT.2020.5`; full version *LMCS* **18**(1), 2022, `arXiv:1910.02048`) extended this dichotomy to all homomorphism-closed queries $\mathrm{UCQ}^\infty$ over **arity-at-most-two** signatures (probabilistic graphs), proving via `#PP2DNF` and undirected $s$-$t$ connectivity (`#U-ST-CON`) reductions that every unbounded $\mathrm{UCQ}^\infty$ query is $\mathrm{\#P}$-hard even for generalized model counting ($p \in \{0, 0.5, 1\}$).
- Follow-up works (including Amarilli and Kimelfeld, `arXiv:2209.11177` ICDT 2023 Conjecture 1.2 Obstacle 3; recent 2025–2026 provenance and probabilistic database studies such as `arXiv:2309.13287v8` Dec 2025 and `arXiv:2611.00128` Oct 2026) note that lifting dissociation, fine dissociation, and iteration techniques beyond binary relations to arbitrary arities remains open.

## Sources

- Antoine Amarilli and İsmail İlkan Ceylan, "A Dichotomy for Homomorphism-Closed Queries on Probabilistic Graphs", *23rd International Conference on Database Theory (ICDT 2020)*, LIPIcs Vol. 155, pp. 5:1–5:20, [doi:10.4230/LIPIcs.ICDT.2020.5](https://doi.org/10.4230/LIPIcs.ICDT.2020.5); full version *Logical Methods in Computer Science* **18**(1):2:1–2:31 (2022), [arXiv:1910.02048](https://arxiv.org/abs/1910.02048), Section 8.
- Antoine Amarilli and Benny Kimelfeld, "Uniform Reliability of Unbounded Homomorphism-Closed Graph Queries", *ICDT 2023*, [arXiv:2209.11177](https://arxiv.org/abs/2209.11177), Section 1 (Conjecture 1.2).

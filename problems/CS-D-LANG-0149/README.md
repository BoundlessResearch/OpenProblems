# Is the relational equational theory of Kleene algebra with top and identity/atomic complements, $\mathrm{KA}\{\bar x,\bar 1,\top\}$, in PSPACE?

## Question

Consider terms built from relation variables, $0$, $1$, $\top$ (the full relation), the complement $\bar 1$ of the identity, variable complements $\bar x$, union, composition and reflexive-transitive closure (star), interpreted over binary relations on an arbitrary nonempty set (the relational model REL). An equation $e_1 = e_2$ is REL-valid if it holds under every such interpretation. Is the problem of deciding REL-validity of equations of $\mathrm{KA}\{\bar x,\bar 1,\top\}$ solvable in deterministic polynomial space?

## Known

Nakamura (Finite Relational Semantics for Language Kleene Algebra with Complement, CSL 2025, LIPIcs vol. 326, 37:1-37:23) treats this as open, stating w.r.t. REL that the complexity of the equational theory for $\mathrm{KA}\{\bar x,\bar 1,\top\}$ is open and citing Remark 45 of his Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations (LICS 2023, arXiv:2304.12079). Over binary relations the theory is PSPACE-hard and decidable in coNEXP; dropping either $\bar 1$ or $\bar x$ gives PSPACE-completeness, and over language models (LANG) the full fragment is PSPACE-complete. So this is an upper-bound (complexity) question: decidability (in coNEXP) is already known, and no 2025-2026 work has closed the PSPACE vs coNEXP gap. Distinct site entries: CS-D-LANG-0101 (stabilisation of the language-model theories of KA with complements) and CS-D-LANG-0143 (concurrent Kleene algebra completeness).

## Sources

- [Finite Relational Semantics for Language Kleene Algebra with Complement (CSL 2025)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CSL.2025.37)
- [Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations](https://arxiv.org/abs/2304.12079)

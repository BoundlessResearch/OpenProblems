# Conjecture 44: for UCQ-rewritable existential rules, does non-finite-colorability of the chase $E$-graph imply $\mathrm{Loop}_E$?

## Question

Let $S$ be a finite relational signature with a distinguished binary predicate $E$. A set $R$ of existential rules over $S$ is UCQ-rewritable (bounded derivation depth) if for every conjunctive query $q$ there is a union of conjunctive queries $Q$ such that for every finite instance $I$ and every answer tuple $t$ over $\mathrm{adom}(I)$, $\mathrm{Ch}(I,R)\models q(t)$ iff $I\models Q(t)$, where $\mathrm{Ch}(I,R)$ is the (oblivious) chase. Write $\mathrm{Ch}(I,R)|_E$ for the directed graph of $E$-facts of the chase and $\mathrm{Loop}_E$ for $\exists x\,E(x,x)$. Is it true that for every signature $S$, every UCQ-rewritable rule set $R$ over $S$, and every finite instance $I$, if $\mathrm{Ch}(I,R)|_E$ cannot be properly colored with a finite number of colors then $\mathrm{Ch}(I,R)\models\mathrm{Loop}_E$?

## Known

Conjecture 44 of Lucas Larroque, Piotr Ostropolski-Nalewaja and Michaël Thomazo, "No Cliques Allowed: The Next Step Towards BDD/FC Conjecture" (arXiv:2603.09558, PODS 2025), §7, stated verbatim: "For every signature S, every UCQ-rewritable rule set R over S, and every instance I, we have: Ch(I,R)|E cannot be colored with a finite number of colors ⇒ Ch(I,R) |= LoopE." The same paper (Theorem 1) proves the chase cannot contain arbitrarily large tournaments over $E$ without entailing $\mathrm{Loop}_E$; by Erdős's theorem ruling out cliques does not yet rule out high chromatic number with high girth, and Conjecture 44 would eliminate a large class of potential counterexamples to the BDD/FC conjecture. This is a singled-out sub-conjecture of the general bounded-derivation-depth ⇒ finite-controllability (BDD/FC) conjecture, which is on the site as CS-E-DB-0018 (same paper, arXiv:2603.09558); the two are distinct but closely related (cross-referenced). The rule set $R=\emptyset$ and finite loopless instances satisfy the conjecture non-vacuously, while dropping UCQ-rewritability makes it false (a transitive-closure chase gives $(\mathbb{N},<)$). arXiv and web searches in December 2026 found no resolution.

## Sources

- [No Cliques Allowed: The Next Step Towards BDD/FC Conjecture (PODS 2025)](https://arxiv.org/abs/2603.09558)

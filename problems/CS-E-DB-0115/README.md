# Conjecture 44: for UCQ-rewritable existential rules, does non-finite-colorability of the chase $E$-graph imply $\mathrm{Loop}_E$?

## Question

Let $S$ be a finite relational signature with a distinguished binary predicate $E$. A set $R$ of existential rules over $S$ is UCQ-rewritable (bounded derivation depth) if for every conjunctive query $q$ there is a union of conjunctive queries $Q$ such that for every finite instance $I$ and every answer tuple $t$ over $\mathrm{adom}(I)$, $\mathrm{Ch}(I,R)\models q(t)$ iff $I\models Q(t)$, where $\mathrm{Ch}(I,R)$ is the (oblivious) chase. Write $\mathrm{Ch}(I,R)|_E$ for the directed graph of $E$-facts of the chase and $\mathrm{Loop}_E$ for $\exists x\,E(x,x)$. Is it true that for every signature $S$, every UCQ-rewritable rule set $R$ over $S$, and every finite instance $I$, if $\mathrm{Ch}(I,R)|_E$ cannot be properly colored with a finite number of colors then $\mathrm{Ch}(I,R)\models\mathrm{Loop}_E$?

Standard technical assumptions matched by `Statement.lean`: instances $I$ are finite (infinite instances must be excluded, as $I = \bigsqcup_n K_n$ with $R = \emptyset$ shows), rule bodies, rule heads, and CQ atom conjunctions are non-empty, answer tuples are compatible with repeated variables, and whereas arXiv:2603.09558 §2.1 assumes a distinguished nullary fact $\top$ in every instance, `Statement.lean` quantifies over all finite instances over $S$.

## Known

Conjecture 44 of Lucas Larroque, Piotr Ostropolski-Nalewaja, and Michaël Thomazo, "No Cliques Allowed: The Next Step Towards BDD/FC Conjecture" (*Proc. ACM Manag. Data* 3(2):1–20, PODS 2025, doi:10.1145/3725238; arXiv:2603.09558, §7; also Conjecture 4 in their DL 2025 extended abstract, *CEUR-WS Vol. 4091*, `paper49.pdf`, published 12 November 2025), stated verbatim: "For every signature S, every UCQ-rewritable rule set R over S, and every instance I, we have: Ch(I,R)|E cannot be colored with a finite number of colors ⇒ Ch(I,R) |= LoopE." The same paper (Theorem 1) proves the chase cannot contain arbitrarily large tournaments over $E$ without entailing $\mathrm{Loop}_E$; by Erdős's theorem ruling out cliques does not yet rule out high chromatic number with high girth, and Conjecture 44 would eliminate a large class of potential counterexamples to the BDD/FC conjecture.

This is a singled-out sub-conjecture of the general bounded-derivation-depth $\Rightarrow$ finite-controllability (BDD/FC) conjecture, which is on the site as CS-E-DB-0018 (same paper, arXiv:2603.09558); the two are distinct but closely related (cross-referenced). Note that the November 20, 2026 preprint arXiv:2611.27461 ("Bounded Treewidth Rulesets Are Not Finitely Controllable", also cited on CS-E-DB-0018) settles the sibling `bts ⇒ fc` question negatively while explicitly confirming that the parent `bdd/fc` conjecture remains open. The rule set $R=\emptyset$ and finite loopless instances satisfy Conjecture 44 non-vacuously, while dropping UCQ-rewritability makes it false (a transitive-closure chase gives $(\mathbb{N},<)$). arXiv and web searches in December 2026 found no resolution.

## Sources

- [No Cliques Allowed: The Next Step Towards BDD/FC Conjecture (PODS 2025, doi:10.1145/3725238)](https://arxiv.org/abs/2603.09558)
- [DL 2025 Extended Abstract (CEUR-WS Vol. 4091, Conjecture 4)](https://ceur-ws.org/Vol-4091/paper49.pdf)
- [Bounded Treewidth Rulesets Are Not Finitely Controllable (arXiv:2611.27461)](https://arxiv.org/abs/2611.27461)

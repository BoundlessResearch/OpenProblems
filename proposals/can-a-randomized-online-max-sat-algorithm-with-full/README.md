# Can a randomized online MAX-SAT algorithm with full clause information beat competitive ratio $3/4$ in the random order model?

## Question

The variables of a fixed weighted CNF formula $\varphi$ (nonnegative clause weights) arrive in a uniformly random order. When a variable arrives, the algorithm sees every clause containing it in full (literals and weight; Model 3 of Peña and Borodin) and must irrevocably assign it. Is there a randomized online algorithm and a constant $c>3/4$ such that, for every formula, the expected satisfied weight (over the random order and the algorithm's coins) is at least $c\cdot\mathrm{OPT}(\varphi)$?

## Known

Lalani (Randomized Online MAX-SAT Cannot Beat 3/4 Even with Full Clause Information, arXiv:2612.03234v1, 2 Dec 2026) proves that no randomized algorithm beats $3/4$ against an oblivious adversary in Model 3, even knowing the total weight, the arrival order and that the formula is satisfiable, answering a question of Peña and Borodin; $3/4$ is already achieved in Model 1 by the algorithms of Poloczek and Schnitger, van Zuylen and Buchbinder, Feldman, Naor and Schwartz, while deterministic algorithms are limited to $2/3$. The competitive ratio is $\inf_I \mathbb E[F(A,I)]/\mathrm{OPT}(I)$ (his Eq. (1)). Sec. 6: "In the Random Order Model (ROM), the variables of a fixed formula arrive in a uniformly random order. Can a randomized algorithm achieve a competitive ratio greater than 3/4 in ROM with full clause information? We leave this open." The question was posed four days before this record was written, in a single-author preprint. No related entry was found on the site. arXiv and web searches in December 2026 found no random-order result for randomized online MAX-SAT.

## Sources

- [Randomized Online MAX-SAT Cannot Beat 3/4 Even with Full Clause Information](https://arxiv.org/abs/2612.03234)

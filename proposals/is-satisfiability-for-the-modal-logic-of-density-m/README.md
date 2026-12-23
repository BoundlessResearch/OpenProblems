# Is satisfiability for the modal logic of density $\mathbf{KDe}$ in PSPACE?

## Question

Let $\mathbf{KDe}$ be the normal modal logic $\mathbf K+\Diamond p\to\Diamond\Diamond p$, which is complete for dense Kripke frames ($sRt\Rightarrow\exists u\,(sRu\wedge uRt)$). Is the satisfiability problem for $\mathbf{KDe}$ (given a formula, is it true at some world of some dense Kripke model?) in PSPACE, and hence PSPACE-complete?

## Known

Balbiani and Gasquet (Complexity of some modal logics of density, arXiv:2507.11238, 2025) prove that KDe satisfiability is PSPACE-hard and, by selective filtration, in EXPTIME. Gasquet (Recursive windows for grammar logics of bounded density, arXiv:2507.14956, §6) shows that it is in para-PSPACE (polynomial space for fixed modal depth) and writes: "This may provide a clue for determining its exact complexity." Gasquet (Parameterized complexity of n-dense modal logics, arXiv:2604.16488, April 2026) treats the logics $\Box^n p\to\Box p$, where $n=2$ is KDe, and writes: "we will not give tight bounds –it will remain a difficult open problem–". The quote in the supplied set ("The complexity of these logics remain an open problem.", 2507.14956) concerns logics with more general density axioms, not KDe, so it was replaced by the two quotes above. Searches of arXiv (logic of density; author Gasquet; density with modal in the title) and a web search in December 2026 found no tight bound. Related site entry: CS-F-LOG-0094 (decidability of $\mathbf K\oplus\Diamond^kp\to\Diamond^np$), a different question.

## Sources

- [Complexity of some modal logics of density (extended version)](https://arxiv.org/abs/2507.11238)
- [Recursive windows for grammar logics of bounded density](https://arxiv.org/abs/2507.14956)
- [Parameterized complexity of n-dense modal logics](https://arxiv.org/abs/2604.16488)

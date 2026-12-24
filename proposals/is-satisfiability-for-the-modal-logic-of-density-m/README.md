# Is satisfiability for the modal logic of density $\mathbf{KDe}$ in PSPACE?

## Question

Let $\mathbf{KDe}$ be the normal modal logic $\mathbf K+\Diamond p\to\Diamond\Diamond p$, which is complete for dense Kripke frames ($sRt\Rightarrow\exists u\,(sRu\wedge uRt)$). Is the satisfiability problem for $\mathbf{KDe}$ (given a formula, is it true at some world of some dense Kripke model?) in PSPACE, and hence PSPACE-complete?

## Known

Balbiani and Gasquet ("Complexity of some modal logics of density", `arXiv:2507.11238`, 2025; published in *Festschrift for Andreas Herzig*, 2025, pp. 363–378) prove that $\mathbf{KDe}$ satisfiability is PSPACE-hard and, by selective filtration, in EXPTIME, concluding verbatim that *"the exact complexity of satisfiability of density as well as that of multimodal logics with more complex weak forms of density remains open in full generality."* Gasquet ("Recursive windows for grammar logics of bounded density", `arXiv:2507.14956`) shows that $\mathbf{KDe}$ is in para-PSPACE (polynomial space for fixed modal depth), and Gasquet ("Parameterized complexity of n-dense modal logics", `arXiv:2604.16488`, April 2026) treats the logics $\Box^n p\to\Box p$ (where $n=2$ is $\mathbf{KDe}$), writing on p. 1: *"we will not give tight bounds –it will remain a difficult open problem–"*.

arXiv and web searches in December 2026 found no tight complexity bound. Related site entry: `CS-F-LOG-0094` (decidability of $\mathbf K\oplus\Diamond^kp\to\Diamond^np$), a different question.

## Sources

- [Complexity of some modal logics of density (extended version)](https://arxiv.org/abs/2507.11238)
- [Recursive windows for grammar logics of bounded density](https://arxiv.org/abs/2507.14956)
- [Parameterized complexity of n-dense modal logics](https://arxiv.org/abs/2604.16488)

# Is reachability for two-dimensional continuous VASS with integer updates in polynomial time?

## Question

A two-dimensional continuous VASS with integer updates has states $Q$ and transitions $(p,(dx,dy),q)$ with $dx,dy\in\mathbb{Z}$. Under the non-negative (continuous, $\mathbb{Q}_+$) semantics a transition fires with a rational scaling factor $\alpha\in(0,1]$, requiring all coordinates before and after to be non-negative and setting $v_1=u_1+\alpha\,dx$, $v_2=u_2+\alpha\,dy$. Given an instance, reachability asks whether the target configuration is reachable from the source. Is this problem (with unary-encoded numbers) solvable in deterministic polynomial time?

## Known

Ajdarów, Balasubramanian and Orlikowski ("Reachability in Continuous VASS", CONCUR 2026 Best Paper Award, LIPIcs vol. 391, arXiv:2606.30042) classify the complexity in every dimension except two, stating verbatim in the abstract: "Except for dimension 2, we classify the complexity of these problems over the non-negative semantics: For dimension 1, all of the problems are in AC1, whereas for dimensions 3 and above, all of the problems are NP-complete." The overall problem is in NP, so the open dimension-2 gap is whether it lies in P. No 2025--2026 resolution was found.

## Sources

- [Reachability in Continuous VASS (CONCUR 2026)](https://arxiv.org/abs/2606.30042)

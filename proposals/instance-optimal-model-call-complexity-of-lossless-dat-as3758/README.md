# Instance-Optimal Model-Call Complexity of Lossless Database-Native Probe Synthesis for LLM-Backed SQL Queries

## Question

Motivated by Farsight (Colaco, Pandey, Chakraborty, and Mehrotra, SIGMOD / Proc. ACM Manag. Data 5(1), Dec 2026, arXiv:2612.38503v1), which executes unmodified SQL queries containing semantic operators (`sem_filter`, `sem_map`, `sem_join`) as virtual columns with declared finite domains by iteratively synthesizing SQL probe queries that return only unresolved cells still capable of altering the final query output (for instance, resolving a `DISTINCT` query over 361,822 dialogues in 192 LLM calls with lossless exactness whenever model outputs respect declared domains), formalize the exact model-call complexity of adaptive lossless semantic query evaluation. Given a relational database $I$, a query $Q$ from a fragment $\mathcal{L}$ (such as SPJA queries with `DISTINCT`, `LIMIT`, `GROUP BY`, and monotone or non-monotone predicates), and $k$ virtual semantic columns with finite domains $\mathcal{D}_1, \dots, \mathcal{D}_k$, determine (i) for which query fragments $\mathcal{L}$ iterative SQL probe synthesis achieves an instance-optimal competitive ratio $O(\mathrm{polylog}(|I|))$ relative to the nondeterministic certificate size $C^*(Q, I)$ of minimum cells needed to certify $Q(I)$, and (ii) tight information-theoretic lower bounds on the adaptive versus non-adaptive model-call gap when multiple semantic joins interact with aggregation and negation.

## Known

Bounding the minimum number of expensive foundation-model invocations needed for exact relational query answers bridges database theory, certificate complexity, and scalable AI-powered scientific data analytics.

## Sources

- [Farsight: A Database-Native Framework for LLM-Backed Query Processing (arXiv:2612.38503)](https://arxiv.org/abs/2612.38503)

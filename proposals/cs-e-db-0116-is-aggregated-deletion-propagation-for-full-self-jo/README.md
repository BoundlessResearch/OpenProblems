# Is aggregated deletion propagation for full self-join-free conjunctive queries fixed-parameter tractable in $k$?

## Question

Aggregated Deletion Propagation ($\mathrm{ADP}$) asks, given a database $D$, a query $Q$ and integers $k,b$, whether deleting at most $b$ input tuples removes at least $k$ tuples from the output $Q(D)$. For full self-join-free conjunctive queries $Q$, is there a fixed-parameter tractable algorithm in the parameter $k$ -- one running in time $f(k)\cdot|D|^{O(1)}$ with the polynomial exponent independent of $k$?

## Known

Hu, Sun, Patwa, Panigrahi and Roy ("Aggregated Deletion Propagation for Counting Conjunctive Query Answers", PVLDB 2020, arXiv:2010.08694) give, for every fixed $k$, a polynomial-time algorithm (running time $|D|^{O(k)}$) and state in their open problems: "While we showed that ADP admits a poly-time algorithm for fixed k, obtaining an FPT algorithm for the problem remains open." ADP is related to but distinct from the resilience problem for queries (e.g. site entry CS-F-GRPH-0484 on regular-path-query resilience). A 2024 ILP-based approach (arXiv:2411.17603) is practical and yields no FPT result. arXiv and web searches through December 2026 found no resolution.

## Sources

- [Aggregated Deletion Propagation for Counting Conjunctive Query Answers](https://arxiv.org/abs/2010.08694)

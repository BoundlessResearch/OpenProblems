# Minimax Sample Complexity and Plan-Suboptimality Bounds for Adaptive Vector-Filtered Cardinality Estimation

## Question

Motivated by Exqutor (Kim et al., ICDE 2026, arXiv:2512.09695v4), which integrates index-assisted exact cardinality estimation and adaptive-size sampling into pgvector, VBASE, and DuckDB for hybrid relational-vector analytical queries, consider a table $R$ of $n$ tuples combining structured attributes with $d$-dimensional embeddings, queried by a conjunction of a relational predicate $P$ (selectivity $p$) and a vector similarity predicate $V = \{x \in R : \|v(x) - q\|_2 \le r\}$ (or a top-$k$ ANN predicate) without a joint composite index. Establish minimax-optimal adaptive sample-size complexity bounds $m^*(n, d, s, \epsilon, \delta)$ required to estimate the joint selectivity $s = |P \cap V| / n$ within multiplicative error $(1 \pm \epsilon)$ with probability at least $1 - \delta$ under arbitrary correlation between structured attributes and metric neighborhoods, and prove tight upper and lower bounds on the resulting worst-case query-plan cost ratio (between pre-filter, post-filter, and join-reordered plans) relative to an oracle optimizer with exact joint cardinalities.

## Known

Table-augmented RAG and scientific data-lake analytics increasingly combine SQL joins with high-dimensional vector search, where misestimated joint selectivities cause multi-order-of-magnitude plan regressions.

## Sources

- [Exqutor: Extended Query Optimizer for Vector-augmented Analytical Queries (arXiv:2512.09695)](https://arxiv.org/abs/2512.09695)

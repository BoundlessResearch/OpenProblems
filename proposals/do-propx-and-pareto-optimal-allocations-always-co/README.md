# Do PROPX and Pareto-optimal allocations always coexist for indivisible chores with equal shares and strictly positive costs ($n\ge 3$, $m>n$)?

## Question

In fair division of indivisible chores among $n$ agents with additive cost functions $c_i:M\to\mathbb{R}_{>0}$, an allocation $X=(X_1,\dots,X_n)$ of the $m$ chores satisfies proportionality up to any chore (PROPX) under equal shares if for every agent $i$ and every chore $e\in X_i$, removing $e$ brings $i$'s cost to at most $\mathrm{PROP}_i=\tfrac{1}{n}c_i(M)$; it is Pareto-optimal (PO) if no complete allocation gives no agent higher cost and some agent strictly lower cost. Is it true that for every $n\ge 3$, every $m>n$, and all strictly positive additive cost functions, there exists a complete allocation that is simultaneously PROPX (under equal shares) and PO?

## Known

Haris Aziz and Bo Li, "On the Incompatibility of Weighted PROPX and Pareto Optimality for Indivisible Chores" (arXiv:2608.16130, 2026), state verbatim: "To the best of our knowledge, the case of exactly equal shares and strictly positive costs remains open for n ≥ 3 when m > n." PROPX chore allocations always exist and are polynomial-time computable (Li–Li–Wu 2022); PROPX and PO are incompatible when zero-cost chores are allowed, and PROPX is incompatible with fractional PO even under strictly positive costs. PROPX + PO is known to always exist for $n=2$, for any $n$ with $m\le n$, and for lexicographic or bi-valued costs; Aziz and Li prove incompatibility of weighted PROPX and PO under unequal shares (already $n=2,m=4$, and $n\ge 3,m=n+1$ with shares arbitrarily close to equal), but their counterexamples break down at exact equal shares. No site entry concerns PROPX; the nearest entry CS-J-MECH-0053 (complete EF1 and Pareto-optimal allocations under mixed-sign additive valuations) is distinct. arXiv and web searches in December 2026 found no resolution.

## Sources

- [On the Incompatibility of Weighted PROPX and Pareto Optimality for Indivisible Chores](https://arxiv.org/abs/2608.16130)

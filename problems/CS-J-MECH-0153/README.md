# Can a complete (2 + epsilon)-EFX chore allocation be computed in polynomial time?

## Question

An arbitrary number of agents have strictly positive binary-encoded rational disutilities for each indivisible chore and additive disutilities $d_i$ for bundles. Can one compute, for each fixed rational $\varepsilon>0$, in polynomial time a partition $X$ of all chores such that for every pair of agents $i,h$ and every $j\in X_i$ one has $d_i(X_i\setminus\{j\})\le(2+\varepsilon)d_i(X_h)$?

## Known

The source reports an existential factor two and gives an algorithm with factor $3+\varepsilon$. A separate flow-and-matching approach (arXiv:2611.07468) also reaches $3+\varepsilon$. The target is an algorithm approaching the existential guarantee, with no bound on the number of agents.

The quantifier over removed chores matters: removing only a most burdensome chore would give a weaker EF1-type condition. The catalogue question on exact EFX for three agents has a different domain and target.

## Sources

- [A Polynomial-Time Algorithm for Constant-Factor EFX Allocations of Chores](https://arxiv.org/abs/2611.21387), arXiv:2611.21387 (2026), Section 5, first concluding question.

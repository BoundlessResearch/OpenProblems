# How many ownership changes are needed for online chore division with upgrades and EF1?

## Question

There are $n\ge 2$ agents with additive nonnegative costs. Each indivisible chore arrives with all its costs revealed. After each arrival allocate all chores seen so far. For each agent there must be an injection from her previous bundle to her new one mapping every chore to a chore of no greater cost to her. Also require EF1 at every prefix: for each ordered pair $i,j$, agent $i$ weakly prefers her own bundle to $j$'s after removing at most one chore from her own bundle.

Among deterministic online algorithms with no horizon information, determine the optimal worst-case total number of ownership changes over $m$ arrivals as a function of $n,m$. Count one per previously allocated chore whose owner differs between consecutive allocations, counting later moves again. Can one guarantee subquadratic total cost in $m$ for fixed $n$?

## Known

Round-robin insertion maintains these conditions and even provides a maximin-share approximation. The immediate move bound is $m(m-1)/2$, since at most $t-1$ earlier chores move at arrival $t$. The authors leave reassignment bounds open.

An upgrade protects the quality of an agent's assignments but does not control administrative disruption. This version isolates the cost of maintaining EF1 without imposing an additional share guarantee.

## Sources

- [Online Fair Division of Chores with Upgrade Recourse](https://arxiv.org/abs/2611.00432), arXiv:2611.00432 (2026), discussion of reassignment bounds and Theorem 3.2.

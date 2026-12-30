# Can a randomized strategyproof two-facility mechanism beat Hybrid-Distance on all Ptolemaic spaces?

## Question

Consider any metric satisfying $d(u,w)d(v,z)\le d(u,v)d(w,z)+d(u,z)d(v,w)$ for every quadruple. Agents report locations. A randomized rule outputs a nonempty set of at most two locations in the space. Individual cost is distance from the true location to the nearest facility. No agent may reduce expected cost by misreporting with all other reports fixed.

Is there such a rule with a uniform expected total cost approximation factor strictly below $(74+4\sqrt{3})/23$ over all these spaces, population sizes and profiles of positive optimum? The benchmark is the infimum total cost of at most two facilities.

## Known

Hybrid-Distance mixes Proportional with a lottery over report pairs weighted by their distances. The source proves strategyproofness on Ptolemaic spaces and tight optimality of its factor within this fixed-mixture family.

A better mechanism must escape that family while preserving incentives at every report profile. Optimizing a mixture separately on each profile could change its lottery in response to an agent's deviation, so pointwise welfare bounds alone do not suffice.

## Sources

- [Randomized Strategyproof Facility Location: Two Facilities and Beyond](https://arxiv.org/abs/2608.22484), arXiv:2608.22484 (2026), Theorems 1 and 2 and the concluding two-facility question.

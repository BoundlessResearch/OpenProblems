# Is there a combined-complexity FPRAS for uniform operational consistent query answering under arbitrary keys and functional dependencies?

## Question

For a database $D$, a set $\Sigma$ of constraints and a self-join-free Boolean conjunctive query $q$ of bounded generalized hypertreewidth, uniform operational consistent query answering asks to approximate the fraction of operational subset repairs of $(D,\Sigma)$ that satisfy $q$. Is there, for every fixed generalized-hypertreewidth bound $k$, a fully polynomial-time randomized approximation scheme (FPRAS) in combined complexity — running in time $\mathrm{poly}(|D|+|\Sigma|+|q|+1/\varepsilon)$ and returning a $(1\pm\varepsilon)$-approximation with probability $\ge 3/4$ — when $\Sigma$ is an arbitrary set of keys or functional dependencies?

## Known

Calautti, Livshits, Pieris and Schneider, "Combined Approximations for Uniform Operational Consistent Query Answering" (arXiv:2312.08038, December 2023), prove that such a combined-complexity FPRAS exists for self-join-free conjunctive queries of bounded generalized hypertreewidth, and that efficient approximation is unlikely if either self-join-freeness or bounded generalized hypertreewidth is dropped. Their Future Work section states that it "remains open whether those results can be extended to more general constraints such as arbitrary keys or even functional dependencies", and that settling this is their next research goal; the settled case is primary keys. The nearest site entry, CS-E-DB-0044 (minimum cell-update repairs under arbitrary FDs), concerns a different repair notion. arXiv and web searches (December 2026) found no resolution.

## Sources

- [Combined Approximations for Uniform Operational Consistent Query Answering](https://arxiv.org/abs/2312.08038)

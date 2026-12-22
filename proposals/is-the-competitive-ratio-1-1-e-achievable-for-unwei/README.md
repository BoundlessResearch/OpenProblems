# Is the competitive ratio $1-1/e$ achievable for unweighted online matching with arbitrary stochastic rewards?

## Question

Online matching with stochastic rewards (OMSR), unweighted: $m$ offline resources of unit capacity are known; online vertices $t=1,\dots,T$ arrive one by one, revealing probabilities $p_{t,i}\in[0,1]$. On arrival of $t$ the algorithm may probe one currently available resource $i$; the probe succeeds independently with probability $p_{t,i}$, giving reward $1$ and making $i$ unavailable, and otherwise $i$ stays available. The benchmark is the adaptive offline optimum: a policy that knows all probabilities, may probe each arrival at most once in any order, and adapts to realised outcomes. Is there a randomised online algorithm whose expected reward is at least $(1-1/e)$ times that of the adaptive offline benchmark on every instance with arbitrary probabilities?

## Known

Udwani, "Online Matching with Arbitrary Stochastic Rewards" (arXiv:2611.03598v1, Nov 2026), gives Perturbed Greedy, which is $0.591$-competitive in the unweighted and $0.531$-competitive in the vertex-weighted setting against the adaptive offline benchmark, the first ratios above $1/2$ for arbitrary probabilities (Greedy is $1/2$-competitive, the best possible for deterministic algorithms). Earlier progress, starting from Mehta and Panigrahi (FOCS 2012), covered equal, vanishing or decomposable probabilities. Section 6: "The best competitive ratio for OMSR with arbitrary probabilities is not known, with or without weights. ... Is $1-1/e$ achievable, with or without weights?" In the unweighted setting no upper bound below $1-1/e$ is known against this benchmark. This record states the achievable side for the unweighted case. Related site entries: CS-H-OL-0056 (edge-weighted online bipartite matching) and CS-H-OL-0101 (known-i.i.d. edge-weighted matching). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Online Matching with Arbitrary Stochastic Rewards](https://arxiv.org/abs/2611.03598)

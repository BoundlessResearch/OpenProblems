# Do ((2l-b-1)/(b-1), b)-hopsets of size O~(m^{1+1/l}) exist on sparse graphs for hopbound b at least 3?

## Question

A $(k,\beta)$-hopset of an undirected unweighted graph $G=(V,E)$ is a set $F$ of edges on $V$, each $(x,y)\in F$ weighted $\delta_G(x,y)$, such that for all $u,v$ some path in $G\cup F$ with at most $\beta$ edges has weight at most $k\,\delta_G(u,v)$; its size is $|F|$. For integers $\beta\ge3$ and $\ell>\beta$, does every graph with $m=O(n)$ edges have a $\bigl(\tfrac{2\ell-\beta-1}{\beta-1},\beta\bigr)$-hopset of size $\tilde O(m^{1+1/\ell})$, where $\tilde O$ hides factors polylogarithmic in $n$?

## Known

Kadria and Roditty (A Tight Space Lower Bound for Pivot-Based Distance Oracles, arXiv:2610.29624v3, 2026, Section 7, Problem 1): "For integers β ≥ 3 and ℓ > β, is there a ((2ℓ−β−1)/(β−1), β)-hopset of size Õ(m^{1+1/ℓ}) for every graph with m = O(n)?" Their Theorem 4 shows that, under the Erdos girth conjecture, for fixed β ≥ 2 and ℓ > β some graphs with m = Θ(n) edges force every such hopset to have size Ω(m^{1+1/ℓ}). For β = 2, (2ℓ−3, 2)-hopsets of size O(m^{1+1/ℓ}) exist on sparse graphs (their Section A, using Kadria and Roditty 2025), so Theorem 3 is tight; "for β ≥ 3, we do not know whether the lower bound of Theorem 4 is tight." Stretch-k hub labelings are the same as (k,2)-hopsets up to constants. Related site entry CS-B-ROUT-0056 is Problem 3 of the same paper, about pivot-based 1-hop distance oracles. Searches of arXiv (ti and all queries on hopsets, December 2026) and the web found no resolution; later hopset papers (for example arXiv:2611.01297) give other trade-offs but not this one.

## Sources

- [A Tight Space Lower Bound for Pivot-Based Distance Oracles (Kadria, Roditty)](https://arxiv.org/abs/2610.29624)

# Gajjala's conjecture: does the maximum expected cycle count of a random cycle-factor satisfy $M_d(kd)=k\,H_d\,(1+o(1))$ uniformly for $k\ge 2$?

## Question

For a loopy $d$-regular digraph $G$ on $n$ vertices (every vertex has out-degree and in-degree $d$), a cycle-factor is a permutation $\sigma$ of the vertices all of whose arcs $(v,\sigma(v))$ lie in $G$; let $c(\sigma)$ be its number of cycles (fixed points counted as $1$-cycles). Let $M_d(n)$ be the maximum over all such $G$ with $n=kd$ of the expected value of $c(\sigma)$ for $\sigma$ drawn uniformly from the cycle-factors of $G$, and let $H_d=\sum_{j=1}^d 1/j$. Is it true that, as $d\to\infty$, $M_d(kd)=k\,H_d\,(1+o(1))$ uniformly for all $k\ge2$? Equivalently (the lower bound $k\,H_d$ is attained by $k$ disjoint copies of the complete looped digraph $K_d^{\circ}$), is $M_d(kd)\le(1+\varepsilon)\,k\,H_d$ for every $\varepsilon>0$ and all sufficiently large $d$, uniformly in $k\ge2$?

## Known

Rishikesh Gajjala, "Counterexamples to an Extremal Conjecture for Random Cycle-Factors" (arXiv:2604.26101v2, 7 May 2026, Section 5), disproves the exact-maximiser conjecture of Christoph, Draganić, Girão, Hurley, Michel and Müyesser (FOCS 2025) — that $k$ disjoint copies of $K_d^{\circ}$ uniquely maximise the expected cycle count with value $k\,H_d$ — by constructing, for every $d\ge3$ and every $k\ge2$, a $d$-regular digraph on $kd$ vertices whose expected cycle count strictly exceeds $k\,H_d$; the original picture does hold for $d=2$. In the concluding section the author conjectures that the additive excess over $k\,H_d$ is of lower order: verbatim, "We conjecture that this additive excess is lower order in the natural asymptotic regime: as $d\to\infty$, $M_d(kd) = k H_d (1 + o(1))$, uniformly for $k\ge2$." The order $\Theta(k\,H_d)$ is already known to be tight up to a constant: the entropy method of Christoph et al., "Cycle-factors of regular graphs via entropy" (arXiv:2507.19417v3, Sep 2026), proves an upper bound with explicit constant $4$ (and states the asymptotically equivalent Conjecture 4.1, $\le (1+o(1))(n\log d)/d$ as $d\to\infty$). Only the sharp constant $1$ (equivalently, that the excess is $o(k\,H_d)$ uniformly) remains open. An arXiv title search ("random cycle-factors"), a keyword web search, and inspection of the paper (December 2026) found no proof or disproof of the sharp-constant statement.

## Sources

- [Counterexamples to an Extremal Conjecture for Random Cycle-Factors](https://arxiv.org/abs/2604.26101)
- [Cycle-factors of regular graphs via entropy](https://arxiv.org/abs/2507.19417)

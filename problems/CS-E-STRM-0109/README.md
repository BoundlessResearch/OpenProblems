# Can the size of a maximum matching be approximated within a constant factor in one pass over a turnstile graph stream using $o(n^2)$ space?

## Question

A graph on vertex set $\{1,\dots,n\}$ is given by a single pass over a stream of edge insertions and deletions such that at every moment each edge is present at most once (strict turnstile model); the input graph $G$ is the final edge set. Is there a constant $\alpha\ge1$ and a randomized one-pass algorithm using $o(n^2)$ bits of memory that, on every such stream, outputs an estimate $\hat\mu$ with $\mu(G)/\alpha\le\hat\mu\le\alpha\,\mu(G)$ with probability at least $2/3$, where $\mu(G)$ is the maximum matching size?

## Known

Sublinear.info Problem 64 (Andrew McGregor, Bertinoro 2014), "Matchings in the Turnstile Model": "Is it possible to approximate the size of the maximum cardinality matching up to constant factor given a single pass and o(n^2) space?" Without deletions, a 2-approximation takes $O(n\log n)$ space. For outputting the edges of an $\alpha$-approximate matching, space is settled at $\tilde\Theta(n^2/\alpha^3)$ (Assadi, Khanna, Li and Yaroslavtsev 2016; Chitnis et al. 2016; tightened to $\Theta(n^2/\alpha^3)$ for $\alpha\ll n^{1/2}$ by Dark–Konrad CCC 2020 and Assadi–Shah ITCS 2022). For estimating the size, Assadi, Khanna and Li (SODA 2017, arXiv:1701.04364) give an $\tilde O(n^2/\alpha^4)$ upper bound and an $\Omega(n/\alpha^2)$ dense lower bound (plus $\Omega(\sqrt n/\alpha^{2.5})$ for sparse graphs and $n^{2-O(\varepsilon)}$ for $(1+\varepsilon)$-approximation), leaving the $o(n^2)$ question open for constant $\alpha$. McGregor (arXiv:2609.19136, September 2026) estimates matching size within $(1+\varepsilon)(a+2)$ in one-pass dynamic streams using $O(\varepsilon^{-4/3}a^{4/3}n^{2/3}\operatorname{polylog} n)$ space, but only for graphs of arboricity at most $a$; general graphs remain open. Re-checked in December 2026: arXiv searches, a web search, and bulk-claim lists found no resolution or claim. Related site entries: CS-E-STRM-0008 (better than 1/2 approximation in insertion-only streams, currently marked claimed) and CS-E-STRM-0087 (streaming verification for maximum matching) are different questions.

## Sources

- [Sublinear.info Open Problem 64: Matchings in the Turnstile Model](https://sublinear.info/64)
- [On Estimating Maximum Matching Size in Graph Streams](https://arxiv.org/abs/1701.04364)
- [Maximum Matching Size for Bounded Arboricity Graphs in the Dynamic Graph Stream Model using Õ(n^{2/3}) space](https://arxiv.org/abs/2609.19136)

# Can the size of a maximum matching be approximated within a constant factor in one pass over a turnstile graph stream using $o(n^2)$ space?

## Question

A graph on vertex set $\{1,\dots,n\}$ is given by a single pass over a stream of edge insertions and deletions such that at every moment each edge is present at most once (strict turnstile model); the input graph $G$ is the final edge set. Is there a constant $\alpha\ge1$ and a randomized one-pass algorithm using $o(n^2)$ bits of memory that, on every such stream, outputs an estimate $\hat\mu$ with $\mu(G)/\alpha\le\hat\mu\le\alpha\,\mu(G)$ with probability at least $2/3$, where $\mu(G)$ is the maximum matching size?

## Known

Sublinear.info Problem 64 (Andrew McGregor, Bertinoro 2014), "Matchings in the Turnstile Model": "Is it possible to approximate the size of the maximum cardinality matching up to constant factor given a single pass and o(n^2) space?" Without deletions, a 2-approximation takes $O(n\log n)$ space. The page's update records that the version that must output the edges of an $\alpha$-approximate matching is settled at $\tilde\Theta(n^2/\alpha^3)$ space (Assadi, Khanna, Li and Yaroslavtsev 2016; Chitnis et al. 2016), while for estimating the size the bounds are $\Omega(n/\alpha^2)$ and $\tilde O(n^2/\alpha^4)$ (Assadi, Khanna and Li, SODA 2017), which leaves the $o(n^2)$ question open for constant $\alpha$. McGregor (arXiv:2609.19136, September 2026) estimates the matching size within $(1+\epsilon)(\alpha+2)$ in dynamic streams using $\tilde O(\alpha^{4/3}n^{2/3})$ space, but only for graphs of arboricity at most $\alpha$; general graphs remain open. Re-checked in December 2026: arXiv searches with several phrasings (including title searches), a web search, and the OpenAI and Valency bulk-claim lists found no resolution or claim. Related site entries: CS-E-STRM-0008 (better than 1/2 approximation in insertion-only streams) and CS-E-STRM-0087 (streaming verification for maximum matching) are different questions.

## Sources

- [Sublinear.info Open Problem 64: Matchings in the Turnstile Model](https://sublinear.info/64)
- [Maximum Matching Size for Bounded Arboricity Graphs in the Dynamic Graph Stream Model using Õ(n^{2/3}) space](https://arxiv.org/abs/2609.19136)

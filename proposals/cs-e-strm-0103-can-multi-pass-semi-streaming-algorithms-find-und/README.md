# Can multi-pass semi-streaming algorithms find undirected paths longer than $\Theta(d)$?

## Question

In the graph-streaming model the edges of an undirected simple graph on $n$ vertices arrive one by one in adversarial order; a $p$-pass semi-streaming algorithm makes $p$ sequential passes using $O(n\,\mathrm{polylog}\,n)$ bits of memory. Let $d = 2|E|/n$ be the average degree and $\mathrm{lp}(G)$ the length of a longest simple path. Are there a constant number of passes $p$, a constant $\alpha\ge 1$ and a function $f(n)\to\infty$, together with a $p$-pass semi-streaming algorithm, that on every $n$-vertex graph and every adversarial edge ordering outputs (with probability at least $2/3$) a simple path of length at least $\min(\mathrm{lp}(G)/\alpha,\; f(n)\cdot d)$ -- that is, a path asymptotically longer than any fixed constant multiple of the average degree $d$?

## Known

Christian Konrad and Chhaya Trehan, "Constructing Long Paths in Graph Streams" (arXiv:2508.16022, ESA 2025), give a single-pass semi-streaming algorithm that finds a simple path of length about $d/3$, and pose as Open Question 2: "Second, for undirected graphs, are there multi-pass semi-streaming algorithms that allow us to compute longer paths than $\Theta(d)$, where $d$ is the average degree of the input graph?" No multi-pass algorithm beating the $\Theta(d)$ barrier is known. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Constructing Long Paths in Graph Streams](https://arxiv.org/abs/2508.16022)

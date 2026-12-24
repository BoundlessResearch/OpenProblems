# Is there a robust linear-time algorithm that finds a dominating pair in an AT-free graph?

## Question

An asteroidal triple in a graph $G$ is an independent set $\{x,y,z\}$ such that each two of its vertices are joined by a path avoiding the closed neighbourhood of the third; $G$ is AT-free if it has none. Distinct vertices $u,v$ of a connected graph form a dominating pair if the vertex set of every $u$–$v$ path is a dominating set. Is there a deterministic algorithm that, given an arbitrary connected graph $G$ with $n$ vertices and $m$ edges in adjacency-list form, runs in $O(n+m)$ time and either outputs a dominating pair of $G$ or correctly reports that $G$ is not AT-free (robust in the sense of Raghavan and Spinrad; no certificate is required for the report)?

## Known

The problem was posed by Kratsch and Spinrad (Between O(nm) and O(n^α), SIAM J. Comput. 36(2), 2006) and re-posed by Nogler, Totschnig and Vassilevska Williams (Asteroidal Triples and Friends in (Likely Necessary) Matrix Multiplication Time, arXiv:2610.22133v1, 15 October 2026, Open Problems): "This leads to an interesting open question: is there a robust, linear-time algorithm for finding a dominating pair in an AT-free graph? Here, “robust” is used in the sense of [79]; a robust linear-time algorithm must take an arbitrary (i.e., not necessarily AT-free) graph as input and, in linear time, either output a dominating pair or correctly report that the graph is not AT-free." Reference [79] is Raghavan and Spinrad, Robust algorithms for restricted domains (J. Algorithms 48(1), 2003). Corneil, Olariu and Stewart proved that every connected AT-free graph has a dominating pair (SIAM J. Discrete Math. 1997) and found one in linear time for AT-free inputs (SIAM J. Comput. 1999); that algorithm is not robust. Nogler, Totschnig and Vassilevska Williams show that recognising AT-free graphs, finding a dominating pair in a general graph and verifying that a given pair is dominating are as hard as triangle detection, and give $\tilde O(n^\omega)$ algorithms for recognition and for listing all dominating pairs; so neither recognition nor verification can be part of a linear-time robust algorithm unless $\omega=2$ or a fine-grained hypothesis fails. arXiv and web searches (December 2026) found no resolution.

## Sources

- [Asteroidal Triples and Friends in (Likely Necessary) Matrix Multiplication Time](https://arxiv.org/abs/2610.22133v1)

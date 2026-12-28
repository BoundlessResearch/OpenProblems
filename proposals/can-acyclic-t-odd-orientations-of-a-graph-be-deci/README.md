# Can acyclic T-odd orientations of a graph be decided in deterministic polynomial time?

## Question

Let $G$ be a finite simple undirected graph and $T\subseteq V(G)$. An orientation of $G$ is $T$-odd if a vertex $v$ has odd in-degree if and only if $v\in T$. Is there a deterministic polynomial-time algorithm that decides whether $(G,T)$ has an acyclic $T$-odd orientation?

## Known

Without acyclicity the parity orientation problem is polynomial (Chevalier, Jaeger, Payan and Xuong, 1983). Gravier, Petiteau and Sivignon (arXiv:2603.09475, Problem 1) write "The complexity of this decision problem remains an open question." and continue that Szegedy proposed a randomized polynomial algorithm, that it is not known whether the problem belongs to co-NP, and that it is NP-complete on partially directed graphs even for planar cubic graphs (arXiv:2504.20935). The earlier note 2504.20935 says the problem "remains open even on planar or 3-regular graphs", and that an easy consequence of Szegedy gives a polynomial algorithm for planar graphs when $|T|=|V|-1$. The 2026 paper gives three necessary conditions (a parity condition and the existence of a potential source and of a potential sink), graph classes where subsets of them are sufficient following Frank and Kiraly (2002), and a full solution for Cartesian products of paths and cycles, all with constructive polynomial algorithms. Its conclusion poses only the recognition problem for the class C_{PS S-bar} and small tori such as C_3 x C_q, and does not resolve Problem 1. Note that the Lean target asks whether the problem is in P, not the dichotomy P or NP-complete. An NP-hardness proof would refute it only under P != NP, while a derandomization of Szegedy would prove it. Searches of the arXiv API and the web in December 2026 found no resolution.

## Sources

- [Some polynomial classes for the acyclic orientation with parity constraint problem](https://arxiv.org/abs/2603.09475)
- [Note about the complexity of the acyclic orientation with parity constraint problem](https://arxiv.org/abs/2504.20935)

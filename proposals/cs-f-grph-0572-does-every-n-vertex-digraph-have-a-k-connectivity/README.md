# Does every $n$-vertex digraph have a $k$-connectivity preserver with $O(kn)$ edges?

## Question

Two vertices $s,t$ of a digraph are $i$-connected if there are $i$ arc-disjoint paths from $s$ to $t$ and $i$ arc-disjoint paths from $t$ to $s$. A $k$-connectivity preserver of $G$ is a spanning subgraph $H$ such that for every $i\le k$ the $i$-connected components of $H$ and $G$ coincide. Is there a constant $C$ such that every $n$-vertex digraph has a $k$-connectivity preserver with at most $Ckn$ arcs, for all $k\ge1$?

## Known

Hoppenworth, Saranurak and Wang (Near-Optimal Fault-Tolerant Strong Connectivity Preservers, FOCS 2025, arXiv:2510.02562) prove $k$-connectivity preservers with $O(n\sqrt{nk})$ and $O(k4^kn\log n)$ edges against the $\Omega(nk)$ lower bound, and state Conjecture 7.1: "For every positive integer k, every n-vertex directed graph admits a k-connectivity preserver with O(kn) edges." In undirected graphs $\Theta(kn)$ is achieved by Nagamochi and Ibaraki. Related but not a resolution: Lee and Fan (Optimal-Size Strong Connectivity Preservers under Two Edge Failures in Subcubic Time, arXiv:2611.16313, November 2026) settle the size of 2-fault-tolerant strong connectivity preservers, which are stronger objects (a $(k-1)$-fault-tolerant preserver is a $k$-connectivity preserver but not conversely; HSW Theorem B.3 separates them), so the conjecture is untouched. Related entry: distance preservers (CS-B-ROUT-0003). arXiv searches (abstracts with "connectivity preserver") and a web search in December 2026 found no resolution.

## Sources

- [Near-Optimal Fault-Tolerant Strong Connectivity Preservers](https://arxiv.org/abs/2510.02562)
- [Optimal-Size Strong Connectivity Preservers under Two Edge Failures in Subcubic Time](https://arxiv.org/abs/2611.16313)

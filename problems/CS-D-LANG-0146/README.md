# Is argument redundancy decidable for terminating term rewriting systems?

## Question

Let $R$ be a finite term rewriting system over a ranked signature $F$ with a non-empty set of ground terms. For a function symbol $f$ of arity $k$ and an index $1\le i\le k$, call the $i$-th argument of $f$ redundant with respect to the ground normalization semantics $\mathrm{nf}_R$ if, for every ground context $C[\,]$, every ground term $t=f(t_1,\dots,t_k)$ and every ground term $s$, the terms $C[f(t_1,\dots,t_k)]$ and $C[f(t_1,\dots,t_{i-1},s,t_{i+1},\dots,t_k)]$ have exactly the same set of reachable ground normal forms. Is the following decision problem decidable: given such an $R$ (promised to be terminating), a symbol $f$ and an index $i$, is the $i$-th argument of $f$ redundant with respect to $\mathrm{nf}_R$?

## Known

Maria Alpuente, Santiago Escobar and Salvador Lucas, "Removing Redundant Arguments Automatically" (arXiv:cs/0601039, Theory and Practice of Logic Programming 2007), prove that redundancy is decidable for left-linear right-ground TRSs, and state (Section 5, p. 10): "It is an open problem whether redundancy is decidable for terminating TRSs." The terminating case includes systems that are neither left-linear nor right-ground, where the finite-reachability arguments used in the decidable case break down. arXiv and web searches in December 2026 found no resolution for the terminating case.

## Sources

- [Removing Redundant Arguments Automatically](https://arxiv.org/abs/cs/0601039)

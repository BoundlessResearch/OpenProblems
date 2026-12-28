# Does the flip graph of $r$-signotopes have minimum degree $n-r+1$ and $(n-r+1)$-connectivity for every $r\ge3$?

## Question

An $r$-signotope on $\{1,\dots,n\}$ is a map $\sigma$ assigning a sign in $\{+,-\}$ to every $r$-element subset so that on each $(r+1)$-element subset $T=\{x_0<\dots<x_r\}$ the sequence of signs $\sigma(T\setminus\{x_i\})$, $i=0,\dots,r$, changes sign at most once (equivalently, there are no $a<b<c$ in $T$ with $\sigma(T\setminus\{a\})=\sigma(T\setminus\{c\})\neq\sigma(T\setminus\{b\})$). The flip graph $G_n^r$ has the $r$-signotopes as vertices, two being adjacent when they differ on exactly one $r$-element subset. Is it true that for every $r\ge3$ and $n\ge r$ the graph $G_n^r$ has minimum degree $n-r+1$ and is $(n-r+1)$-connected (no set of fewer than $n-r+1$ vertices disconnects it)?

## Known

The conjecture is Conjecture 1 of Yan Alves Radtke, Stefan Felsner, Johannes Obenaus, Sandro Roch, Manfred Scheucher and Birgit Vogtenhuber, "Flip Graph Connectivity for Arrangements of Pseudolines and Pseudocircles" (arXiv:2310.19711v1, 30 October 2023), where it is attributed to Felsner and Weil and stated verbatim as: "For every $r\ge3$, the flip graph $G_n^r$ of $r$-signotopes on $n$ elements has minimum degree $n-r+1$ and is $(n-r+1)$-connected." The $r=1$ and $r=2$ cases are known (they reduce to the degree and connectivity of hypercubes and permutahedra); the paper proves the connectivity part for $r=3$ and sufficiently large $n$ (its Theorem 1 covers $n\le7$ and $n\ge24$, leaving $8\le n\le23$ open), using that for $3$-signotopes the degree equals the number of triangles in the corresponding simple arrangement of pseudolines. This is a different conjecture from the signotope-extendability conjecture of Bergold, Felsner and Scheucher ("An extension theorem for signotopes", arXiv:2303.04079), which concerns non-extendable signotopes in even ranks and is on the site as MATH-GE-DG-0108; a December 2026 arXiv title search for "signotope" and a web search found only that extendability line of work and unique-sink-orientation / few-plus-sign results, none settling the flip-graph minimum-degree or connectivity conjecture.

## Sources

- [Flip Graph Connectivity for Arrangements of Pseudolines and Pseudocircles](https://arxiv.org/abs/2310.19711)

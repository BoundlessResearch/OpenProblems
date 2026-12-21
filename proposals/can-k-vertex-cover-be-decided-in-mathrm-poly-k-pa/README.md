# Can $k$-Vertex Cover be decided in $\mathrm{poly}(k)$ passes with $O(k\log n)$ bits of streaming memory?

## Question

In the insertion-only Edge Arrival streaming model, a simple undirected graph on $n$ vertices is presented as a stream of its edges and an algorithm with bounded working memory makes several passes over the stream. Is there a deterministic algorithm that, using $O(k\log n)$ bits of memory (the information-theoretic minimum needed to store a $k$-vertex solution) and $\mathrm{poly}(k)$ passes, decides whether the graph has a vertex cover of size at most $k$? Equivalently, must optimal $O(k\log n)$-bit space force a number of passes super-polynomial in $k$?

## Known

Chitnis et al. (SODA 2015, SODA 2016) solve parameterized $k$-Vertex Cover in one pass using $\tilde O(k^2\log n)$ bits, matching a $\Omega(k^2)$ single-pass space lower bound. Rajesh Chitnis and Graham Cormode, "Towards a Theory of Parameterized Streaming Algorithms" (IPEC 2019, LIPIcs vol. 148, Section 4), reduce the space to the optimal $O(k\log n)$ bits at the cost of $2^k$ passes by simulating the branching tree over the fixed-order stream, and ask verbatim: "Can we reduce the number of passes to poly(k), or instead show that we need passes which are superpolynomial in k if we restrict space usage to O(k log n) bits?" Communication lower bounds of Abboud et al. (2019) give only $R\cdot S=\Omega(k^2)$, hence a $\Omega(k/\log n)$-pass lower bound at $S=O(k\log n)$, leaving an exponential gap to the $2^k$-pass upper bound. Oostveen and van Leeuwen, "Parameterized Complexity of Streaming Diameter and Connectivity Problems" (Algorithmica 86, 2024; arXiv:2207.04872), construct a streaming $2k$-vertex kernel in $\mathrm{poly}(k)$ passes and $O(k\log n)$ bits, but this is only a kernel, not a decision of $k$-Vertex Cover, so the question stays open; no 2025–2026 resolution exists.

## Sources

- [Towards a Theory of Parameterized Streaming Algorithms (IPEC 2019)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol148-ipec2019/LIPIcs.IPEC.2019.7/LIPIcs.IPEC.2019.7.pdf)
- [Parameterized Complexity of Streaming Diameter and Connectivity Problems](https://arxiv.org/abs/2207.04872)

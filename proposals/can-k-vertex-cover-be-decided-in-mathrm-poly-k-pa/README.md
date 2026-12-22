# Can $k$-Vertex Cover be decided in $\mathrm{poly}(k)$ passes with $O(k\log n)$ bits of streaming memory?

## Question

In the insertion-only Edge Arrival streaming model, a simple undirected graph $G$ on $n$ vertices is presented as a stream of its edges in the **same fixed order** on every pass, and a streaming algorithm with bounded working memory makes multiple passes over the stream. Is there a deterministic algorithm that, using $O(k \log n)$ bits of memory (the information-theoretic minimum to store a $k$-vertex solution) and $\mathrm{poly}(k)$ passes over the fixed-order stream, decides whether $G$ has a vertex cover of size at most $k$? Equivalently, must optimal $O(k \log n)$-bit space force a number of passes superpolynomial in $k$?

## Known

For one-pass parameterized $k$-Vertex Cover, Chitnis et al. achieve $O(k^2 \log n)$ bits deterministically in insertion-only streams (SODA 2015) and $\tilde{O}(k^2)$ bits with randomization in dynamic/turnstile streams (SODA 2016), matching an $\Omega(k^2)$ single-pass space lower bound. Rajesh Chitnis and Graham Cormode ("Towards a Theory of Parameterized Streaming Algorithms", IPEC 2019, LIPIcs Vol. 148, p. 7:14; arXiv:1911.09650v1, Section 4) reduce working memory to the optimal $O(k \log n)$ bits at the cost of $2^k$ passes over a fixed-order stream (Theorem 4 / Algorithm 1), and ask verbatim in Section 4: *"Can we reduce the number of passes to $\mathrm{poly}(k)$, or instead show that we need passes which are superpolynomial in $k$ if we restrict space usage to $O(k \log n)$ bits?"* The immediately following sentence reads verbatim: *"The only known lower bound for such algorithms is $(k/\log n)$ passes (see Theorem 5)."* (From the $R \cdot S = \Omega(k^2)$ pass-space lower bound of Abboud et al., 2019; note Theorem 5 in `arXiv:1911.09650v1` has a minor typo printing $n^2$ for $k^2$, while Figure 3 states $\Omega(k/\log n)$.)

Oostveen and van Leeuwen ("Parameterized Complexity of Streaming Diameter and Connectivity Problems", *Algorithmica* 86, 2024; arXiv:2207.04872) construct a streaming $2k$-vertex kernel in $\mathrm{poly}(k)$ passes and $O(k \log n)$ bits, which produces a kernel rather than deciding $k$-Vertex Cover. arXiv and web searches conducted in December 2026 found no resolution (Oostveen & van Leeuwen 2024 remains the closest result).

## Sources

- [Towards a Theory of Parameterized Streaming Algorithms (IPEC 2019, LIPIcs Vol. 148)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol148-ipec2019/LIPIcs.IPEC.2019.7/LIPIcs.IPEC.2019.7.pdf)
- [arXiv Preprint of Chitnis & Cormode (arXiv:1911.09650)](https://arxiv.org/abs/1911.09650)
- [Parameterized Complexity of Streaming Diameter and Connectivity Problems (Algorithmica 86, 2024; arXiv:2207.04872)](https://arxiv.org/abs/2207.04872)

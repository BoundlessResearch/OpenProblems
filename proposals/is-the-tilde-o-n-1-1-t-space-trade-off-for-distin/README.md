# Is the $\tilde{O}(n^{1+1/t})$ space trade-off for distinguishing $q$-colorable from $q^t$-colorable graphs in random-order streams optimal?

## Question

For fixed integers $q \ge 3$ and $t \ge 2$, Assadi, Sundaresan, and Yazdanyar (SODA 2026, arXiv:2510.18177) give a single-pass random-order streaming algorithm using $\tilde{O}(n^{1+1/t})$ bits of space that distinguishes graphs with $\chi(G) \le q$ from graphs with $\chi(G) > q^t$. Is this space trade-off optimal? Formally, for every fixed $q \ge 3$, $t \ge 2$, and $\varepsilon > 0$, is it true that no family of single-pass randomized streaming algorithms that distinguishes $\chi(G) \le q$ from $\chi(G) > q^t$ on uniformly random-order edge streams (for all $n \ge q^t + 1$, with success probability at least $2/3$) can use $O(n^{1+1/t-\varepsilon})$ bits of space?

*(Note on $q = 2$: although the upper bound of arXiv:2510.18177 applies for $q, t \ge 2$, testing $2$-colorability / bipartiteness is solvable in $O(n \log n)$ bits even in adversarial insertion-only streams by maintaining a spanning forest, so the $\Omega(n^{1+1/t-\varepsilon})$ lower bound fails at $q = 2$; hence the optimality question targets $q \ge 3$.)*

## Known

Sepehr Assadi, Janani Sundaresan, and Helia Yazdanyar ("Coloring Graphs with Few Colors in the Streaming Model", SODA 2026, doi:10.1137/1.9781611978971.217; arXiv:2510.18177v1, Section 1.2, Open Problem 3) state verbatim: *"Is the tradeoff of $n^{1+1/t}$ space for distinguishing between $q$-colorable and $q^t$-colorable graphs in random-order streams optimal? The second part of Result 2 addresses the 'base case' of this tradeoff curve for $t < 2$, but can we prove this for larger values of $t$ as well (even a lower bound for a fixed choice of $t$ will be interesting)? Alternatively, are there better algorithms in this model?"* Immediately following Item 3, Section 1.2 continues verbatim: *"Throughout this paper, we primarily focused on single-pass streaming algorithms. It will also be very interesting to examine the power of multi-pass algorithms, even if with just two or three passes."*

In December 2026, an unrefereed preprint by Thoumi ("Improved Space Bounds for Promise Graph Coloring in Adversarial Streams", arXiv:2610.24644v2, 11 December 2026) addresses Open Problem 1 for $q = 3$ and the decision part of Open Problem 2 in *adversarial* streams, tightening the adversarial lower bound to $\Omega(n^2/q^5)$ for distinguishing $\chi(G) \le q$ vs. $\chi(G) \ge (q-1)^2$ (Corollary 3), while leaving random-order Open Problem 3 open. Distinct from `CS-E-STRM-0073` (bipartite matching pass-accuracy) and from `CS-E-STRM-0104` (adversarial-order 3-coloring in semi-streaming).

## Sources

- [Coloring Graphs with Few Colors in the Streaming Model (arXiv:2510.18177)](https://arxiv.org/abs/2510.18177)
- [SODA 2026 Proceedings (doi:10.1137/1.9781611978971.217)](https://doi.org/10.1137/1.9781611978971.217)
- [Thoumi, Improved Space Bounds for Promise Graph Coloring in Adversarial Streams (arXiv:2610.24644)](https://arxiv.org/abs/2610.24644)

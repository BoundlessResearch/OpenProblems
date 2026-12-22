# Is there a semi-streaming algorithm for exact bipartite maximum matching with $\mathrm{polylog}(n)$ passes?

## Question

The edges of a bipartite graph with $n$ vertices on each side arrive as a stream in an arbitrary (adversarial) order. A $p$-pass semi-streaming algorithm reads the stream $p$ times, keeps $O(n\,\mathrm{polylog}\,n)$ bits of memory between edges, and may use public random bits. Is there such an algorithm with $p=\mathrm{polylog}(n)$ passes that outputs a maximum-cardinality matching with probability at least $2/3$ on every graph and every edge order?

## Known

Blikstad, van den Brand, Efron, Mukhopadhyay and Nanongkai ("Nearly Optimal Communication and Query Complexity of Bipartite Matching", `arXiv:2208.02526`, FOCS 2022) settle the two-party communication complexity of bipartite matching up to polylogarithmic factors. Among their open problems (Sec. 1.2, item 2) they write verbatim: *"It will be exciting if a $\mathrm{polylog}(n)$-round $\tilde O(n)$-communication protocol exists. It will be even more exciting if this can be extended to a $\mathrm{polylog}(n)$-passes streaming algorithm (breaking [LSZ20, AJJ+22] and matching [GO16])."* The question is thus posed as an aspiration rather than a conjecture.

Here `[LSZ20]` refers to S. Cliff Liu, Zhao Song, and Hengjie Zhang ("Breaking the $n$-Pass Barrier: A Streaming Algorithm for Maximum Weight Bipartite Matching", `arXiv:2009.06106v1`; expanded in v4 with Lichen Zhang and Tianyi Zhou as *Space-Efficient Interior Point Method, with applications to Linear Programming and Maximum Weight Bipartite Matching*), which achieves $\widetilde{O}(\sqrt{m})$ passes and $\widetilde{O}(n)$ space for exact maximum **weight** bipartite matching; `[AJJ+22]` refers to Assadi, Jambulapati, Jin, Sidford, and Tian (`arXiv:2011.03495`, SODA 2022), which achieved $n^{3/4+o(1)}$ passes for randomized exact maximum **cardinality** bipartite matching; and `[GO16]` (Guruswami and Onak) proves an $\Omega(\log n / \log\log n)$-pass lower bound.

Two late-2026 breakthroughs improved the pass upper bounds while leaving the $\mathrm{polylog}(n)$-pass question open:
- Gary Hoppenworth, George Z. Li, Sepideh Mahabadi, and Jakub Tarnawski ("Semi-Streaming Reachability and Shortest Paths in $n^{1/3+o(1)}$ Passes", `arXiv:2611.05061`, 3 November 2026, Corollary 3) obtain a randomized semi-streaming algorithm for exact maximum cardinality bipartite matching in **$n^{2/3+o(1)}$ passes** (w.h.p., $\widetilde{O}(n)$ space) by combining their $n^{1/3+o(1)}$-pass single-source reachability algorithm with `[AJJ+22]`.
- Bojun Liu, S. Cliff Liu, and Shuaibo Yang ("Truly Sublinear Passes for Exact Maximum Weight Bipartite Matching", `arXiv:2612.16823`, 10 December 2026, Theorems 1–2) obtain, for polynomially bounded non-negative integer weights in $\widetilde{O}(n)$ space, a randomized algorithm in $\min\{m^{10/21+o(1)}, n^{2/3+o(1)}\}$ passes (w.h.p.) and a deterministic algorithm in $\widetilde{O}(\sqrt{m})$ passes.

The Lean statement treats the random seed as a public random string not charged to the memory bound. Whether $\mathrm{polylog}(n)$ passes suffice remains open as of December 2026. Approximate streaming matching entries on the site: `CS-E-STRM-0035`, `CS-E-STRM-0041`, `CS-E-STRM-0008`; the demand-query question from the same paper is `CS-F-CPLX-0254`.

## Sources

- [Blikstad et al., Nearly Optimal Communication and Query Complexity of Bipartite Matching (FOCS 2022, arXiv:2208.02526)](https://arxiv.org/abs/2208.02526)
- [Liu, Song & Zhang, Breaking the n-Pass Barrier (arXiv:2009.06106)](https://arxiv.org/abs/2009.06106)
- [Assadi et al., Semi-Streaming Bipartite Matching in Fewer Passes (SODA 2022, arXiv:2011.03495)](https://arxiv.org/abs/2011.03495)
- [Hoppenworth, Li, Mahabadi & Tarnawski, Semi-Streaming Reachability and Shortest Paths in n^{1/3+o(1)} Passes (arXiv:2611.05061)](https://arxiv.org/abs/2611.05061)
- [Liu, Liu & Yang, Truly Sublinear Passes for Exact Maximum Weight Bipartite Matching (arXiv:2612.16823)](https://arxiv.org/abs/2612.16823)

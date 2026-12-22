# Is there a semi-streaming algorithm for exact bipartite maximum matching with $\mathrm{polylog}(n)$ passes?

## Question

The edges of a bipartite graph with $n$ vertices on each side arrive as a stream in an arbitrary (adversarial) order. A $p$-pass semi-streaming algorithm reads the stream $p$ times, keeps $O(n\,\mathrm{polylog}\,n)$ bits of memory between edges, and may use public random bits. Is there such an algorithm with $p=\mathrm{polylog}(n)$ passes that outputs a maximum-cardinality matching with probability at least $2/3$ on every graph and every edge order?

## Known

Blikstad, van den Brand, Efron, Mukhopadhyay and Nanongkai (Nearly Optimal Communication and Query Complexity of Bipartite Matching, arXiv:2208.02526, FOCS 2022) settle the two-party communication complexity of bipartite matching up to polylogarithmic factors. Among their open problems (Sec. 1.2, item 2) they write: "It will be exciting if a $\mathrm{polylog}(n)$-round $\tilde O(n)$-communication protocol exists. It will be even more exciting if this can be extended to a $\mathrm{polylog}(n)$-passes streaming algorithm (breaking [LSZ20, AJJ+22] and matching [GO16])." The question is thus posed as an aspiration rather than a conjecture. The best exact semi-streaming algorithms use $n^{3/4+o(1)}$ passes (Liu, Sidford and Zimmer; Assadi, Jambulapati, Jin, Sidford and Tian, arXiv:2011.03495), and Guruswami and Onak prove that $\Omega(\log n/\log\log n)$ passes are needed. The Lean statement treats the random seed as a public random string not charged to the memory bound. arXiv searches (December 2026) found only approximate-matching results. Approximate streaming matching entries on the site: CS-E-STRM-0035, CS-E-STRM-0041, CS-E-STRM-0008; the demand-query question from the same paper is CS-F-CPLX-0254.

## Sources

- [Nearly Optimal Communication and Query Complexity of Bipartite Matching](https://arxiv.org/abs/2208.02526)

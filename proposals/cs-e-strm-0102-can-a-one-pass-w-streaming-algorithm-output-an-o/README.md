# Can a one-pass W-streaming algorithm output an $O(\Delta)$-edge colouring in $\tilde O(n)$ space?

## Question

In the one-pass W-streaming model the edges of a simple $n$-vertex graph of maximum degree $\Delta$ ($\Delta$ known in advance) arrive one at a time in an arbitrary order; the algorithm has limited memory and writes coloured edges to a write-only output stream. Is there a (randomised) algorithm using $\tilde O(n)$ bits of memory that outputs a proper edge colouring with $O(\Delta)$ colours with probability at least $2/3$?

## Known

Chechik, Mukhtar and Zhang ("Streaming Edge Coloring with Subquadratic Palette Size", ICALP 2024, arXiv:2305.07090v2), abstract: "In particular, no progress was made on the question of whether computing an O(Δ)-coloring is possible with roughly O(n) space, which was stated in [Behnezhad et al., 2019] to be an interesting open problem." They give $\tilde O(\Delta^{1.5})$ colours in $\tilde O(n)$ space; Chechik, Chen and Zhang ("Improved Streaming Edge Coloring", ICALP 2025, arXiv:2504.16470) improve this to $\tilde O(\Delta^{4/3+\varepsilon})$ colours deterministically. Behnezhad and Saneian (arXiv:2305.01714) obtain $O(\Delta)$ colours in $\tilde O(n\sqrt\Delta)$ space, and Ghosh and Stoeckl (arXiv:2304.12285) and Ansari et al. study low-memory online and W-streaming edge colouring; Charikar and Liu (SOSA 2021) handle random-order streams. Related vertex-colouring questions on the site: CS-E-STRM-0001, CS-E-STRM-0095. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Streaming Edge Coloring with Subquadratic Palette Size](https://arxiv.org/abs/2305.07090)
- [Improved Streaming Edge Coloring](https://arxiv.org/abs/2504.16470)

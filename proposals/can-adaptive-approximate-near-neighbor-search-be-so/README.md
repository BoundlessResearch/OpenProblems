# Can adaptive approximate near-neighbor search be solved with $O^*(\sqrt{T}\,s)$ oblivious sketch copies instead of $\tilde\Theta(d)$?

## Question

Consider $c$-approximate near-neighbor search on $n$ points in $\mathbb{R}^d$ under $T$ adaptive queries $q_1,\dots,q_T$, where each $q_t$ may depend on the earlier answers and released sets but not directly on the data structure's internal randomness, and every query has at most $s$ approximate near neighbors. An oblivious $(c,r,s)$-reporting structure answers one fixed query (chosen independently of its randomness) correctly with probability at least $9/10$; it gives no guarantee for adaptively chosen queries. A standard way to obtain adaptive correctness is to maintain $k$ independent copies and aggregate their answers. In the model of Theorem 4.5 of Feng, Feng, Li, Song, Woodruff and Zhang (2025), can the number of copies $k$ be as small as $O^{*}(\sqrt{T}\,s)$ (i.e. $C\sqrt{T}\,s\,\mathrm{polylog}(ndT)$), uniformly in the dimension $d$, rather than the $\tilde\Theta(d)$ copies required by the data structures of Cherapanamjeri and Nelson?

## Known

The adaptive-via-copies framework and the $c$-approximate-near-neighbor model are from Y. Feng, Q. Feng, Y. Li, Z. Song, D. P. Woodruff and L. Zhang, "On Differential Privacy for Adaptively Solving Search Problems via Sketching" (arXiv:2506.05503v2, ICML 2025; v2 of 26 Nov 2026). Their Theorem 4.5 (with Corollary 4.6 instantiating it by LSH) builds $M=\tilde O(\sqrt{T}\,s)$ independent copies of an oblivious $(c,r,s)$-reporting structure per radius and answers $T$ adaptive sparse queries, using a differential-privacy-style composition argument so that reused randomness is protected. Remark 4.8 states that their framework "uses oblivious reporting structures, such as LSH" and does not apply to the stronger data structures of their reference [28] (Cherapanamjeri–Nelson), where a query may depend on the data structure itself and $\tilde\Theta(d)$ copies are used; it asks whether "the $\tilde\Theta(d)$ copies of [28] can be reduced to $O^{*}(\sqrt{T}\,s)$" and says this "remains open". arXiv and web searches in December 2026 found no resolution. Related but different site entry: CS-C-PRIV-0129 (differentially private near-neighbor counting). The paper's technique connects adaptive data analysis to differential privacy.

## Sources

- [On Differential Privacy for Adaptively Solving Search Problems via Sketching](https://arxiv.org/abs/2506.05503)

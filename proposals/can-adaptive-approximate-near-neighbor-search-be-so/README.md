# Can adaptive approximate near-neighbor search in the non-oblivious model be solved with $O^*(\sqrt{T}\,s)$ copies instead of $\tilde\Theta(d)$?

## Question

Consider $c$-approximate near-neighbor search on $n$ points in $\mathbb{R}^d$ under $T$ adaptive queries $q_1,\dots,q_T$. In the stronger non-oblivious adaptive data-structure model of Cherapanamjeri and Nelson (reference [28] in Feng et al., arXiv:2506.05503v2), where queries need not satisfy the $s$-sparsity restriction of oblivious reporting structures and may depend on previous outputs of the data structure, existing constructions require $\tilde\Theta(d)$ independent copies. Can the $\tilde\Theta(d)$ copies of Cherapanamjeri and Nelson [28] be reduced to $O^{*}(\sqrt{T}\,s)$ (i.e. $C\sqrt{T}\,s\,\mathrm{polylog}(ndT)$) in that stronger non-oblivious model without the oblivious-reporting / sparsity restriction?

## Known

Shiyuan Feng, Ying Feng, George Z. Li, Zhao Song, David P. Woodruff, and Lichen Zhang, *"On Differential Privacy for Adaptively Solving Search Problems via Sketching"* (arXiv:2506.05503v2, ICML 2025; v2 of 26 Nov 2026), prove (Theorems 1.5 and 1.6 in v2; Theorem 4.5 and Corollary 4.6) that $\tilde O(\sqrt{T}\,s)$ independent copies of an *oblivious* $(c,r,s)$-reporting structure (such as LSH) per scale suffice to answer $T$ adaptive $s$-sparse queries via a differential-privacy composition argument. They explicitly note this gives *"a different trade-off from [28], not an improvement of its space"*, and leave open whether the $\tilde\Theta(d)$ copies of the stronger non-oblivious Cherapanamjeri–Nelson [28] data structure can be reduced to $O^{*}(\sqrt{T}\,s)$ without the sparsity / oblivious-reporting restriction. Related but distinct site entry: CS-C-PRIV-0129 (differentially private near-neighbor counting).

## Sources

- [On Differential Privacy for Adaptively Solving Search Problems via Sketching](https://arxiv.org/abs/2506.05503)

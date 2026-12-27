# Can adversarially robust $(c,r)$-ANN match the optimal LSH exponent $\rho(c)$ with $\tilde O(\sqrt{T})$ copies and worst-case $\tilde O(d n^{\rho(c)})$ query time?

## Question

Consider $(c,r)$-approximate near-neighbor search ($(c,r)$-ANN) on an $n$-point dataset in $\mathbb{R}^d$ under a sequence of $T$ adaptively chosen queries $q_1,\dots,q_T$, where each query may depend on all previous outputs of the data structure. Let $\rho(c)$ be the optimal oblivious locality-sensitive hashing (LSH) exponent (e.g., $\rho(c) = 1/c^2$ for Euclidean distance). Can an adversarially robust $(c,r)$-ANN data structure answer all $T$ adaptive queries correctly with high probability using $\tilde{O}(\sqrt{T})$ (or $o(d)$) LSH copies — i.e., space $\tilde{O}(\sqrt{T}\,n^{1+\rho(c)})$ — and worst-case query time $\tilde{O}(d\,n^{\rho(c)})$, without assuming a sparsity bound $s$ on the number of near neighbors or incurring dependence on the local density ratio $D = |B(q,cr)| / (|B(q,r)| + 1)$?

## Known

Shiyuan Feng, Ying Feng, George Z. Li, Zhao Song, David P. Woodruff, and Lichen Zhang, *"On Differential Privacy for Adaptively Solving Search Problems via Sketching"* (arXiv:2506.05503v2, ICML 2025; v2 of 26 Nov 2026), study adaptive $(c,r)$-ANN via differential-privacy composition in Theorems 1.5 and 1.6 (compared against the $\varepsilon$-net $\tilde{O}(d)$-copy baseline in Table 1), achieving $\tilde{O}(\sqrt{T}\,s)$ copies under an $s$-sparsity assumption on approximate near neighbors. Separately, in Theorem 4.5 and Corollary 4.6 they study **terminal embeddings**, achieving *"a different trade-off from [28], not an improvement of its space"* relative to Cherapanamjeri and Nelson (FOCS 2021, *Terminal Embeddings in Sublinear Time*, arXiv:2110.08691).

In January 2026, Andoni et al. (*"Efficient Algorithms for Adversarially Robust Approximate Nearest Neighbor Search"*, arXiv:2601.00272) established assumption-free adversarially robust $(c,r)$-ANN without $s$-sparsity or $\tilde{\Theta}(d)$ copies, but with two remaining trade-offs:
- **Theorem 1.2 (Fairness)**: $O(n^{1+\rho(c)}\log(nT))$ space ($O(\log(nT))$ LSH tables), with query time $O(d(n^{\rho(c)} + D)\log(nT))$ depending on the local density ratio $D = |B(q,cr)| / (|B(q,r)| + 1)$.
- **Theorems 1.3–1.4 (Bucketing / Concentric Annuli)**: $\tilde{O}(\sqrt{T})$ copies with worst-case sublinear query time, at the cost of strictly larger exponents ($\rho/(2-\rho)$ or $\beta$).

Whether an adversarially robust $(c,r)$-ANN data structure can simultaneously achieve $\tilde{O}(\sqrt{T})$ (or $o(d)$) copies, the optimal LSH exponent $\rho(c)$, and worst-case $\tilde{O}(d\,n^{\rho(c)})$ query time without dependence on $s$ or $D$ remains open. Related but distinct site entry: CS-C-PRIV-0129 (differentially private near-neighbor counting).

## Sources

- [On Differential Privacy for Adaptively Solving Search Problems via Sketching](https://arxiv.org/abs/2506.05503)
- [Efficient Algorithms for Adversarially Robust Approximate Nearest Neighbor Search (Andoni et al., Jan 2026)](https://arxiv.org/abs/2601.00272)
- [Terminal Embeddings in Sublinear Time (Cherapanamjeri–Nelson, FOCS 2021)](https://arxiv.org/abs/2110.08691)

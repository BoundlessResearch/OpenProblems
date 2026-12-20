# Do subset-$\ell_p$ norms for $0<p\le2$, $p\ne1$, admit universal insertion-only streaming in $\tilde O(\mathrm{HHdim})$ space?

## Question

Let $\mathcal S$ be a family of subsets of $[n]$ and $v\in\mathbb N^n$ the frequency vector of an insertion-only stream of length at most $m$. After the stream, a query $S\in\mathcal S$ asks for a $(1\pm\varepsilon)$-approximation of $\|v|_S\|_p=(\sum_{i\in S}v_i^p)^{1/p}$, correct with probability $2/3$. The heavy-hitter dimension $\mathrm{HHdim}(\mathcal S)$ is the largest $k$ such that the incidence matrix of $\mathcal S$ contains a $k\times k$ permutation submatrix. For fixed $p\in(0,2]$, $p\ne1$: is there such a one-pass algorithm with $\mathrm{HHdim}(\mathcal S)\cdot\mathrm{poly}(\log n,\log m,1/\varepsilon)$ bits of space for every $\mathcal S$?

## Known

Braverman, Krauthgamer and Yang (Universal Streaming of Subset Norms, Theory of Computing 18 (2022), arXiv:1812.00241v3) prove that $\tilde\Theta(\mathrm{HHdim}(\mathcal S))$ space is necessary and sufficient for subset-$\ell_0$ and subset-$\ell_1$ norms in insertion-only streams, and for all $p\in(0,\infty)\setminus\{1\}$ in the entry-wise update model. Their concluding remarks state: "In the more general model of insertion-only updates, it is remains open whether subset-lp-norms for p != 0,1 admits uniform streaming with space complexity ~O(HHdim(S)). For example, the major obstacle for subset-l2-norms is ..." (maintaining the distinct $\ell_2$-heavy hitters of every set in the family). The problem continues Nelson's sublinear.info Open Problem 30. The source's range "$p\ne0,1$" is too broad: for $p>2$ the family $\{[n]\}$ has heavy-hitter dimension $1$, yet $(1\pm\varepsilon)$-estimation of the $\ell_p$ norm of an insertion-only stream needs $\Omega(n^{1-2/p})$ space (Bar-Yossef, Jayram, Kumar and Sivakumar; Chakrabarti, Khot and Sun), so this entry asks only about $0<p\le2$, $p\ne1$, where polylogarithmic-space full-norm estimation exists (Indyk). Related entry: CS-E-STRM-0058 (linear sketching for XOR streams). arXiv searches (titles with "subset norms"; abstracts with "heavy-hitter dimension" or "universal streaming") and a web search in December 2026 found no resolution.

## Sources

- [Universal Streaming of Subset Norms](https://arxiv.org/abs/1812.00241)

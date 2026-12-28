# The Cameron–Praeger conjecture: do non-trivial block-transitive 6-(v,k,λ) designs exist?

## Question

A $t$-$(v,k,\lambda)$ design is a set $\mathcal B$ of $k$-subsets (blocks) of a $v$-set such that every $t$-subset lies in exactly $\lambda\ge1$ blocks, and it is block-transitive if its automorphism group is transitive on $\mathcal B$. Is it true that for all $v$, $6<k<v$ and $\lambda\ge1$ there is no block-transitive $6$-$(v,k,\lambda)$ design whose block set $\mathcal B$ is not the complete set of all $k$-subsets?

## Known

Cameron and Praeger (Block-transitive t-designs II, large t, in Finite geometry and combinatorics, Deinze 1992, CUP 1993) conjectured that there are no non-trivial block-transitive 6-designs; Wang, Huang and Liu (arXiv:2611.06081) describe it as "one of the major open problems in permutation group theory and combinatorial design theory", and since block-transitive 5-designs exist it asserts that 5 is the sharp upper bound on t. Cameron and Praeger showed that a block-transitive t-design is point $\lfloor t/2\rfloor$-homogeneous. Huber (J. Combin. Theory Ser. A 117 (2010), arXiv:0904.3239) treated Steiner designs (λ=1) and reduced the possible groups to $\mathrm{P\Gamma L}(2,p^e)$ with $p\in\{2,3\}$ and $e$ an odd prime power. Chen and Liu (Front. Math. China 6 (2011)) proved nonexistence for $k\le100$ with arbitrary index, and Tan, Liu and Chen (Algebra Colloq. 21 (2014)) for $k\le10000$ when the group is almost simple. Wang, Huang, Zhang and Liu (Electron. Res. Arch. 34(4), 2026, 2243-2260, refereed) proved that no block-transitive 6-(v,k,2) design exists when $k$ divides $v$. Wang, Huang and Liu (arXiv:2611.06081v1, submitted 4 Nov 2026, three authors, unrefereed preprint) claim to eliminate Huber's exceptional family and prove their Theorem 1.1, "There is no non-trivial block-transitive Steiner 6-designs", which if correct settles only the case λ=1. Their abstract says this completes the proof for "the important case of non-trivial Steiner 6-designs", and the introduction lists no general-λ result. A December 2026 unrefereed follow-up preprint (*On the Cameron-Praeger Conjecture (II)*, Huang, Liu, et al.) claims additional partial cases ($\lambda = 2$, odd prime powers, and selected affine-type cases), while leaving unrestricted $\lambda$ open. No proof for general $\lambda$ was found in arXiv and web searches in December 2026, so the statement here, which covers every λ≥1, remains open. The Lean statement counts a design as non-trivial when $6<k<v$ and some k-subset is not a block; the complete design is excluded, and the case $k=v$ (one block) is excluded by $k<v$.

## Sources

- [On the Cameron-Praeger conjecture for Steiner 6-designs (Wang, Huang, Liu, 2026 preprint)](https://arxiv.org/abs/2611.06081)
- [On the Cameron-Praeger Conjecture (Huber)](https://arxiv.org/abs/0904.3239)
- [A note on the Cameron-Praeger conjecture (Wang, Huang, Zhang, Liu, Electron. Res. Arch. 2026)](https://doi.org/10.3934/era.2026101)

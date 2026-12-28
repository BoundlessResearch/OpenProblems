# Is every random permutation polynomial-time reducible from a random oracle?

## Question

Work in the setting of resource-bounded (polynomial-time martingale) algorithmic randomness, following Section 4.2 of arXiv:2511.08786. A length-preserving permutation $\pi$ on $\{0,1\}^*$ and an oracle $A\subseteq\{0,1\}^*$ are both said to be $p$-random if no polynomial-time martingale succeeds on them (the paper also considers the analogous $p_2$-random and honest $p$-betting-game-random variants in Corollaries 4.7, 4.9, and 4.12). Say $\pi$ is polynomial-time Turing reducible from $A$, written $\pi\le^{\mathrm P}_{\mathrm T}A$, if there is a polynomial-time oracle Turing machine that, given $x$ and a bit index, computes that output bit of $\pi(x)$ using queries to $A$. In the forward direction, Hitchcock, Sekoni and Shafei show that for every $p$-random language $L$, the set $\Pi_L$ of permutations encoding $L$ does not have $p$-permutation measure $0$ (Corollary 4.12), while every $p$-random $\pi$ yields a $p$-random $L_\pi\le^{\mathrm P}_{\mathrm T}\pi$ (Corollary 4.7). Is the converse true -- is every $p$-random permutation $\pi$ polynomial-time reducible from some $p$-random oracle $A$?

## Known

John M. Hitchcock, Adewale Sekoni and Hadi Shafei ("Random Permutations in Computational Complexity", arXiv:2511.08786; ECCC TR25-175; preliminary version MFCS 2025, LIPIcs.MFCS.2025.58) prove that random oracles are polynomial-time reducible from random permutations (more formally, Corollary 4.12 shows $\Pi_L$ does not have $p$-permutation measure $0$ for every $p$-random $L$, and Corollary 4.7 shows every $p$-random $\pi$ gives a $p$-random $L_\pi\le^{\mathrm P}_{\mathrm T}\pi$), that $\mathrm P^\pi\neq\mathrm{NP}^\pi\cap\mathrm{coNP}^\pi$ for every polynomial-time betting-game random permutation $\pi$, and that $\mathrm{NP}^\pi\cap\mathrm{coNP}^\pi\not\subseteq\mathrm{BQP}^\pi$ for every $p_{\mathrm{2space}}$-random permutation $\pi$ (phrased as "polynomial-space random" in the abstract). They state verbatim that "The converse--whether every random permutation is reducible from a random oracle--remains open." This extends the Book--Lutz--Wagner line (random Martin-Löf / betting-game oracles $A$ give $\mathrm P^A\neq\mathrm{NP}^A$). No arXiv or web search in December 2026 found a resolution of the converse.

## Sources

- [Random Permutations in Computational Complexity](https://arxiv.org/abs/2511.08786)
- [ECCC report TR25-175](https://eccc.weizmann.ac.il/report/2025/175/)

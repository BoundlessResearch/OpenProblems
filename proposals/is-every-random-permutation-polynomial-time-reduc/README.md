# Is every random permutation polynomial-time reducible from a random oracle?

## Question

Work in the setting of resource-bounded (betting-game / polynomial-time martingale) algorithmic randomness. A length-preserving permutation $\pi$ on $\{0,1\}^*$ is random if no polynomial-time permutation betting game wins unbounded capital against it, and an oracle $A\subseteq\{0,1\}^*$ is random if no polynomial-time martingale succeeds on its characteristic sequence. Say $\pi$ is polynomial-time Turing reducible from $A$, written $\pi\le^{\mathrm P}_{\mathrm T}A$, if there is a polynomial-time oracle Turing machine that, given $x$ and a bit index, computes that output bit of $\pi(x)$ using queries to $A$. Hitchcock, Sekoni and Shafei prove the forward direction, that every random oracle is polynomial-time reducible from some random permutation. Is the converse true -- is every random permutation $\pi$ polynomial-time reducible from some random oracle $A$?

## Known

John M. Hitchcock, Adewale Sekoni and Hadi Shafei ("Random Permutations in Computational Complexity", arXiv:2511.08786; ECCC TR25-175; related work at MFCS "2025") prove that random oracles are polynomial-time reducible from random permutations, that $\mathrm P^\pi\neq\mathrm{NP}^\pi\cap\mathrm{coNP}^\pi$ for every polynomial-time betting-game random permutation $\pi$, and that $\mathrm{NP}^\pi\cap\mathrm{coNP}^\pi\not\subseteq\mathrm{BQP}^\pi$ for every polynomial-space random permutation $\pi$. They state verbatim that "The converse--whether every random permutation is reducible from a random oracle--remains open." This extends the Book--Lutz--Wagner line (random Martin-Lof / betting-game oracles $A$ give $\mathrm P^A\neq\mathrm{NP}^A$). No arXiv or web search in December 2026 found a resolution of the converse.

## Sources

- [Random Permutations in Computational Complexity](https://arxiv.org/abs/2511.08786)
- [ECCC report TR25-175](https://eccc.weizmann.ac.il/report/2025/175/)

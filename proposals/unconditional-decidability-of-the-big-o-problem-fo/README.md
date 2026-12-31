# Unconditional Decidability of the Big-O Problem for k-Ambiguous Weighted Automata

## Question

Let $\mathcal{A}$ and $\mathcal{B}$ be weighted automata over the non-negative rational semiring $(\mathbb{Q}_{\ge 0}, +, \times)$ on a common finite alphabet $\Sigma$. The **big-O problem** asks whether there exists a constant $C > 0$ such that $f_{\mathcal{A}}(w) \le C \cdot f_{\mathcal{B}}(w)$ for all words $w \in \Sigma^*$. (By clearing denominators across both automata simultaneously, this is equivalent to the big-O problem over $(\mathbb{N}, +, \times)$.) A weighted automaton is **$k$-ambiguous** if every word $w \in \Sigma^*$ has at most $k$ accepting (nonzero-weight) runs.

**Open Problem (Chistikov, Kiefer, Murawski, and Purser, CONCUR 2020, Section 7, p. 41:16; LMCS 2022):** For every fixed integer $k \ge 2$, is the big-O problem for $k$-ambiguous non-negative weighted automata **unconditionally** decidable (i.e., without relying on Schanuel's conjecture from transcendental number theory)?

## Known

From the source abstract (DOI:10.46298/LMCS-18(1:40)2022):

> "Given two weighted automata, we consider the problem of whether one is big-O of the other, i.e., if the weight of every finite word in the first is not greater than some constant multiple of the weight in the second."


- **General undecidability and tractable cases:** Chistikov, Kiefer, Murawski, and Purser (CONCUR 2020) proved that the big-O problem for general non-negative weighted automata and labelled Markov chains is undecidable, while it is solvable in polynomial time for unambiguous ($1$-ambiguous) automata and is $\mathrm{coNP}$-complete over a unary alphabet ($|\Sigma| = 1$).
- **Conditional decidability via Schanuel's conjecture:** In the journal version (*Logical Methods in Computer Science*, 2022), the authors extended their bounded-language result to show that the big-O problem for finitely ambiguous ($k$-ambiguous) weighted automata is decidable **subject to Schanuel's conjecture**. Unconditional decidability (or a proof of undecidability) remains open through December 2026.
- **Related semirings:** For max-plus automata, Daviaud, Purser, and Tcheng (2025) showed that the big-O problem is unconditionally decidable and $\mathrm{PSPACE}$-complete, contrasting with the number-theoretic barrier in $(\mathbb{Q}_{\ge 0}, +, \times)$.
- **Lean 4 formalization:** Formalized in `SE1136.lean` (`Boundless.Problems.Curated.SE1136.se1136_decidability_big_o_k_ambiguous_wa`) using a total-halting deterministic Turing machine with lossless prefix-free binary encoding of $\mathbb{N}$-weighted automata, verified on AXLE (`lean-4.36.0`).

## Sources

- Dmitry Chistikov, Stefan Kiefer, Andrzej S. Murawski, and David Purser, *The Big-O Problem for Labelled Markov Chains and Weighted Automata*, CONCUR 2020, LIPIcs Vol. 171, Article 41, pp. 41:1–41:19, [`LIPIcs.CONCUR.2020.41`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol171-concur2020/LIPIcs.CONCUR.2020.41/LIPIcs.CONCUR.2020.41.pdf) (Section 7, p. 41:16).
- Dmitry Chistikov, Stefan Kiefer, Andrzej S. Murawski, and David Purser, *The Big-O Problem*, Logical Methods in Computer Science 18(1):40 (2022), [`doi:10.46298/LMCS-18(1:40)2022`](https://doi.org/10.46298/LMCS-18(1:40)2022).

# Near-Linear Time Computation of Small-Width Co-Lex Orders for Arbitrary Nondeterministic Finite Automata

## Question

Cotumaccio and Prezza (SODA 2021) generalized the Burrows–Wheeler Transform (BWT) from strings to arbitrary nondeterministic finite automata (NFAs) by ordering the states $Q$ of an NFA $\mathcal{A} = (Q, E, \Sigma)$ via a **co-lexicographic partial order** $\le$: whenever $u < v$, every string reaching $u$ (and not $v$) is strictly co-lexicographically smaller than every string reaching $v$ (and not $u$). The space and query time of the resulting compressed pattern-matching index are governed by the **width** $p$ of the partial order (the size of its largest antichain).

For arbitrary NFAs, the best known polynomial-time indexable co-lex order is the **coarsest forward-stable (CFS) co-lex order** of Becker et al. (SPIRE 2024), which currently takes quadratic time in the number of transitions $|E|$ to construct.

**Open Problem (Becker, Cotumaccio, Kim, Prezza, and Tosoni, CPM 2025):** Does there exist a near-linear time algorithm—running in $\tilde{O}(|Q| + |E|)$ time—for computing a small-width co-lex order (in particular, the coarsest forward-stable co-lex order or an equivalent small-width co-lex order) for an arbitrary NFA?

## Known

From the source abstract (arXiv:2503.07061):

> "The Burrows-Wheeler transform (BWT) is a string transformation that enhances string indexing and compressibility."


- **Near-linear time for DFAs (Kim et al., CPM 2023; Becker et al., ESA 2023):** For deterministic finite automata (DFAs), a linear-space $O(|Q|)$-word encoding of the maximum co-lex order was first established by Kim et al. (CPM 2023), which subsequently enabled a near-linear time construction algorithm by Becker et al. (ESA 2023).
- **Linear-space encoding for NFAs (Becker et al., CPM 2025):** Becker, Cotumaccio, Kim, Prezza, and Tosoni resolve the linear-space representation bottleneck for arbitrary NFAs by proving that the coarsest forward-stable co-lex order $\le_{\mathrm{FS}}$ can be encoded in $O(|Q|)$ space (with fast comparison queries).
- **Quadratic construction bottleneck:** Despite the new $O(|Q|)$-space representation, the fastest known algorithms to construct the CFS co-lex order for arbitrary NFAs still run in quadratic time in $|E|$, leaving near-linear time construction as the primary open problem preventing scalable BWT-based indexing of large pangenome graphs.

## Sources

- Ruben Becker, Nicola Cotumaccio, Sung-Hwan Kim, Nicola Prezza, and Carlo Tosoni, *"Encoding Co-Lex Orders of Finite-State Automata in Linear Space"*, 36th Annual Symposium on Combinatorial Pattern Matching (CPM 2025), LIPIcs Vol. 331, Article 15, pp. 15:1–15:17 (Abstract & Section 1). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol331-cpm2025/LIPIcs.CPM.2025.15/LIPIcs.CPM.2025.15.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol331-cpm2025/LIPIcs.CPM.2025.15/LIPIcs.CPM.2025.15.pdf)
- Ruben Becker, Nicola Cotumaccio, Sung-Hwan Kim, Nicola Prezza, and Carlo Tosoni, *"Encoding Co-Lex Orders of Finite-State Automata in Linear Space"*, `arXiv:2503.07061v1` [cs.DS], March 10, 2025. [https://arxiv.org/abs/2503.07061](https://arxiv.org/abs/2503.07061)

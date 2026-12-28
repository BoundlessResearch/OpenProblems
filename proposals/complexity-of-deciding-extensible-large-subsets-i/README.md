# Complexity of Deciding Extensible Large Subsets in Strongly Connected DFAs

## Question

For a fixed integer $k \ge 2$, what is the exact computational complexity of the **Extensible Large Subset** problem (Problem 9 of Berlinkov, Ferens, and Szykuła) when restricted to **strongly connected** complete deterministic finite automata?

Formally, given a strongly connected complete DFA $\mathcal{A} = (Q, \Sigma, \delta)$ and a subset of states $S \subseteq Q$ satisfying $|Q \setminus S| \le k$, decide whether $S$ is *extensible*—that is, whether there exists a word $w \in \Sigma^*$ such that $|\delta^{-1}(S, w)| > |S|$. (The bounded-length variant asking for an extending word of length at most $\ell$, given $\ell$ in binary, also remains open on strongly connected DFAs beyond its $\mathrm{NP}$-hardness.)

## Known

- Berlinkov, Ferens, and Szykuła (*Preimage problems for deterministic finite automata*, MFCS 2018 / arXiv:1704.08233v4, Section 4.1, Theorem 19) prove that **Extensible Large Subset** is $\mathrm{PSPACE}$-complete for every fixed $k \ge 2$ even for synchronizing binary DFAs, but note explicitly: *"We show that Problem 9 is PSPACE-complete for all $k \ge 2$, although the question about its complexity remains open for the class of strongly connected automata."*
- Their $\mathrm{PSPACE}$-hardness construction relies critically on introducing a non-strongly-connected sink state, so it does not apply to strongly connected DFAs (Conclusions, Section 8: the complexity on strongly connected DFAs is explicitly marked *"unknown"*).
- By contrast, the **Totally Extensible Large Subset** problem (equivalently, avoiding a small subset of size $\le k$, including $k=1$ where extensible and totally extensible coincide) drops to polynomial time $\mathcal{O}(|\Sigma| n^{\min(r,k)} + n^3)$ even on general DFAs (Theorem 21), and for fixed-size subsets ($|S| \le k$) extensibility is solvable in $\mathcal{O}(|\Sigma| n^2 + n^3)$ time.
- Recent work on strongly connected DFAs (`LIPIcs.MFCS.2025.62` on $\mathrm{NL}$-completeness of synchronization and completeness) and short extending word certificates (`arXiv:2609.21603`, September 2026) has not resolved the complexity of Problem 9 on strongly connected automata.

## Sources

- **Primary source:** Mikhail V. Berlinkov, Robert Ferens, and Marek Szykuła, *Preimage problems for deterministic finite automata*, MFCS 2018 / arXiv:1704.08233v4, Section 4.1 & Section 8 ([arXiv:1704.08233](https://arxiv.org/abs/1704.08233)).
- **Recent context:** Stefan Kiefer and Andrew Ryzhikov, *The Complexity of Reachability Problems in Strongly Connected Finite Automata*, MFCS 2025 ([LIPIcs.MFCS.2025.62](https://doi.org/10.4230/LIPIcs.MFCS.2025.62)); Michele Miccinesi, *Certificates for short extending words in a finite automaton*, September 2026 ([arXiv:2609.21603](https://arxiv.org/abs/2609.21603)).

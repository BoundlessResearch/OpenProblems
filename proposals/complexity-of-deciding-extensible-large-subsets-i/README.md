# Complexity of Deciding Extensible Large Subsets in Strongly Connected DFAs

## Question

For a fixed integer $k \ge 2$, what is the exact computational complexity of the **Extensible Large Subset** problem (Problem 9 of Berlinkov, Ferens, and Szykuła) when restricted to **strongly connected** complete deterministic finite automata?

Formally, given a strongly connected complete DFA $\mathcal{A} = (Q, \Sigma, \delta)$ and a subset of states $S \subseteq Q$ satisfying $|Q \setminus S| \le k$, decide whether $S$ is *extensible*—that is, whether there exists a word $w \in \Sigma^*$ such that $|\delta^{-1}(S, w)| > |S|$. (For the bounded-length variant, Problem 12, asking for an extending word of length at most $\ell$ with $\ell$ given in binary, Table 2 of `arXiv:1704.08233v4` marks the strongly connected case **Open** and the *strongly connected and synchronizing* case $\mathrm{NP}$-complete; Section 6 notes that $\mathrm{NP}$-hardness carries over via the strongly connected synchronizing subcase while the exact complexity for strongly connected DFAs remains unknown.)

## Known

- Berlinkov, Ferens, and Szykuła (*Preimage problems for deterministic finite automata*, MFCS 2018 / *J. Comput. Syst. Sci.* 115:214–234, 2021 / `arXiv:1704.08233v4`, Section 4.1, **Theorem 10**) prove that **Extensible Large Subset** (Problem 9) is $\mathrm{PSPACE}$-complete for every fixed $k \ge 2$ even for synchronizing binary DFAs, but note explicitly: *"We show that Problem 9 is PSPACE-complete for all $k \ge 2$, although the question about its complexity remains open for the class of strongly connected automata."*
- Their $\mathrm{PSPACE}$-hardness construction relies critically on introducing a non-strongly-connected sink state, so it does not apply to strongly connected DFAs (Conclusions, **Section 6**: *"The complexity of the existence of an extending word when the subset is large (Problem 9) and the automaton is strongly connected is unknown."*).
- By contrast, the **Totally Extensible Large Subset** problem (Problem 10—equivalently, avoiding a small subset of size $\le k$, including $k=1$ where extensible and totally extensible coincide) drops to polynomial time $\mathcal{O}(|\Sigma|(n^{\min(r,k)} + n^2) + n^3)$ even on general DFAs (**Theorem 12**, Section 4.1; summarized as $\mathcal{O}(|\Sigma| n^k + n^3)$ in Table 1). For fixed-size small subsets ($|S| \le k$), Section 3.1 (Table 1) solves **Extensible Small Subset** (Problem 5) in $\mathcal{O}(|\Sigma| n^k)$ time (**Proposition 7**) and **Totally Extensible Small Subset** (Problem 6) in $\mathcal{O}(|\Sigma| n^k + n^3)$ time (**Proposition 8**).
- Recent work on strongly connected DFAs (`LIPIcs.MFCS.2025.62` on $\mathrm{NL}$-completeness of synchronization and completeness) and short extending word certificates (`arXiv:2609.21603`, September 2026) has not resolved the complexity of Problem 9 on strongly connected automata.

## Sources

- **Primary source:** Mikhail V. Berlinkov, Robert Ferens, and Marek Szykuła, *Preimage problems for deterministic finite automata*, MFCS 2018 ([LIPIcs.MFCS.2018.32](https://doi.org/10.4230/LIPIcs.MFCS.2018.32)) / *Journal of Computer and System Sciences* 115:214–234 (2021) ([doi:10.1016/j.jcss.2020.08.002](https://doi.org/10.1016/j.jcss.2020.08.002)) / `arXiv:1704.08233v4` (September 2020), Section 3.1, Section 4.1, and Section 6 ([arXiv:1704.08233](https://arxiv.org/abs/1704.08233)).
- **Recent context:** Stefan Kiefer and Andrew Ryzhikov, *The Complexity of Reachability Problems in Strongly Connected Finite Automata*, MFCS 2025 ([LIPIcs.MFCS.2025.62](https://doi.org/10.4230/LIPIcs.MFCS.2025.62)); Michele Miccinesi, *Certificates for short extending words in a finite automaton*, September 2026 ([arXiv:2609.21603](https://arxiv.org/abs/2609.21603)).

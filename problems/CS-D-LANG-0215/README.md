# Polynomial-Time Unrestricted Membership for Fixed-Place k-Petri Net Controlled Grammars

## Question

A *$k$-Petri net controlled grammar* ($k$-PNCG) is a pair $(G, N_k)$ consisting of a context-free grammar $G = (V, \Sigma, S, R)$ and a Petri net $N_k$ extending the context-free Petri net of $G$ by $k$ additional counter places $q_1, \dots, q_k$ (with unit-weight arcs, zero initial and final counter markings, and a hierarchical counter restriction disallowing transitions that produce into $q_i$ while consuming from $q_j$ for $i < j$). A terminal word $w \in \Sigma^*$ belongs to $L(G, N_k)$ in the *unrestricted* mode if there is a valid (non-leftmost) derivation $S \Rightarrow^\pi w$ whose corresponding transition sequence $\gamma^{-1}(\pi)$ fires from the initial marking to the final marking in $N_k$.

**Open Problem (`arXiv:2612.09554v1`, Section 9 Conclusion):** For every fixed number of places $k$, is the unrestricted membership problem for $k$-Petri net controlled grammars without erasing and cyclic rules decidable in polynomial time (uniformly in the grammar and the word), or is it $\mathsf{NP}$-hard already for some fixed $k$?

## Known

From the source abstract (arXiv:2612.09554):

> "Petri net controlled grammars regulate the derivations of a context-free grammar by a Petri net whose transitions are labeled by the rules."


- Membership for $k$-PNCGs is decidable in both the leftmost and unrestricted modes, and both membership problems become $\mathsf{NP}$-complete for grammars without erasing and cyclic rules when $k$ is given as part of the input (Turaev, Sarmin, and Fong, `arXiv:2612.09554v1`, Dec 2026).
- For fixed $k$, Turaev, Sarmin, and Fong proved (Theorem 6.6) that the *leftmost* membership problem is decidable in polynomial time for grammars without erasing and cyclic rules, whereas *unrestricted* membership is only known to be in $\mathsf{NP}$ because interleaved subtrees break the CYK-style table.
- Nishida (2012) gave an algorithm polynomial in $|w|$ when the grammar itself is fixed for a subclass of $k$-PNCGs, leaving open whether unrestricted membership is uniformly polynomial-time in $(G, N_k, w)$ or $\mathsf{NP}$-hard at fixed $k$.

## Sources

- Sherzod Turaev, Nor Haniza Sarmin, and Wan Heng Fong, "Petri Net Controlled Grammars Revisited: Decidability, Complexity, and Pushdown Vector Addition Systems", [arXiv:2612.09554v1](https://arxiv.org/abs/2612.09554), Dec 2026, Definition 2.5, Section 6, and Section 9.

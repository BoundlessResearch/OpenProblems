# Is the $O(\min\{d^{1/3}/\varepsilon^{4/3},\,d^{1/2}/\varepsilon\})$ query complexity for quantum uniformity testing with source-code access optimal?

## Question

In quantum uniformity testing "with the source code" one is given access to a state-preparation (purified-query) oracle $U_p$ for an unknown distribution $p$ over a domain of size $d$, i.e. a unitary and its inverse that prepare $\sum_i \sqrt{p_i}\,|i\rangle|\psi_i\rangle$. A tester must decide, with success probability at least $2/3$, whether $p$ is the uniform distribution $U_d$ or is $\varepsilon$-far from it in total variation distance, using as few queries to $U_p$ and $U_p^\dagger$ as possible. The authors prove an upper bound of $O(\min\{d^{1/3}/\varepsilon^{4/3},\,d^{1/2}/\varepsilon\})$ queries. Is this optimal -- does every quantum tester with source-code access that distinguishes $U_d$ from the $\varepsilon$-far case with probability $\ge 2/3$ require $\Omega(\min\{d^{1/3}/\varepsilon^{4/3},\,d^{1/2}/\varepsilon\})$ queries, for all $d$ and $\varepsilon$ (and, more strongly, even in the quantum-string-oracle model)?

## Known

Clement L. Canonne, Robin Kothari and Ryan O'Donnell ("Uniformity testing when you have the source code", arXiv:2411.04972, TQC "2025") improve the previous best upper bound $O(\min\{d^{1/3}/\varepsilon^{2},\,d^{1/2}/\varepsilon\})$ to $O(\min\{d^{1/3}/\varepsilon^{4/3},\,d^{1/2}/\varepsilon\})$ and state verbatim that they "conjecture is optimal"; the published TQC version frames the matching lower bound as a "(somewhat bold) conjecture that our new upper bound is in fact tight for all $d$ and $\varepsilon$", even in the stronger quantum string-oracle model. Only partial lower bounds are known: $\Omega(1/\varepsilon)$ for constant $d$ and $\Omega(d^{1/3})$ for constant $\varepsilon$. The problem generalises to identity testing. No arXiv or web search in December 2026 found a matching lower bound or a resolution.

## Sources

- [Uniformity testing when you have the source code](https://arxiv.org/abs/2411.04972)
- [LIPIcs TQC 2025 version](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TQC.2025.7)

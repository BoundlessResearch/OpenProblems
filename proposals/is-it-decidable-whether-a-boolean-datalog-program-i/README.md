# Is it decidable whether a Boolean Datalog program is decided by an adaptive left-unbounded homomorphism-existence query algorithm over $\mathbb{B}$?

## Question

An adaptive left-unbounded query algorithm over $\mathbb{B}$ is a binary decision tree whose internal nodes adaptively query, for a chosen finite structure $A$, whether a homomorphism $A\to B$ exists into the input structure $B$, and whose leaves answer yes/no; it must terminate on every finite structure $B$ but has no uniform bound on the number of queries. Given a Boolean Datalog program $P$, is it decidable whether the class of finite relational structures accepted by $P$ is decided by such an algorithm?

## Known

Balder ten Cate, Phokion G. Kolaitis and Arnar Á. Kristjánsson, "Adaptive Query Algorithms for Relational Structures Based on Homomorphism Counts" (MFCS 2025, LIPIcs vol. 345; full version arXiv:2504.16567v3, November 2025), prove (Theorem 5.4) that a class is decided by such an algorithm iff it is clopen in the homomorphism-existence topology on finite structures. For $\mathrm{CSP}(A)$ this property is decidable (Corollary 5.6), and for Datalog-definable classes they give a semantic characterization via upper envelopes (Corollary 5.8) that is not effective. In Section 6 they ask verbatim: "This raises the question of whether there exists such an effective criterion for Datalog definable classes, or whether that problem is undecidable." The Rice-style undecidability of Gaifman–Mairson–Sagiv–Vardi (JACM 1993) does not apply because strong non-triviality fails, so neither decidability nor undecidability is established. No 2025–2026 resolution has appeared.

## Sources

- [Adaptive Query Algorithms for Relational Structures Based on Homomorphism Counts](https://arxiv.org/abs/2504.16567)

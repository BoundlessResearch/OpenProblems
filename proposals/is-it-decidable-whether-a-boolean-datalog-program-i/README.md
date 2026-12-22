# Is it decidable whether a Boolean Datalog program is decided by an adaptive left-unbounded homomorphism-existence query algorithm over $\mathbb{B}$?

## Question

Fix a finite relational signature $\tau$ (or take $\tau$ as part of the input) and consider **non-empty** finite $\tau$-structures $\mathrm{FIN}(\tau)$. Following Definition 3.4 of ten Cate, Kolaitis, and Kristjánsson (`arXiv:2504.16567v3`), an *adaptive left-unbounded query algorithm over $\mathbb{B}$* is a total binary decision tree $G : T \to \mathrm{FIN}(\tau) \cup \{\mathrm{YES}, \mathrm{NO}\}$ (with no computability restriction on $G$) whose internal nodes adaptively query, for a chosen finite structure $A \in \mathrm{FIN}(\tau)$, whether a homomorphism $A \to B$ exists into the input structure $B \in \mathrm{FIN}(\tau)$, terminating on every $B \in \mathrm{FIN}(\tau)$ with no uniform bound on the number of queries.

Given a standard positive Boolean Datalog program $P$ (0-ary goal predicate, no negation, inequalities, constants, or built-ins), is it decidable whether the class of non-empty finite $\tau$-structures accepted by $P$ is decided by some adaptive left-unbounded homomorphism-existence query algorithm over $\mathbb{B}$?

## Known

Balder ten Cate, Phokion G. Kolaitis, and Arnar Á. Kristjánsson ("Adaptive Query Algorithms for Relational Structures Based on Homomorphism Counts", MFCS 2025, LIPIcs Vol. 345, doi:10.4230/LIPIcs.MFCS.2025.34; full version arXiv:2504.16567v3, November 2025, 28 pp.; see also Kristjánsson, MoL-2025-04) prove (**Theorem 5.2**, p. 14) that a class of finite structures is decided by an adaptive left-unbounded query algorithm over $\mathbb{B}$ if and only if it is clopen in the homomorphism-existence topology (with Theorem 5.3 giving the intersection-of-UCQs characterization for homomorphism-closed classes). For $\mathrm{CSP}(A)$ this property is decidable (Corollary 5.6), whereas for Datalog-definable classes their semantic characterization via upper envelopes (numbered **Corollary 28** in the sequential numbering of `arXiv:2504.16567v3` HTML / Corollary 5.8 in section-based numbering) is not effective.

In Section 6 of `arXiv:2504.16567v3`, they state verbatim: *"This raises the question of whether there exists such an effective criterion for Datalog definable classes, or whether that problem is undecidable."* The immediately following sentence reads verbatim: *"Note that the 'Rice-style' general undecidability result for semantic properties of Datalog programs from [11] appears to be of no help here: although admitting an adaptive left unbounded query algorithm over $\mathbb{B}$ is a semantic property of Datalog programs, it fails to satisfy their 'strong non-triviality' requirement."* Here `[11]` is Gaifman, Mairson, Sagiv, and Vardi (*J. ACM* 40(3):683–713, 1993, doi:10.1145/174130.174142), whose Rice-style theorem requires stability, strong non-triviality, and containing boundedness; strong non-triviality fails here. arXiv and web searches conducted in December 2026 found no resolution.

## Sources

- [Adaptive Query Algorithms for Relational Structures Based on Homomorphism Counts (arXiv:2504.16567v3)](https://arxiv.org/abs/2504.16567)
- [MFCS 2025 Proceedings (LIPIcs Vol. 345, doi:10.4230/LIPIcs.MFCS.2025.34)](https://doi.org/10.4230/LIPIcs.MFCS.2025.34)
- [Gaifman, Mairson, Sagiv & Vardi, J. ACM 40(3):683–713, 1993 (doi:10.1145/174130.174142)](https://doi.org/10.1145/174130.174142)

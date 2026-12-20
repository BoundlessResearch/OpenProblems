# Is weak regularity (weak bisimilarity to some finite-state process) decidable for pushdown processes?

## Question

A pushdown process (PDA) has finitely many control states, a finite stack alphabet and finitely many rules $pX\xrightarrow{a}q\alpha$ with $a$ a visible action or the silent action $\tau$; a configuration is a control state with a stack. A configuration is weakly regular if it is weakly bisimilar (every move $\xrightarrow{a}$ matched by $\xRightarrow{a}$, i.e. $\tau^*a\tau^*$, or $\tau^*$ for $a=\tau$) to some state of a finite labelled transition system. Is there an algorithm that, given a PDA and a configuration, decides whether the configuration is weakly regular?

## Known

Srba (Undecidability of Weak Bisimilarity for Pushdown Processes, CONCUR 2002, concluding remarks): "Another interesting problem is decidability of strong/weak regularity for PDA." Srba's Roadmap of Infinite Results lists weak regularity as open for PDA and already for BPA, and records Mayr's EXPTIME lower bound for weak regularity of unnormed BPA (hence of PDA). The strong case was settled positively by Jančar (Deciding semantic finiteness of pushdown processes and first-order grammars w.r.t. bisimulation equivalence, arXiv:1305.0516). Weak bisimilarity between a PDA and a given finite-state process is decidable (Jančar, Kučera and Mayr), so weak regularity is semidecidable; the open part is the complement. Related entries: strong regularity of PA processes (CS-D-VER-0065), weak bisimilarity of normed BPA (CS-D-VER-0011), and polynomial-time regularity of deterministic pushdown automata (CS-D-LANG-0104, language regularity, a different notion). arXiv searches (titles with "weak regularity"; titles with regularity and abstracts with pushdown; abstracts with "weakly regular" or "weak bisimilarity" and pushdown) and web searches in December 2026 found no resolution.

## Sources

- [Undecidability of Weak Bisimilarity for Pushdown Processes](https://homes.cs.aau.dk/~srba/files/S:CONCUR:02.pdf)
- [Roadmap of Infinite Results](https://homes.cs.aau.dk/~srba/roadmap/)
- [Deciding semantic finiteness of pushdown processes and first-order grammars w.r.t. bisimulation equivalence](https://arxiv.org/abs/1305.0516)

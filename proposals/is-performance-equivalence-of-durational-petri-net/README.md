# Is performance equivalence of durational Petri nets decidable under the local-time impatient semantics?

## Question

A durational labelled Petri net has rules $X\xrightarrow{a}Y$ with nonempty multisets $X,Y$ of places and a duration $d\ge1$. A durational marking is a finite multiset of timestamped tokens $t\triangleright p$. Under the local-time impatient semantics a rule fires at time $t$ on a submarking $\bar X$ with $\mathrm{untime}(\bar X)=X$ and $\mathrm{stamps}(\bar X)=\{t\}$ (all consumed tokens carry the same stamp $t$, which need not be the least possible time); it removes $\bar X$, adds the tokens of $Y$ stamped $t+d$, and is labelled $(a,t)$. Two markings are performance equivalent if they are bisimilar in this $(a,t)$-labelled transition system. Is it decidable, given a net and two markings, whether they are performance equivalent?

## Known

Lasota and Poturalski (Undecidability of performance equivalence of Petri nets, arXiv:0910.5819v2) define four durational semantics (local-time or global-time, patient or impatient). Performance equivalence is easily undecidable for the two patient variants, and they prove undecidability for global-time impatient semantics by refining Jančar's reduction from counter machines. They write: \"Under the impatient local-time semantics, the question is still open.\" In the conclusion they conjecture decidability: \"Verifying this conjecture is the main open problem left.\" They also prove a partial decomposition property for this semantics. For communication-free nets (BPP), performance equivalence is polynomial (Bérard, Labroue and Schnoebelen; Lasota), while strong bisimilarity is PSPACE-complete. Searches of arXiv (performance equivalence with Petri; durational; impatient with Petri; author Lasota) and a web search in December 2026 found no later work on the question. Related site entries: CS-D-VER-0018 (weak bisimilarity of BPP) and CS-D-VER-0033 (bisimilarity for causal nets), which are different questions.

## Sources

- [Undecidability of performance equivalence of Petri nets](https://arxiv.org/abs/0910.5819)

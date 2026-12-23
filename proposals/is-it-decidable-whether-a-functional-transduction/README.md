# Is it decidable whether a functional transduction defined by a deterministic pushdown transducer is bounded memory (sequential)?

## Question

A deterministic pushdown transducer (DPDT) is a deterministic pushdown automaton accepting by final state whose transitions (reading or $\varepsilon$) also emit output words; it defines the relation $u\mapsto v$ for accepting runs on $u$ emitting $v$. A functional transduction $f:\Sigma^*\rightharpoonup\Delta^*$ is bounded memory (BM) if some deterministic Turing transducer with a one-way read-only input tape and a one-way write-only output tape computes $f$ (accepting exactly on $\mathrm{Dom}(f)$) using work space bounded by a constant $K$; equivalently, $f$ is the partial function of a sequential (subsequential) finite-state transducer. Is there an algorithm that, given a DPDT whose transduction is functional, decides whether its transduction is BM?

## Known

Filiot, Gauwin, Reynier and Servais (Streamability of nested word transductions, LMCS 15(2):1, 2019, arXiv:1707.00527; conference version FSTTCS 2011) define BM (Def. 2.1), show that for functional finite-state transducers BM coincides with sequentializability and the twinning property and is decidable in PTime (Prop. 2.4, via Choffrut, Weber–Klemm, Béal et al.), and prove BM decidable in coNP for visibly pushdown transducers. For pushdown transducers: "Proposition 2.5. It is undecidable whether a functional transduction defined by a (non-deterministic) pushdown transducer is BM", by reduction from regularity of context-free languages, and "It is open whether it holds too for deterministic pushdown transducers. The same reduction cannot be applied since testing the regularity of the language defined by a deterministic pushdown automaton is decidable [Ste67]" (Stearns 1967). Related site entries on streaming transducers: CS-D-LANG-0109, CS-D-LANG-0118 and CS-D-LANG-0127 (none is about pushdown transducers). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Streamability of nested word transductions](https://arxiv.org/abs/1707.00527)

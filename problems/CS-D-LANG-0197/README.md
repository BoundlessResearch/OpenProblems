# Decidability of Look-Ahead Removal for Non-Uniform-Copying Deterministic Top-Down Tree Transducers

## Question

A deterministic top-down tree transducer with regular look-ahead ($\mathrm{DTOP}^R$) extends a standard deterministic top-down tree transducer ($\mathrm{DTOP}$) with a bottom-up deterministic finite tree automaton whose states on child subtrees guide rule selection and domain acceptance. Unlike *uniform-copying* transducers—where every copy of an input subtree variable $x_j$ in a right-hand side is translated by the same state—a general *non-uniform-copying* $\mathrm{DTOP}^R$ allows multiple distinct states to process different copies of the same subtree $x_j$.

**Open Problem (`arXiv:2503.21329v1`, Section 6):** Is it decidable whether an arbitrary (possibly non-uniform-copying) deterministic top-down tree transducer with regular look-ahead admits an equivalent deterministic top-down tree transducer without look-ahead?

## Known

- Maneth and Seidl (`arXiv:2503.21329v1`, extending ICALP 2020) proved that look-ahead removal—and separately inspection removal—is decidable for *linear* and *uniform-copying* deterministic top-down tree transducers via polynomial-time earliest normal forms and abstract interpretation of inspection needs.
- As a corollary, it is decidable whether a given deterministic bottom-up tree transducer is definable by a linear or uniform-copying $\mathrm{DTOP}$ without look-ahead, because bottom-up deterministic translations admit uniform-copying $\mathrm{DTOP}^R$ realizations.
- However, arbitrary $\mathrm{DTOP}$ translations are strictly richer than uniform-copying ones: Maneth and Seidl exhibit a $\mathrm{DTOP}^R$-definable translation realizable by a non-uniform-copying $\mathrm{DTOP}$ without look-ahead that has no equivalent uniform-copying $\mathrm{DTOP}$, leaving decidability of look-ahead removal for general (non-uniform-copying) $\mathrm{DTOP}^R$ open.

In the primary source ([arXiv:2503.21329](https://arxiv.org/abs/2503.21329)), the authors state verbatim: "Look-ahead removal has been known to be a notoriously difficult problem."

## Sources

- Sebastian Maneth and Helmut Seidl, "When is a Bottom-Up Deterministic Tree Translation Top-Down Deterministic?", [arXiv:2503.21329v1](https://arxiv.org/abs/2503.21329), Mar 2025, Section 2 and Section 6 (Conclusion).

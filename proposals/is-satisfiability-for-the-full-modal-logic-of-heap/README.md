# Is satisfiability for the full modal logic of heaps (with magic wand) decidable?

## Question

Formulas of MLH are built from the truth constants by Boolean connectives, the modality $\Diamond$ (follow the heap edge from the current location), its converse $\Diamond^{-1}$, the inequality modality $\langle\neq\rangle$ (move to any other location), the reflexive-transitive closure modality $\Diamond^*$, separating conjunction $*$ (split the heap into two disjoint subheaps) and the magic wand $-\!*$ (every disjoint extension satisfying the left side yields a union satisfying the right side). Models are finite partial functions $h:\mathbb N\to_{\mathrm{fin}}\mathbb N$ with a current location. Is it decidable whether a given MLH formula is satisfiable?

## Known

MLH was introduced by Demri and Deters, "Two-Variable Separation Logic and Its Inner Circle", ACM Transactions on Computational Logic 16(2), 2015 (DOI 10.1145/2724711); the HAL copy of that paper could not be read for this record (bot challenge), so the description follows the same group's AiML 2018 paper. Demri and Fervari, "On the Complexity of Modal Separation Logics" (Advances in Modal Logic 12, "2018"), Section 6, quoted verbatim: "it is known that the modal logic for heaps MLH restricted to * is decidable [21], but it is open whether the addition of -* leads to undecidability"; Conclusion: "The decidability status of MSLf and MLH [21] is also open." The same paper describes MLH as sharing the frames of MSL (domain $\mathbb N$, finite functional accessibility relation), with truth constants as atomic formulas and with the converse and reflexive transitive closure modalities, and shows that MSL is undecidable, so MLH augmented with propositional variables is undecidable; the open case is the variable-free logic. Later work on modal separation logics (Bednarczyk, Demri, Fervari, Mansutti, arXiv:2007.08598) does not settle MLH. arXiv queries ("modal separation logic", ti:"modal separation", "modal logic of heaps") and a web search in December 2026 found no resolution.

## Sources

- [On the Complexity of Modal Separation Logics (Demri, Fervari, AiML 2018)](http://www.aiml.net/volumes/volume12/Demri-Fervari.pdf)
- [Two-Variable Separation Logic and Its Inner Circle (Demri, Deters, ACM TOCL 2015)](https://doi.org/10.1145/2724711)

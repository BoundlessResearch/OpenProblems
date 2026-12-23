# Is equivalence decidable for deterministic attributed tree transducers?

## Question

A deterministic attributed tree transducer (DATT) over ranked input alphabet $\Sigma$ and ranked output alphabet $\Delta$ has finite sets $S$ of synthesized and $I$ of inherited attributes, an initial attribute $a_0\in S$, and exactly one rule $a(\pi)\to\zeta$ for each $\sigma\in\Sigma^{(k)}$ and $a\in S$, one rule $b(\pi j)\to\zeta$ for each $\sigma\in\Sigma^{(k)}$, $b\in I$ and $1\le j\le k$, and one root rule for each $b\in I$; right-hand sides are trees over $\Delta$ whose leaves may be $a'(\pi j)$ ($a'\in S$) and $b'(\pi)$ ($b'\in I$), respectively $a'(\varepsilon)$ in root rules. The DATT is non-circular if on every input tree every attribute instance has a value; its translation maps an input tree $t$ to the value of $a_0$ at the root of $t$. Is there an algorithm that, given two non-circular DATTs over the same alphabets, decides whether they compute the same translation?

## Known

Hashimoto and Maneth (Characterizing Attributed Tree Translations in Terms of Macro Tree Transducers, arXiv:2209.07090v1), Section 1: "The equivalence problem of ATTs is a long standing open problem; for some subclasses of ATTs with regular look-around, e.g., MSO-definable tree-to-tree translations, equivalence is decidable [8, 15]." Maneth and Vu (Attributed Tree Transducers for Partial Functions, arXiv:2406.06141v2) again call equivalence of deterministic ATTs a long-standing open problem. Non-circularity itself is decidable (Knuth's circularity test). A December 2026 arXiv search (title query "attributed tree transducers", abstract queries on ATTs and equivalence, title query on tree transducers and equivalence) and a web search found no resolution. Related site entries, both stronger: CS-D-LANG-0106 asks whether functionality of nondeterministic ATTs is decidable; Maneth and Vu note that a positive answer would make DATT equivalence decidable (non-circular DATTs are total, so two of them are equivalent iff their nondeterministic union is functional). CS-H-NLP-0002 asks whether equivalence of deterministic macro tree transducers is decidable; every DATT translation is a deterministic MTT translation (Fülöp and Vogler's construction; MTTs are strictly more powerful, see Hashimoto and Maneth), so a positive answer there would also settle this problem, while undecidability for DATTs would refute both. This entry is kept separately because the sources single out DATT equivalence itself.

## Sources

- [Characterizing Attributed Tree Translations in Terms of Macro Tree Transducers](https://arxiv.org/abs/2209.07090)
- [Attributed Tree Transducers for Partial Functions](https://arxiv.org/abs/2406.06141)

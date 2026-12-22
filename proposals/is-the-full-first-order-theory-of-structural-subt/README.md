# Is the full first-order theory of structural subtyping over regular trees decidable?

## Question

Fix the signature $\{\mathsf{int}, \mathsf{real}, \times, \to\}$ with base order $\mathsf{int} < \mathsf{real}$. Types are regular trees over this signature (possibly infinite trees with finitely many distinct subtrees). Structural subtyping $s \le t$ holds iff $s$ and $t$ have the same shape and at every leaf the base constants satisfy $\mathsf{int} \le \mathsf{real}$ in covariant positions and the reverse in contravariant positions ($\times$ is covariant in both arguments, $\to$ is contravariant in its domain and covariant in its range). Is the set of first-order sentences over $\le$, $=$, the constants, and the constructors that are true in this structure (quantifiers ranging over regular trees) decidable?

## Known

Timm Priesnitz (*Subtype Satisfiability and Entailment*, doctoral thesis, Saarland University, 2004, Sec. 1.4.3, p. 30, Table 1.4) writes verbatim: *"The decidability of the full first-order theory of structural subtyping over regular trees is still open."* The thesis tabulates the known cases: over finite trees, the structural theory is decidable by Kuncak and Rinard, while the first-order theory of non-structural subtyping (with $\bot, \top$) is undecidable over finite, regular, and infinite trees (Su, Aiken, Niehren, Priesnitz, and Treinen, POPL 2002 / *ACM TOPLAS* 2006, via Post's correspondence problem); the structural regular-tree case remains open, with at least a non-elementary lower bound.

Viktor Kuncak and Martin Rinard (*"Structural Subtyping of Non-Recursive Types is Decidable"*, LICS 2003, Corollary 5; extended version *"On the Theory of Structural Subtyping"*, MIT CSAIL Technical Report 879 / `arXiv:cs/0408015`, 2004, 51 pp.) prove decidability of the first-order theory for non-recursive (finite) types via term powers and the Feferman–Vaught theorem; their result covers **any decidable relational base structure** containing a binary relation $\le$ (in particular, any finite set of primitive types with an arbitrary binary relation $\le$, not only lattices), but does not cover recursive (regular) trees. Here the question fixes the signature to $\{\mathsf{int} < \mathsf{real}, \times, \to\}$, matching Priesnitz's Table 1.4.

Searches in December 2026 found no resolution of the full first-order theory over regular trees. Related site entries: non-structural subtype entailment (`CS-D-SWE-0006`, currently `claimed`) and nominal subtyping with variance (`CS-D-LANG-0016`), which are different questions.

## Sources

- [Priesnitz, Subtype Satisfiability and Entailment (Saarland University PhD Thesis, 2004)](https://d-nb.info/986396834/34)
- [Kuncak & Rinard, On the Theory of Structural Subtyping (extended version of LICS 2003, arXiv:cs/0408015)](https://arxiv.org/abs/cs/0408015)

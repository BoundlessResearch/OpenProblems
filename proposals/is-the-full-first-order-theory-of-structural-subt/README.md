# Is the full first-order theory of structural subtyping over regular trees decidable?

## Question

Fix the signature $\{\mathsf{int},\mathsf{real},\times,\to\}$ with base order $\mathsf{int}<\mathsf{real}$. Types are regular trees over this signature (possibly infinite trees with finitely many distinct subtrees). Structural subtyping $s\le t$ holds iff $s$ and $t$ have the same shape and at every leaf the base constants satisfy $\mathsf{int}\le\mathsf{real}$ in covariant positions and the reverse in contravariant positions ($\times$ is covariant in both arguments, $\to$ is contravariant in its domain and covariant in its range). Is the set of first-order sentences over $\le$, $=$, the constants and the constructors that are true in this structure (quantifiers ranging over regular trees) decidable?

## Known

Priesnitz (Subtype Satisfiability and Entailment, doctoral thesis, Saarland University, 2004, Sec. 1.4.3): "The decidability of the full first-order theory of structural subtyping over regular trees is still open." The thesis tabulates the known cases: over finite trees the structural theory (signature $\{\mathsf{int},\mathsf{real},\times,\to,\dots\}$) is decidable by Kuncak and Rinard, while the first-order theory of non-structural subtyping (with $\bot,\top$) is undecidable over finite, regular and infinite trees (Su, Aiken, Niehren, Priesnitz and Treinen, POPL 2002, via Post's correspondence problem); the structural regular-tree case is open, with at least a non-elementary lower bound. Kuncak and Rinard (On the Theory of Structural Subtyping, LICS 2003, arXiv:cs/0408015) prove decidability for non-recursive types via term powers and Feferman–Vaught; their result does not cover recursive types. Caveat: the record fixes the signature to $\{\mathsf{int}<\mathsf{real},\times,\to\}$, the setting of the thesis table; Kuncak and Rinard work with general base lattices. Searches in December 2026 found no resolution. Related site entries: non-structural subtype entailment (CS-D-SWE-0006) and nominal subtyping with variance (CS-D-LANG-0016), which are different questions.

## Sources

- [Subtype Satisfiability and Entailment](https://d-nb.info/986396834/34)
- [On the Theory of Structural Subtyping](https://arxiv.org/abs/cs/0408015)

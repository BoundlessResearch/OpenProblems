# Saks–Wigderson conjecture for read-once formulas: does every read-once formula on $n$ variables need $\Omega(n^{0.7537\ldots})$ expected queries?

## Question

A read-once formula is a Boolean formula over AND, OR and NOT in which each of the $n$ variables occurs exactly once. Let $R_0(f)$ be the zero-error (Las Vegas) randomized decision tree complexity, the minimum over distributions on decision trees computing $f$ of the worst-case expected number of queries. Is there $c>0$ such that $R_0(f)\ge c\,n^{\alpha}$, $\alpha=\log_2((1+\sqrt{33})/4)\approx0.7537$, for every read-once formula $f$ on $n$ variables?

## Known

Saks and Wigderson (FOCS 1986) proved $R_0=\Theta(n^{\alpha})$ for the complete binary NAND tree and conjectured $R_0(f)=\Omega(D(f)^{\alpha})$ for all $f$; for read-once formulas $D(f)=n$. The general conjecture was disproved by Ambainis, Balodis, Belovs, Lee, Santha and Smotrovs (2016), but the read-once case is open. Heiman and Wigderson proved $R_0(f)=\Omega(n^{0.51})$ for read-once formulas, and Amano (SODA 2011) improved this. Göös and Jayram (A Composition Theorem for Conical Juntas, CCC 2016, Section 2.2) write: "For query complexity, Amano [1] has come close to settling this question, known as the Saks–Wigderson conjecture [28] for the class of read-once formulas (a more general version of the conjecture was recently disproved [4])." Leonardos (Lower bounds for uniform read-once threshold formulae in the randomized decision tree model, arXiv:2203.17168, 2023 version) still cites only partial results. Related entries: $D(f)=O(R(f)^2)$ (CS-F-CPLX-0196) and computability of the composition limit (CS-F-CPLX-0291). arXiv searches (titles with read-once and randomized decision tree or query complexity; abstracts with Saks, Wigderson and read-once) and a web search in December 2026 found no resolution.

## Sources

- [A Composition Theorem for Conical Juntas](https://drops.dagstuhl.de/storage/00lipics/lipics-vol050-ccc2016/LIPIcs.CCC.2016.5/LIPIcs.CCC.2016.5.pdf)
- [Lower bounds for uniform read-once threshold formulae in the randomized decision tree model](https://arxiv.org/abs/2203.17168)

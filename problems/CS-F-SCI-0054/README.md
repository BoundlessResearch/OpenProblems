# Does the cryo-EM projected-MRA symbolic matrix $M_{\mathrm{pMRA}}$ have full column rank for every $d=2^k$, $k\ge3$?

## Question

In projected multireference alignment, a signal $x\in\mathbb R^{2d}$ (orthogonal to the alternating vector $(1,-1,\dots,1,-1)$) is to be recovered from projected third moments. Weicht and Wein reduce identifiability to the full column rank of a symbolic matrix $M_{\mathrm{pMRA}}(\hat x)$ whose entries are polynomials in the $d$ real and $d-1$ imaginary Fourier components of $x$. For every dyadic dimension $d=2^k$ with $k\ge3$, does $M_{\mathrm{pMRA}}$ have full column rank as a symbolic matrix (equivalently, is there a real evaluation point at which it has rank $2d-1$)?

## Known

Weicht and Wein (Beyond Frequency Marching: Orbit Recovery in Dihedral and Projected Multireference Alignment, arXiv:2606.11701v1, 10 Jun 2026, cs.DS), Theorem 1.3, give the first polynomial-time orbit-recovery algorithm for generic signals in dihedral and projected MRA, conditional on a conjecture about the rank of this symbolic matrix of polynomials; the conjecture can be checked by computer for any fixed size and is verified for $d=4,8,16$, but the general case for $d=2^k$, $k\ge3$, is open. A symbolic matrix of polynomials has full column rank iff some maximal minor is a nonzero polynomial, iff it is nonzero at some real evaluation point. arXiv searches in December 2026 found no resolution. CAVEAT (reviewer-check): confirm that the formalised `pMRAMatrix` reproduces the row/column indexing of the paper's equation (51).

In the primary source ([arXiv:2606.11701](https://arxiv.org/abs/2606.11701)), the authors state verbatim: "The algorithm's success for generic signals is proven, conditional on a conjecture about the rank of a certain symbolic matrix of polynomials."

## Sources

- [Beyond Frequency Marching: Orbit Recovery in Dihedral and Projected Multireference Alignment](https://arxiv.org/abs/2606.11701)

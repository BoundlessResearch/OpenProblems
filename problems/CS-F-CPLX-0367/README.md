# Is $\mathsf{UEOPL}=\mathsf{EOPL}$?

## Question

EndOfPotentialLine (Fearnley, Gordon, Mehta and Savani): given Boolean circuits $S,P:\{0,1\}^n\to\{0,1\}^n$ with $P(0^n)=0^n\ne S(0^n)$ and $V:\{0,1\}^n\to\{0,\dots,2^m-1\}$ with $V(0^n)=0$, find (R1) $x$ with $S(P(x))\ne x\ne0^n$ or $P(S(x))\ne x$, or (R2) $x$ with $x\ne S(x)$, $P(S(x))=x$ and $V(S(x))\le V(x)$. UniqueEOPL has the same input and asks for (U1) $x$ with $P(S(x))\ne x$, or a violation of uniqueness of the line: (UV1) as R2, (UV2) $x$ with $S(P(x))\ne x\ne0^n$, or (UV3) $x\ne y$ with $x\ne S(x)$, $y\ne S(y)$ and $V(x)=V(y)$ or $V(x)<V(y)<V(S(x))$. EOPL and UEOPL are the classes of total search problems polynomial-time reducible to these problems. Is $\mathsf{UEOPL}=\mathsf{EOPL}$, i.e. does EndOfPotentialLine reduce to UniqueEOPL by polynomial-time search reductions?

## Known

Fearnley, Gordon, Mehta and Savani (Unique End of Potential Line, arXiv:1811.03841; JCSS 2020) defined both problems (Defs. 9 and 12) and showed $\mathsf{UEOPL}\subseteq\mathsf{EOPL}\subseteq\mathsf{CLS}$; P-LCP, USO and piecewise-linear contraction lie in UEOPL. Göös, Hollender, Jain, Maystre, Pires, Robere and Tao (Further Collapses in TFNP, CCC 2022, arXiv:2202.07761) proved $\mathsf{EOPL}=\mathsf{PPAD}\cap\mathsf{PLS}$ $(=\mathsf{CLS})$ and wrote in Sec. 6: "it remains open whether UEOPL ?= EOPL". The black-box version is settled: the same authors (Separations in Proof Complexity and TFNP, arXiv:2205.02168, May 2022) proved $\mathsf{EOPL}\not\subseteq\mathsf{UEOPL}$ relative to an oracle, and Fleming, Göös, Guan, Korten, Mitropolsky, Pitassi, Riazanov, Sokolov, Yang and Yuan (TFNP in the Random Oracle Model, arXiv:2611.05308, Nov 2026) later showed that EOPL is hard in the random-oracle model while UEOPL is solvable there with polynomially many queries, a random-oracle separation. Only the white-box (unrelativised) question is open. If $\mathsf{P}=\mathsf{NP}$ then every total NP search problem is polynomial-time solvable and the two classes coincide, so an unconditional separation would imply $\mathsf{P}\ne\mathsf{NP}$. Related site entry: CS-F-CPLX-0259 (a complete problem for TFNP). arXiv and web searches in December 2026 found no white-box resolution.

## Sources

- [Further Collapses in TFNP](https://arxiv.org/abs/2202.07761)
- [Unique End of Potential Line](https://arxiv.org/abs/1811.03841)
- [Separations in Proof Complexity and TFNP](https://arxiv.org/abs/2205.02168)
- [TFNP in the Random Oracle Model](https://arxiv.org/abs/2611.05308)

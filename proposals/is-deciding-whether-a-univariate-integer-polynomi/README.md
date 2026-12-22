# Is deciding whether a univariate integer polynomial given by a straight-line program has a real root $\exists\mathbb R$-complete?

## Question

A straight-line program computes a polynomial $f\in\mathbb Z[x]$ from $1$ and $x$ by a sequence of gates $a_k=a_i\circ a_j$ with $i,j<k$ and $\circ\in\{+,-,\cdot\}$. Given such a program, does $f$ have a real root? Is this problem $\exists\mathbb R$-hard under polynomial-time many-one reductions, so that (being in $\exists\mathbb R$) it is $\exists\mathbb R$-complete?

## Known

Schaefer, Cardinal and Miltzow (The Existential Theory of the Reals as a Complexity Class: A Compendium, arXiv:2407.18006, problem (A-Open1) Feasibility of Univariate Polynomial) define $\exists\mathbb R$ as the closure of ETR under polynomial-time many-one reductions and write that the problem is "Known to be NP-hard (for a history of proofs, see Perrucci, Sabia [PS07]), and in ∃R. Is it ∃R-complete?" Under (A1) Feasibility they note that deciding whether a family of integer polynomials has a common real zero is $\exists\mathbb R$-complete even for a single polynomial of degree $4$, is polynomial for a fixed number of variables, and ask: "Does the problem remain ∃R-complete for n = 1 and k = 1 if the polynomial is represented by a straight-line program?" Membership in $\exists\mathbb R$ follows by introducing one real variable per gate. The compendium remarks that the known NP-hardness proofs are intricate and that it is not known whether the problem lies in NP; the rational-root version in an interval is decidable. Related site entries on straight-line programs: the Shub–Smale τ-conjecture (CS-F-ALGC-0006), and PosSLP in the polynomial hierarchy (CS-F-ALGC-0030) and NP-hardness of PosSLP (CS-F-ALGC-0048). arXiv and web searches in December 2026 found only the NP-hardness results.

## Sources

- [The Existential Theory of the Reals as a Complexity Class: A Compendium](https://arxiv.org/abs/2407.18006)

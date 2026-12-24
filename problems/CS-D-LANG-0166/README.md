# Can nominal unification be decided in linear time?

## Question

Nominal terms are built from atoms $a$, suspensions $\pi\cdot X$ of unknowns $X$ under finite atom permutations $\pi$ (lists of swappings), abstractions $a.t$ and function symbols applied to tuples of terms. Freshness $\nabla\vdash a\#t$ and $\alpha$-equivalence $\nabla\vdash t\approx t'$ under a freshness environment $\nabla$ are defined by the rules of Urban, Pitts and Gabbay. A nominal unification problem is a finite set of equations $t\approx_? t'$ and freshness constraints $a\#_? t$; a solution is a pair $(\nabla,\sigma)$ of a freshness environment and a (capturing) substitution with $\nabla\vdash\sigma(t)\approx\sigma(t')$ and $\nabla\vdash a\#\sigma(t)$ for all constraints. Can the solvability of a nominal unification problem of size $n$ be decided in $O(n)$ time on a word RAM with $\Theta(\log n)$-bit words?

## Known

Urban, Pitts, and Gabbay ("Nominal Unification", *Theoretical Computer Science* **323** (2004), 473–497, `10.1016/j.tcs.2004.06.016`; preliminary version CSL 2003) give a terminating rule-based algorithm computing most general solutions and note in §5.1 (*A note on complexity*): *"it remains to be investigated whether the swapping and freshness computations that we have added to ordinary, first-order unification result in greater than linear-time complexity."* First-order unification is linear (Paterson–Wegman; Martelli–Montanari).

Levy and Villaret ("Nominal Unification from a Higher-Order Perspective", `arXiv:1005.3731`, *ACM TOCL* 13(2), 2012) reduce nominal unification to higher-order pattern unification, which *"proves that nominal unification can be decided in quadratic deterministic time"*; direct quadratic algorithms were also given by Levy and Villaret (RTA 2010, `10.4230/LIPIcs.RTA.2010.209`) and Calvès (2010 PhD thesis, King's College London, following the polynomial algorithm of Calvès and Fernández, *TCS* 403(2–3):285–306, 2008); Calvès (RTA 2013, `10.4230/LIPIcs.RTA.2013.143`) later unified both approaches via modalities. As Ma and Friedman note in §6.3 of *A New Higher-order Unification Algorithm for $\lambda$Kanren* (2021), *"Yet $O(n^2)$ is the state-of-the-art."* The statement here is the decision version; a linear-time algorithm computing most general solutions would imply it. arXiv and web searches in December 2026 found no linear-time algorithm and no superlinear lower bound. Related site entry: `CS-D-LANG-0053` (decidability of algebraic intersection type unification), a different unification problem.

## Sources

- [Nominal Unification (TCS 323, 2004)](https://gabbay.org.uk/papers/nomu-jv.html)
- [Nominal Unification (DOI 10.1016/j.tcs.2004.06.016)](https://doi.org/10.1016/j.tcs.2004.06.016)
- [Nominal Unification from a Higher-Order Perspective (arXiv:1005.3731)](https://arxiv.org/abs/1005.3731)
- [An Efficient Nominal Unification Algorithm (RTA 2010)](https://doi.org/10.4230/LIPIcs.RTA.2010.209)
- [Unifying Nominal Unification (RTA 2013)](https://doi.org/10.4230/LIPIcs.RTA.2013.143)
- [A New Higher-order Unification Algorithm for λKanren (miniKanren 2021)](https://minikanren.org/workshop/2021/minikanren-2021-final8.pdf)

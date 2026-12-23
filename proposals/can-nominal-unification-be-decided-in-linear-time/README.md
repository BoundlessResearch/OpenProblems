# Can nominal unification be decided in linear time?

## Question

Nominal terms are built from atoms $a$, suspensions $\pi\cdot X$ of unknowns $X$ under finite atom permutations $\pi$ (lists of swappings), abstractions $a.t$ and function symbols applied to tuples of terms. Freshness $\nabla\vdash a\#t$ and $\alpha$-equivalence $\nabla\vdash t\approx t'$ under a freshness environment $\nabla$ are defined by the rules of Urban, Pitts and Gabbay. A nominal unification problem is a finite set of equations $t\approx_? t'$ and freshness constraints $a\#_? t$; a solution is a pair $(\nabla,\sigma)$ of a freshness environment and a (capturing) substitution with $\nabla\vdash\sigma(t)\approx\sigma(t')$ and $\nabla\vdash a\#\sigma(t)$ for all constraints. Can the solvability of a nominal unification problem of size $n$ be decided in $O(n)$ time on a word RAM with $\Theta(\log n)$-bit words?

## Known

Urban, Pitts and Gabbay (Nominal Unification, Theoretical Computer Science 323, 2004; CSL 2003) give a terminating rule-based algorithm computing most general solutions and conclude: "it remains to be investigated whether the swapping and freshness computations that we have added to ordinary, first-order unification result in greater than linear-time complexity." First-order unification is linear (Paterson–Wegman; Martelli–Montanari). Levy and Villaret (Nominal Unification from a Higher-Order Perspective, arXiv:1005.3731, ACM TOCL 13(2), 2012) reduce nominal unification to higher-order pattern unification, which "proves that nominal unification can be decided in quadratic deterministic time"; Levy and Villaret (RTA 2010) and Calvès and Fernández also give direct quadratic algorithms inspired by Paterson–Wegman. A 2018 preprint by Ma, Siek, Christiansen and Friedman reports $O(n\log n\,\alpha(n))$ time, which is not linear. The statement here is the decision version; a linear-time algorithm computing most general solutions would imply it. arXiv searches (ti:"nominal unification"; nominal unification with linear or quadratic) and a web search in December 2026 found no linear-time algorithm and no superlinear lower bound. Related site entry: CS-D-LANG-0053 (decidability of algebraic intersection type unification), a different unification problem.

## Sources

- [Nominal Unification](https://gabbay.org.uk/papers/nomu.html)
- [Nominal Unification from a Higher-Order Perspective](https://arxiv.org/abs/1005.3731)

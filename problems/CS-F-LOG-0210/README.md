# Van Benthem–Rosen Characterization of UNFO under UN-Bisimulation on Finite Structures

## Question

Let $\mathrm{UNFO}$ be the unary-negation fragment of first-order logic over finite relational signatures $\tau$, defined by the grammar
$$
\varphi ::= R(\bar{x}) \mid x = y \mid \varphi \land \varphi \mid \varphi \lor \varphi \mid \exists x\,\varphi \mid \neg\varphi(x),
$$
where negation $\neg\varphi(x)$ is restricted to formulas $\varphi$ having at most one free variable. A $\mathrm{UN}$-bisimulation between two relational structures $M$ and $N$ over $\tau$ is a back-and-forth relation $Z \subseteq \mathrm{dom}(M) \times \mathrm{dom}(N)$ such that whenever $(a, b) \in Z$, for every finite subset $X \subseteq \mathrm{dom}(M)$ there exists a partial homomorphism $h \colon M|_X \to N$ satisfying $h(a) = b$ (if $a \in X$) and $(x, h(x)) \in Z$ for all $x \in X$ (and symmetrically in the backward direction).

**Open Problem (`arXiv:1309.2069v2`, Section 3.2):** Is $\mathrm{UNFO}$ the $\mathrm{UN}$-bisimulation-invariant fragment of first-order logic $\mathrm{FO}$ on finite structures (for formulas $\varphi(x)$ with at most one free variable)?

## Known

From the source abstract (arXiv:1309.2069):

> "We study fragments of first-order logic and of least fixed point logic that allow only unary negation: negation of formulas with at most one free variable."


- On arbitrary (not necessarily finite) structures, ten Cate and Segoufin (`arXiv:1309.2069v2`, Theorem 3.7) proved the van Benthem-style characterization that $\mathrm{UNFO}$ (and indeed each bounded-width level $\mathrm{UNFO}^k$ under width-$k$ $\mathrm{UN}$-bisimulation) equals the $\mathrm{UN}$-bisimulation-invariant fragment of $\mathrm{FO}$, and further equals the fragment of $\mathrm{FO}$ preserved under $\mathrm{UN}$-homomorphisms.
- In the finite-structure setting, ten Cate and Segoufin proved Rosen-style characterizations for every fixed width level $\mathrm{UNFO}^k$ (`arXiv:1309.2069v2`, Theorem 3.13) via bounded-size finite-cover constructions, and established the finite model property and $\mathsf{2ExpTime}$-completeness of finite satisfiability for $\mathrm{UNFO}$.
- Because their finite-cover characterization requires bounding the width $k$ in $\approx_{\mathrm{UN}}^k$ in advance, it remains open whether full $\mathrm{UNFO}$ captures all $\mathrm{FO}$-formulas invariant under unrestricted $\mathrm{UN}$-bisimulation $\approx_{\mathrm{UN}}$ over finite structures. (Subsequent work such as Figueira and Figueira, `arXiv:2501.11641v4`, studies transitive-closure extensions $\mathrm{UNTC}$ / $\mathrm{UCPDL}^+$ rather than finite van Benthem characterization for $\mathrm{UNFO}$.)

## Sources

- Luc Segoufin and Balder ten Cate, "Unary negation", [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069), Sep 2013 (STACS 2011 / *Logical Methods in Computer Science* 9(3), 2013), Section 2.1 and Section 3.2 (`stacs-full.tex`).
- Diego Figueira and Santiago Figueira, "A Common Ancestor of PDL, Conjunctive Queries, and Unary Negation First-order Logic", [arXiv:2501.11641v4](https://arxiv.org/abs/2501.11641), Oct 2026.

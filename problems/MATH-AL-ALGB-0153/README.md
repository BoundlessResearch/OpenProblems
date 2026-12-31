# Quantum Cluster Quasi-Homomorphism Lifts and Dual Canonical Preservation for Solvable Dominant Plabic Tangle Promotions

## Question

Let $\mathcal{T}$ be a solvable dominant plabic tangle defining a geometric promotion map between products of Grassmannians.
1. (**Conjecture 1.1 / 2.14**): Does $\mathcal{T}$ always admit a brushing $\mathcal{B}$, signs $\sigma$, blob seeds $\Sigma_a$, a partially frozen outer seed $\overline{\Sigma}$, and twisted commutation blocks $\Gamma_{ab}$ such that the pullback of the induced positive dominant signed-brushing promotion lifts to a quantum cluster quasi-homomorphism
   $$\Psi_{\mathcal{T},\mathcal{B}^\sigma}^q : \mathcal{A}_{q,\Gamma}\!\left(\bigsqcup_a \Sigma_a\right) \longrightarrow \mathcal{A}_q(\overline{\Sigma})?$$
2. (**Conjecture 1.3 / 2.18**): Can these quantum lifts always be chosen to be quantum cluster–Lusztig (`quantum qCL`) maps sending Lusztig's dual canonical basis elements (up to prescribed polynomial clearing and normalization uniformly per source content) to dual canonical basis elements?

## Known

From the source abstract (arXiv:2610.31655):

> "Plabic tangles define geometric promotion maps between configurations and, after choosing a lift, between Grassmannians."


Even-Zohar, Parisi, Sherman-Bennett, and Tessler (*Plabic Tangles and Cluster Promotion Maps*, arXiv:2508.02891v2, Section 4, Conjecture 4.16) introduced plabic tangles—arising from the BCFW recurrence for tilings of the $m=4$ amplituhedron—and conjectured that every solvable dominant plabic tangle admits a cluster quasi-homomorphism lift at $q = 1$.

In *Plabic promotions beyond cluster: quantum cluster structures and the dual canonical basis* (arXiv:2610.31655v2, Oct 2026), Jian-Rong Li, Michael Oren Perlstein, and Ran J. Tessler lift this program to quantum Grassmannians and quantum cluster algebras, formulating Conjectures 1.1/2.14 and 1.3/2.18. They prove Conjecture 1.1 for unary promotion (original and terminal presentations), BCFW product, spurion, chain-tree, and forest promotion families (Theorem 1.2), and prove Conjecture 1.3 for terminal unary promotion (Theorem 4.1), while leaving general solvable dominant plabic tangles open.

## mathematical formulation

Unformalized (prose-only). Formalizing Conjectures 2.14 and 2.18 without free-field placeholders requires plabic graphs/tangles, Grassmannian coordinate rings, FRT quantum Grassmannians, Berenstein–Zelevinsky quantum cluster algebras, and Lusztig's dual canonical basis, which are absent from Lean 4 / Mathlib.

## Sources

- [Plabic promotions beyond cluster: quantum cluster structures and the dual canonical basis (Li, Oren Perlstein, and Tessler, 2026)](https://arxiv.org/abs/2610.31655)
- [Plabic Tangles and Cluster Promotion Maps (Even-Zohar, Parisi, Sherman-Bennett, and Tessler, 2025)](https://arxiv.org/abs/2508.02891)

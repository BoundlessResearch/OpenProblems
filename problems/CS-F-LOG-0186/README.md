# Distributivity of the Theory Combination Galois Lattice

## Question

In the algebraic framework of Przybocki, Toledo, and Zohar (POPL 2026) for Nelson–Oppen disjoint theory combination, two classes of first-order theories can be related by the symmetric binary relation of disjoint combinability (whether the Nelson–Oppen combination method is sound and complete for their disjoint union). This relation induces a Galois connection on the powerset of first-order theories whose closed sets form a complete lattice $\mathcal{C}$ of *combinable sets of theories*.

Is the complete lattice $\mathcal{C}$ distributive? That is, for all $X, Y, Z \in \mathcal{C}$, does $X \wedge (Y \vee Z) = (X \wedge Y) \vee (X \wedge Z)$ hold?

## Known

- Przybocki, Toledo, and Zohar (POPL 2026) systematically characterize sets of theories that can be disjointly combined—unifying polite, shiny, stably infinite, gentle, and related theory classes—as elements of the Galois closure lattice $\mathcal{C}$, and show how meets and joins in $\mathcal{C}$ correspond to useful operations on combinable classes.
- In Section 6.1 (p. 10:26), the authors write: *"For but one example, we do not know if $\mathcal{C}$ is distributive. Given the demonstrated utility of computing meets and joins in $\mathcal{C}$, such algebraic questions seem worthy of study."*
- While several lattice-theoretic properties and specific meets/joins of classical theory classes in $\mathcal{C}$ are computed in the paper, global distributivity (or a counterexample sublattice $M_3$ or $N_5$ inside $\mathcal{C}$) remains open.

## Sources

- Benjamin Przybocki, Guilherme V. Toledo, and Yoni Zohar, *Characterizing Sets of Theories That Can Be Disjointly Combined*, POPL 2026, Proc. ACM Program. Lang. 10(POPL):10 ([arXiv:2511.17374](https://arxiv.org/abs/2511.17374)).

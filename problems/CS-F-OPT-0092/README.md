# Preservation of Guignard Constraint Qualification Between Abs-Normal NLPs and MPCCs

## Question

For an inequality-constrained abs-normal nonlinear program `(I-NLP)` with globally $C^1$ functions $(c_E, c_I, c_Z)$ and strictly lower-triangular switching Jacobian $\partial_2 c_Z$, does Guignard Kink Qualification (GKQ) at a feasible point $(x, z)$ (equality of the polar cones $T_{\mathcal{F}_{\mathrm{abs}}}(x, z)^\circ = L_{\mathcal{F}_{\mathrm{abs}}}(x, z)^\circ$) imply MPCC Guignard Constraint Qualification (MPCC-GCQ) at the corresponding feasible point $(x, z^+, z^-)$ of the counterpart mathematical program with complementarity constraints `(I-MPEC)`?

More broadly, Hegerhorst-Schultchen, Kirches, and Steinbach (2020) ask whether GCQ/GKQ is preserved across the slack reformulation `(I-NLP) ↔ (E-NLP)` and its MPCC counterparts `(I-MPEC)` and `(E-MPEC)` (converse implications in Figure 1).

## Known

From the source abstract (arXiv:2007.14653):

> "This work continues an ongoing effort to compare non-smooth optimization problems in abs-normal form to Mathematical Programs with Complementarity Constraints (MPCCs)."


- Hegerhorst-Schultchen, Kirches, and Steinbach (2020) show that Abadie-type constraint qualifications (AKQ and MPCC-ACQ) are fully equivalent across `(I-NLP)`, `(E-NLP)`, `(I-MPEC)`, and `(E-MPEC)`.
- For Guignard-type constraint qualifications, the authors prove that MPCC-GCQ for `(I-MPEC)` implies GKQ for `(I-NLP)` (Theorem `th:gkq-gcq-i`), and that GKQ/MPCC-GCQ equivalence holds at the level of every individual smooth branch problem.
- Whether the converse implication (`GKQ` for `(I-NLP)` $\implies$ `MPCC-GCQ` for `(I-MPEC)`) holds, as well as the analogous non-branch GCQ preservation implications across the slack reformulation, remains open.

## Sources

- Lisa C. Hegerhorst-Schultchen, Christian Kirches, and Marc C. Steinbach (2020), *Relations between Abs-Normal NLPs and MPCCs. Part 2: Weak Constraint Qualifications* ([arXiv:2007.14653v4](https://arxiv.org/abs/2007.14653)), Abstract and Section 4 (`th:gkq-gcq-i`, Figure 1).

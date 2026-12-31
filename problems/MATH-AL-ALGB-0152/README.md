# Positivity and Unimodality of Springer-Decomposition Laurent Polynomials for Type-A-Inflated Characters

## Question

Let $G$ be a connected complex reductive group with Weyl group $W$. For each $z \in W$, let $\tau_{z, \mathsf{v}} = \sum_{\chi,\psi \in \operatorname{Irr}(W)} \{\chi,\psi\}\,\psi_{\mathsf{v}}(c_z)\,\chi$ (encoding the graded $W$-character of $\operatorname{IH}^*(\bar{Y}_{z,g})$ for a regular semisimple closed Lusztig variety via Lusztig's truncated exotic Fourier transform $\{\chi,\psi\}$), and expand it into the ungraded Springer basis $\mathit{spr}_{\psi,G}(w) = \sum_i \operatorname{tr}(w \mid \operatorname{H}^{2i}(\mathcal{B}_u)_\kappa)$:
$$\tau_{z,\mathsf{v}} = \sum_{\psi \in \operatorname{Irr}(W)} \alpha_{\psi,G}^z(\mathsf{v})\,\mathit{spr}_{\psi,G}, \qquad \alpha_{\psi,G}^z(\mathsf{v}) \in \mathbf{Z}[\mathsf{v}^{\pm 1}].$$

Suppose $\psi \in \operatorname{Irr}(W)$ is inflated from a quotient $\varphi : W \to \Omega$ isomorphic to a product of symmetric groups.
1. Does $\alpha_{\psi,G}^z(\mathsf{v})$ satisfy both unimodality in absolute value $(\vartriangle)_{\psi,G}^z$ and uniform sign $(\pm)_{\psi,G}^z$ for all $z \in W$?
2. Moreover, if $\varphi$ does not factor through the unique $G_2$-to-$A_2$ quotient $W(G_2) \to S_3$, are all nonzero coefficients of $\alpha_{\psi,G}^z(\mathsf{v})$ strictly positive $((+)_{\psi,G}^z)$ for all $z \in W$?

## Known

From the source abstract (arXiv:2605.20131):

> "For any connected complex reductive group $G$ and element $z$ of its Weyl group $W$, we use work of Lusztig and Abreu-Nigro to compute the graded $W$-character of the intersection cohomology of any closed Lusztig variety for $z$ over the regular semisimple locus of $G$."


Haiman's Conjecture 2.1 (1993) predicts positivity and unimodality of monomial-character evaluations $\alpha_\mu^z(\mathsf{v}) = \mathit{mon}_{\mu,\mathsf{v}}(c_z)$ on Kazhdan–Lusztig basis elements of the type-$A$ Hecke algebra (subsuming Shareshian–Wachs and Stanley–Stembridge; recently proved for hook shapes by McNulty in `arXiv:2612.11330`, Dec 2026, and still open in general). At the end of Section 2 of Haiman (1993), Haiman asked how to generalize his conjecture to other finite Weyl groups.

In *Haiman's Conjecture and Springer's Representations* (arXiv:2605.20131v1, May 2026), Minh-Tâm Quang Trinh observes that literal positivity/unimodality fails for arbitrary $\psi \in \operatorname{Irr}(W)$ (e.g. CHEVIE character $1.3$ in $D_4$, and rank-$7$ types $B_7, C_7$), and formulates **Conjecture B** (Section 1.4) for characters inflated from products of symmetric groups, supported by low-rank computations, Levi-subgroup stability (Proposition 1.9), and cell triangularity (Proposition 1.10).

## mathematical formulation

Unformalized (prose-only). Formalizing Conjecture B without free-field placeholders requires complex reductive algebraic groups, Weyl groups and Iwahori–Hecke algebras with Kazhdan–Lusztig bases, Springer fibers $\mathcal{B}_u$ with component-group cohomology, and Lusztig varieties/truncated exotic Fourier transforms, which are not yet developed in Lean 4 / Mathlib.

## Sources

- [Haiman's Conjecture and Springer's Representations (Trinh, 2026)](https://arxiv.org/abs/2605.20131)
- [Hecke algebra characters and immanant conjectures (Haiman, 1993)](https://www.ams.org/journals/jams/1993-06-03/S0894-0347-1993-1186961-4/)
- [A proof of Haiman's conjecture for hook shapes (McNulty, 2026)](https://arxiv.org/abs/2612.11330)

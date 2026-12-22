# Is tightness of a contact 3-manifold equivalent to slice-genus minimization of symplectic surfaces in its thickening?

## Question

Let $(Y, \xi)$ be a **smooth, closed, connected, oriented** contact 3-manifold with contact 1-form $\alpha$ ($\ker \alpha = \xi$), and consider its half-symplectization $((-\infty, 0] \times Y, d(e^t \alpha))$. Say that $(Y, \xi)$ has the relative symplectic Thom property if every **compact**, properly embedded symplectic surface $\Sigma \subset (-\infty, 0] \times Y$ with **positively transverse** boundary link $\partial \Sigma \subset \{0\} \times Y$ maximizes Euler characteristic among all smoothly embedded compact surfaces in $(-\infty, 0] \times Y$ representing the same relative homology class with the same boundary link (which is equivalent to minimizing genus for connected surfaces with fixed $|\partial \Sigma|$). Is it true that $(Y, \xi)$ has this Euler-characteristic maximization property if and only if $\xi$ is tight?

## Known

Matthew Hedden and Katherine Raoux ("Relative Thom Conjectures, symplectic and beyond", arXiv:2512.03250v1, 2 December 2025; published in *Proceedings of the National Academy of Sciences*, Vol. 123, No. 29, `e2536898123`, July 2026, doi:10.1073/pnas.2536898123) state this as Conjecture 7 in `arXiv:2512.03250v1` (renumbered **Conjecture 1** in *PNAS*). The abstract states verbatim: *"We conjecture that this phenomenon occurs precisely when the contact structure is tight, which would imply that tightness can be viewed as a symplecto-geometric notion."* (Immediately following Conjecture 1 in *PNAS*, the authors compare it with Conjecture 1 of Hedden–Raoux, *PNAS* 2021, and Example 1.)

The paper proves one full direction and a major partial converse: **Proposition 2.3** proves that if every properly embedded symplectic surface in the symplectization maximizes Euler characteristic in its relative homology class then $\xi$ is tight (so the overtwisted direction is settled—while **Example 1** notes the nuance that even in an overtwisted contact structure homotopic to one with $c(\eta) \neq 0$, *some* symplectic surfaces still maximize Euler characteristic when the boundary self-linking number is realized in $\eta$). In the reverse direction, Hedden and Raoux prove Euler-characteristic maximization whenever the Ozsváth–Szabó contact invariant $c(\xi)$ is non-zero; what remains open as of December 2026 is the converse direction for tight contact structures with $c(\xi) = 0$. Filed under `discrete-geometry` as the closest taxonomy category for contact/symplectic topology.

## Sources

- [Relative Thom Conjectures, symplectic and beyond (PNAS 123(29), e2536898123, July 2026)](https://doi.org/10.1073/pnas.2536898123)
- [Relative Thom Conjectures, symplectic and beyond (arXiv:2512.03250)](https://arxiv.org/abs/2512.03250)

# Brandman–Kohn–Nguyen d-cone conjecture, unclamped case: is the minimal plate energy of a non-flat conical sheet with only the deformation prescribed on the boundary at least $c\,h^2\log(1/h)$?

## Question

Let $B_1\subset\mathbb R^2$ be the unit disk and $O(2,3)=\{F\in\mathbb R^{3\times2}:F^{\mathsf T}F=I_2\}$. For $h>0$ and $u:B_1\to\mathbb R^3$ put $E_h(u)=\int_{B_1}\big(\operatorname{dist}^2(Du,O(2,3))+h^2|D^2u|^2\big)\,dx$. Let $\Gamma:\mathbb R\to S^2$ be a $2\pi$-periodic, unit-speed $C^2$ curve that is not a great circle (its geodesic curvature $\kappa_g=\Gamma''\cdot(\Gamma\times\Gamma')$ is not identically $0$), and let $u_c(x)=|x|\,\Gamma(\arg x)$ be the associated cone. Is there $c=c(\Gamma)>0$ such that $E_h(u)\ge c\,h^2\log(1/h)$ for all $h\in(0,1/2]$ and all $u\in W^{2,2}(B_1;\mathbb R^3)$ with $u=u_c$ on $\partial B_1$ (no condition on $Du$ at the boundary)?

## Known

The upper bound $\inf E_h\le\|\kappa_g\|_{L^2}^2h^2\log(1/h)+O(h^2)$ follows by smoothing the cone tip on a disk of radius about $h$. Brandman, Kohn and Nguyen ("Energy scaling laws for conically constrained thin elastic sheets", J. Elasticity 113, 2013) proved the logarithmic lower bound when, in addition, the centre of the sheet is held (nearly) fixed, and conjectured it with only $u=u_c$ prescribed on $\partial B_1$; Müller and Olbermann sharpened the pinned-apex bound. Conti and Dondl ("A logarithmic lower bound for clamped conical sheets", arXiv:2612.00263v1, 30 November 2026) prove the lower bound in the clamped case, where both $u=u_c$ and $Du=Du_c$ are prescribed on $\partial B_1$, with the help of AI tools and Lean; at the end of Section 2 they write: "The conjecture of [8] for the case where only $u=u_c$ is prescribed on $\partial B_1$ remains open." arXiv and web searches in December 2026 found no claim for the unclamped case. Field note: this is a variational problem from thin-sheet elasticity (ansatz-free scaling laws in the Kohn programme); it could also be filed under calculus of variations.

## Sources

- [A logarithmic lower bound for clamped conical sheets](https://arxiv.org/abs/2612.00263)

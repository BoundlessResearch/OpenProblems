# Uniform-in-Time Convergence, Relaxed Time-Step Stability, and Fold-Free Regularity of Discrete Authalic Flow on Triangular Surface Meshes

## Question

**Original Open Question (Path B)**:
1. For the quasi-implicit Euler discrete authalic flow (**eq. 3.9**) on a quasi-uniform shape-regular family of surface meshes $\mathcal{M}_{h}$ of mesh size $h$, does **uniform-in-time** convergence $\sup_{t \ge 0} \|\widehat{f}_{\mathcal{M}, t} - f_{t}\|_{L^{2}(\mathcal{M})} \to 0$ (and convergence of the discrete stationary limit $\lim_{k \to \infty} \widehat{f}_{\mathcal{M}}^{(k)}$ to $f_{\infty}$ without $T = \gamma \log(1/h)$ early stopping) hold?
2. Can the $O(h^{5})$ time-step restriction $\Delta t_{k} \le c h |\tau_{*}|^{2}$ of **Theorem 9** be relaxed to $\Delta t_{k} = O(h^{2})$ or $\Delta t_{k} = O(1)$ (unconditional or CFL-optimal step size) for **eq. 3.9**, and can the a priori diameter bound **(4.8)** be proved dynamically along the discrete flow together with $H^{1}$ or fold-free bijective $C^{0}$ convergence to $f_{\infty}$?

## Known

**Primary Source Anchor**: Shu-Yung Liu (Department of Mathematics, National Taiwan Normal University, Taipei, Taiwan), *Convergence of Discrete Authalic Flow to Area-Preserving Diffeomorphisms*, `arXiv:2612.06710v1 [math.NA]`, December 4, 2026 (`https://arxiv.org/html/2612.06710v1`).

**Technical Context and Formal Statement**:
Let $\mathcal{M}, \mathcal{N} \subset \mathbb{R}^{3}$ be closed, connected, oriented smooth embedded surfaces of equal area $|\mathcal{M}| = |\mathcal{N}|$. For a diffeomorphism $f : \mathcal{M} \to \mathcal{N}$ with area distortion $J_{f} = f^{*}\mathrm{d}A_{\mathcal{N}} / \mathrm{d}A_{\mathcal{M}}$ and pushforward density $\rho_{f} := J_{f} \circ f^{-1}$, the stretch energy is $\mathcal{E}_{\mathrm{S}}(f) = \int_{\mathcal{M}} J_{f}^{2}\,\mathrm{d}A_{\mathcal{M}}$, whose $L^{2}$-gradient flow is the smooth authalic flow
$$\partial_{t} f_{t} = V_{t} \circ f_{t}, \qquad V_{t} = \rho_{t} \nabla \rho_{t}.$$
By **Theorem 2** of `arXiv:2612.06710v1`, smooth authalic flow exists globally and converges exponentially in $C^{k}(\mathcal{M})$ ($\|f_{t} - f_{\infty}\|_{C^{k}(\mathcal{M})} \le C_{k} e^{-ct}$) to an area-preserving diffeomorphism $f_{\infty} : \mathcal{M} \to \mathcal{N}$.

On a shape-regular triangular mesh $\mathcal{M}_{h}$ approximating $\mathcal{M}$ with maximal edge length $h$ and bijective closest-point projection $\Pi_{\mathcal{M}}$, the discrete stretch energy is $E_{\mathrm{S}}(\widehat{f}) = \sum_{\tau} |\widehat{f}(\tau)|^{2} / |\tau|$ (**eq. 3.5**). With lumped mass matrix $M_{ii} = \frac{1}{3}\sum_{\tau \ni v_{i}} |\tau|$ and weighted cotangent Laplacian $L_{\mathrm{S}}(\widehat{f})$ (**eq. 3.7**), the quasi-implicit Euler discrete authalic flow (**eq. 3.9**) advances by
$$(M + \Delta t_{k} L_{\mathrm{S}}(\widehat{f}^{(k)}))\,\mathbf{y}^{(k)} = \mathbf{g}_{T\mathcal{N}}^{(k)}, \qquad \widehat{\mathbf{f}}^{(k+1)} = \Pi_{\mathcal{N}}(\widehat{\mathbf{f}}^{(k)} - \Delta t_{k} \Pi_{T\mathcal{N}} \mathbf{y}^{(k)}).$$
Using discrete relative entropy $X(\widehat{\mathbf{f}}_{t}, t) = \frac{1}{2}\sum_{\tau} |\tau|\,|\widehat{\boldsymbol{\rho}}_{\tau} - \overline{\boldsymbol{\rho}}_{\tau}|^{2}$, **Lemma 4** and **Theorems 9-10** prove
$$\|\widehat{f}_{\mathcal{M}}(T) - f_{\infty}\|_{L^{2}(\mathcal{M})}^{2} + \|J_{\widehat{f}}(T) - 1\|_{L^{2}(\mathcal{M}_{h})}^{2} \le C e^{CT} h^{2} + C h^{2} + C e^{-cT},$$
which yields $L^{2}$-convergence as $h \to 0$ only under three restrictive limitations:
1. **Finite-horizon Gronwall blow-up and logarithmic early stopping (Theorem 10)**: The $e^{CT} h^{2}$ term forces early stopping at $T = \gamma \log(1/h)$ rather than proving convergence of the $t \to \infty$ discrete stationary limit to $f_{\infty}$.
2. **Severe $O(h^{5})$ time-step restriction (Lemma 4, Theorem 9)**: Stability requires $\Delta t_{k} \le c h |\tau_{*}|^{2}$ where $\tau_{*} = \arg\min_{\tau} |\tau|$, giving $\Delta t_{k} = O(h^{5})$ on quasi-uniform meshes despite the quasi-implicit cotangent-Laplacian solve.
3. **Unproved a priori triangle-diameter bound and weak $L^{2}$ topology (eq. 4.8)**: The analysis assumes a priori that $h_{\tau} := \mathrm{diam}(\widehat{f}(\tau)) \le C\,\mathrm{diam}(\tau)$ holds uniformly on $[0, T]$, and delivers only $L^{2}$ error control rather than $H^{1}$ or $C^{0}$ (fold-free bijective) convergence.

## Sources

- [Convergence of Discrete Authalic Flow to Area-Preserving Diffeomorphisms (arXiv:2612.06710)](https://arxiv.org/abs/2612.06710)

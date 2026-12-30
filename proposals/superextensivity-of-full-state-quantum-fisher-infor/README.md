# Superextensivity of Full-State Quantum Fisher Information in the Non-Perturbative Boundary-Driven XXZ Steady State

## Question

Consider the open quantum spin-$1/2$ XXZ chain of length $n$ governed by the Lindblad master equation (`arXiv:1708.07121v2`, Eqs. (1)–(3)) with Hamiltonian $H_{\mathrm{XXZ}} = \sum_{j=1}^{n-1} (\sigma_j^x \sigma_{j+1}^x + \sigma_j^y \sigma_{j+1}^y + \Delta \sigma_j^z \sigma_{j+1}^z)$ ($J = 1$) and maximal boundary driving $\mu = 1$ (jump operators $L_1 = \sigma_1^+$, $L_3 = \sigma_n^-$ at non-perturbative coupling $\lambda > 0$ fixed independently of $n$). Its unique non-equilibrium steady state (NESS) admits the exact matrix product operator representation
$$
\rho_\infty(\Delta; n, \lambda) = \frac{S S^\dagger}{\operatorname{Tr}(S S^\dagger)}, \qquad S = \sum_{\{s_1,\dots,s_n\} \in \{0,+,-\}^n} \langle 0 | \prod_{j=1}^n B_{s_j} | 0 \rangle \bigotimes_{j=1}^n \sigma_j^{s_j},
$$
with tridiagonal auxiliary matrices $B_0, B_+, B_-$ of bond dimension $\lfloor n/2 \rfloor + 1$ parameterized by $\eta = \arccos \Delta$ and $8 i \sin\eta \cot(s\eta) = \lambda$. Let $F_\Delta(\rho_\infty)$ be the full-state quantum Fisher information with respect to the anisotropy $\Delta$:
$$
F_\Delta(\rho_\infty) = 8 \lim_{\delta \to 0} \frac{1 - \sqrt{\mathcal{F}(\rho_\infty(\Delta), \rho_\infty(\Delta + \delta))}}{\delta^2} = 2 \sum_{j, l} \frac{|\langle j | \partial_\Delta \rho_\infty | l \rangle|^2}{p_j + p_l}.
$$
For non-perturbative dissipation ($\lambda > 0$ fixed) in the easy-plane regime $|\Delta| < 1$, is the full-state quantum Fisher information $F_\Delta(\rho_\infty(\Delta; n, \lambda))$ superextensive as $n \to \infty$ (i.e., $F_\Delta / n \to \infty$, witnessing a critical phase with non-local order parameters despite non-superextensive single-spin reduced Fisher information)?

## Known

- **Perturbative regime ($|\Delta| \le 1$, weak dissipation)**: For small dissipation strength $\lambda/J < \mathcal{O}(1/\sqrt{n})$ ($|\Delta| < 1$) or $\mathcal{O}(1/n)$ ($|\Delta| = 1$), Marzolino and Prosen (`arXiv:1708.07121v2`, Sec. IV) proved that $F_\Delta$ is superextensive (scaling up to $\mathcal{O}(n^3)$ at rational approximants and remaining superextensive at irrational $\eta/\pi$ under both limit orders), while single-spin reduced Fisher information $F_\Delta^{\{j\}}$ is bounded, proving the absence of local order parameters and constructing explicit non-local order parameters at $|\Delta| = 1$.
- **Non-perturbative regime at $|\Delta| = 1$**: In the non-perturbative regime ($\mu = 1$, arbitrary $\lambda > 0$), single-spin reduced Fisher information $F_\Delta^{\{j\}}$ lower-bounds $F_\Delta$ by data processing of Uhlmann fidelity under partial trace. At $|\Delta| = 1$, $F_{\Delta=\pm 1}^{\{j\}}$ scales superextensively (from $\sim n^{1.99}$ at the boundaries up to $\sim n^{3.97}$ in the bulk), yielding intensive local order parameters such as the magnetization profile $\langle \sigma_j^z \rangle$.
- **Open regime $|\Delta| < 1$ non-perturbatively**: For $|\Delta| < 1$ at fixed non-perturbative $\lambda > 0$, the reduced Fisher information $F_\Delta^{\{j\}}$ is not superextensive, leaving open whether the full-state Fisher information $F_\Delta$ remains superextensive (requiring exponentially large $2^n$-dimensional Hilbert space spectral/fidelity evaluation without reduction to a small transfer-matrix bound).
- **Status through December 2026**: Literature searches across 2017–2026 quantum Fisher information, fidelity susceptibility, and boundary-driven XXZ NESS publications found no analytical proof or disproof of full-state QFI superextensivity for $|\Delta| < 1$ in the non-perturbative MPO NESS.

In the primary source ([arXiv:1708.07121](https://arxiv.org/abs/1708.07121)), the authors state verbatim: "The existence of critical behaviour witnessed by the Fisher information in the phase $|\Delta|<1$ is still an open problem."

## Sources

- Ugo Marzolino and Tomaž Prosen, *Fisher information approach to non-equilibrium phase transitions in quantum XXZ spin chain with boundary noise*, *Physical Review B* 96, 104402 (2017), [`arXiv:1708.07121v2`](https://arxiv.org/abs/1708.07121) (Abstract, Section V, and Section VI Conclusions).
- Ugo Marzolino and Tomaž Prosen, *Quantum metrology with non-equilibrium steady states of quantum spin chains*, *Physical Review A* 90, 062130 (2014), [`arXiv:1412.1977v1`](https://arxiv.org/abs/1412.1977).
- Tomaž Prosen, *Exact nonequilibrium steady state of a strongly driven open XXZ chain*, *Phys. Rev. Lett.* 107, 137201 (2011), [`arXiv:1106.2978`](https://arxiv.org/abs/1106.2978).

# Hohenberg–Kohn theorem for non-local potentials with Coulomb interaction: does the ground-state one-body density matrix determine the non-local potential up to a constant?

## Question

For $N\ge2$ spinless fermions in $\mathbb R^3$ consider $H^N(G)=\sum_{i=1}^N(-\Delta_i)+\sum_{1\le i<j\le N}|x_i-x_j|^{-1}+\sum_{i=1}^N G_i$ on antisymmetric wavefunctions, where the one-body operator $G$ (local and/or non-local, e.g. $G=v+K$ with $v$ a real function and $K$ a Hermitian integral kernel) is infinitesimally form-bounded with respect to $-\Delta$. If $\Psi_1$ is a ground state of $H^N(G_1)$, $\Psi_2$ a ground state of $H^N(G_2)$ and their one-body reduced density matrices coincide, $\gamma_{\Psi_1}=\gamma_{\Psi_2}$, must $G_1-G_2$ be a constant multiple of the identity?

## Known

Garrigue (arXiv:1906.03191v3, J. Stat. Phys. 2019, Section 3.2) treats Hamiltonians $H^N(G)$ with a non-local external operator $G$ in the class $\mathcal G$ of operators with $|G|\le-\epsilon\Delta+c_\epsilon$ for all $\epsilon>0$. He shows that $G\mapsto\gamma$ is not injective when $w=0$: if $\Psi_1$ is the unique ground state of $H(G_1)$ and some normalised $\phi$ satisfies $\phi\wedge L^2_a\perp\Psi_1$ (condition (20)), then $G_1+\epsilon|\phi\rangle\langle\phi|$ has the same ground state, and (20) holds for Slater determinants. For Coulomb interactions he recalls Friesecke's theorem that ground states have $\operatorname{rank}\gamma_\Psi=+\infty$, adds that "it is not proved that im γ_Ψ spans the full space, in which case the condition (20) would be wrong for Coulomb interactions", and concludes: "This uniqueness property for non-local potentials when w=|·|^{-1} is thus an open problem, one could also try to determine it in the simpler Hartree-Fock model for instance." The question is thus closely tied to whether Coulomb ground states have 1-RDMs with trivial kernel. Gilbert's classical remark that $\Psi\mapsto\gamma_\Psi$ is injective on non-degenerate ground states concerns the opposite direction. Related but distinct site entries: a related open problem (Müller functional), MATH-AN-AN-0062 and MATH-AN-AN-0087. arXiv searches (abs: Hohenberg-Kohn with non-local, abs: density matrix functional with Hohenberg-Kohn, ti: 1-RDM with non-local) and a web search in December 2026 found no resolution; Giesbertz (arXiv:1502.07914) treats linear response and non-degenerate settings. The mathematical formulation is a weaker form (differentiable wavefunctions, spinless).

## Sources

- [Hohenberg-Kohn theorems for interactions, spin and temperature](https://arxiv.org/abs/1906.03191)

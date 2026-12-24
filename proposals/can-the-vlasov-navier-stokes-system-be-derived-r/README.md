# Can the Vlasov–Navier–Stokes system be derived rigorously as the mean-field limit of $N$ small rigid particles in a Navier–Stokes fluid?

## Question

Consider $N$ rigid spherical particles of radius $r_N$ and mass $m_N$ moving in an incompressible Navier–Stokes fluid in $\mathbb R^3$ (or the torus), coupled through the no-slip condition on the particle boundaries and Newton's laws for the particles. In a Brinkman-type scaling, e.g. $m_N=1/N$ and $6\pi\nu N r_N\to\kappa>0$, with well-prepared initial data whose empirical phase-space measures converge to $f_0$ and fluid velocities converge to $u_0$, does the empirical phase-space measure $\frac1N\sum_i\delta_{(x_i(t),v_i(t))}$ converge to a solution $f$, and the fluid velocity to $u$, of the incompressible Vlasov–Navier–Stokes system $\partial_t f+v\cdot\nabla_x f+\kappa\nabla_v\cdot((u-v)f)=0$, $\partial_t u+(u\cdot\nabla)u+\nabla p=\nu\Delta u+\kappa\int(v-u)f\,dv$, $\nabla\cdot u=0$, with data $(f_0,u_0)$?

## Known

Li and Xiong (A Rigorous Derivation of the Vlasov-Navier-Stokes Model from Multicomponent Boltzmann Equations, arXiv:2608.27864v1, Section 1.1): "Rigorously deriving the Vlasov–Navier–Stokes system as a mean-field model—where the empirical phase-space measure of solid particles (or droplets) converges as the particle number approaches infinity and the particle radius vanishes under a suitable scaling—is notoriously challenging and remains a major open problem". Partial results: Desvillettes, Golse and Ricci (The Mean-Field Limit for Solid Particles in a Navier-Stokes Flow, J. Stat. Phys. 2008) derive the Brinkman force with particles held fixed in velocity; Bernard, Desvillettes, Golse and Ricci (2017) derive the system formally from multiphase Boltzmann equations; Flandoli, Leocata and Ricci (arXiv:1804.06420) treat a modified (regularised) drag; Höfer, Mecherbet and Schubert (arXiv:2511.14612) handle only the monokinetic Vlasov–Stokes case (see also Höfer–Schubert, arXiv:2311.01891, for sedimentation); arXiv:2604.18871 approximates the system by point particles with drag and vanishing noise, not by rigid particles with no-slip coupling. Caveat: the source says only "under a suitable scaling"; the Brinkman scaling above is one standard choice. arXiv and web searches in December 2026 found no resolution (arXiv:2611.18554 concerns nonuniqueness of the limit system).

## Sources

- [A Rigorous Derivation of the Vlasov-Navier-Stokes Model from Multicomponent Boltzmann Equations](https://arxiv.org/abs/2608.27864)
- [The Mean-Field Limit for Solid Particles in a Navier-Stokes Flow](https://arxiv.org/abs/math/0703125)
- [A Derivation of the Vlasov-Navier-Stokes Model for Aerosol Flows from Kinetic Theory](https://arxiv.org/abs/1608.00422)
- [Flandoli, Leocata, Ricci: The Vlasov-Navier-Stokes equations as a mean field limit](https://arxiv.org/abs/1804.06420)

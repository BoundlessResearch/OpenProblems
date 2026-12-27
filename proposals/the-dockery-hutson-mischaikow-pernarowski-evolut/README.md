# The Dockery–Hutson–Mischaikow–Pernarowski evolution-of-dispersal conjecture: does the slowest diffuser win among $N\ge3$ competing species?

## Question

Fix a bounded habitat $(0,L)$ with a non-constant resource $m(x)$ (positive somewhere). Let $N\ge3$ species obey the competition-diffusion system $\partial_t u_i=d_i\,\partial_{xx}u_i+u_i\bigl(m(x)-\sum_{j}u_j\bigr)$ on $(0,\infty)\times(0,L)$ with homogeneous Neumann conditions $\partial_x u_i(t,0)=\partial_x u_i(t,L)=0$ and strictly ordered dispersal rates $0<d_0<d_1<\cdots<d_{N-1}$ and strictly positive initial data. Is it true that every faster disperser goes extinct, i.e. for each $i\ge1$, $\sup_{x\in(0,L)}u_i(t,x)\to0$ as $t\to\infty$ (the slowest diffuser $i=0$ being the sole survivor)?

## Known

Dockery, Hutson, Mischaikow and Pernarowski (J. Math. Biol. 37 (1998) 61–83) proposed the conjecture and settled $N=2$: the slower of two diffusers wins, via monotone-dynamical-systems theory for two-species competition. That theory does not apply once more than two species compete. Cantrell and Lam (arXiv:2008.08498, SIAM J. Math. Anal. 2021) proved, using Morse decomposition and the principal Floquet bundle, that for each $N$ there are diffusion rates for which the slowest diffuser wins—evidence for, not a proof of, the general conjecture. He and Zhou (arXiv:2611.40396v1, 30 Nov 2026), studying the competition-diffusion-advection generalization, note that "while some partial results were recently obtained by Lam and Lou ..., the conjecture remains open" for multiple species. A December 21, 2026 preprint (arXiv:2612.35788, *Selection for slow dispersal in multispecies competition: A computer-assisted proof*) establishes multispecies selection under specific sufficient conditions (Theorems A–C), without resolving the general $N\ge 3$ conjecture. Note that `Statement.lean` requires continuity of $m$ on $[0,L]$ and continuity of $\partial_t u_i, \partial_{xx} u_i$ on $(0,\infty)\times(0,L)$.

## Sources

- [On a class of competition-diffusion-advection systems: multiple species](https://arxiv.org/abs/2611.40396)
- [The evolution of slow dispersal rates: a reaction diffusion model (J. Math. Biol. 37, 1998)](https://doi.org/10.1007/s002850050120)
- [On the evolution of slow dispersal in multi-species communities](https://arxiv.org/abs/2008.08498)
- [Selection for slow dispersal in multispecies competition: A computer-assisted proof](https://arxiv.org/abs/2612.35788)

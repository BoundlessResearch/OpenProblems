# Is the density of a minimizer of the Müller density-matrix functional positive almost everywhere, or can it vanish on a set of positive measure?

## Question

In atomic units and with $q$ spin states, the Müller functional of a one-body density matrix $\gamma$ on $L^2(\mathbb R^3;\mathbb C^q)$ is $\mathcal E^{\rm M}(\gamma)=\tfrac12\operatorname{tr}(-\Delta\gamma)-\int V_c\rho_\gamma+D(\rho_\gamma,\rho_\gamma)-X(\gamma^{1/2})$. Here $V_c(r)=\sum_kZ_k/|r-R_k|$ is the potential of nuclei with charges $Z_k>0$, $\rho_\gamma$ is the density, $D(\rho,\rho)=\tfrac12\iint\rho(r)\rho(r')|r-r'|^{-1}$ and $X(\gamma^{1/2})=\tfrac12\iint|\gamma^{1/2}(x,x')|^2|r-r'|^{-1}\,dx\,dx'$. It is minimized over $0\le\gamma\le1$ with $\operatorname{tr}\gamma=N$ and $\operatorname{tr}(-\Delta\gamma)<\infty$. If $\gamma$ is a minimizer, is $\rho_\gamma>0$ almost everywhere on $\mathbb R^3$, or can $\rho_\gamma$ vanish on a set of positive measure?

## Known

Frank, Lieb, Seiringer and Siedentop ("Müller's Exchange-Correlation Energy in Density-Matrix-Functional Theory", arXiv:0705.1587v3) prove that $\mathcal E^{\rm M}$ is convex, that minimizers exist for $N\le Z=\sum_kZ_k$ and that all minimizers for a given $N$ have the same density. In Section I.4 they show that $\gamma$ has no zero eigenvalue unless $\rho_\gamma$ vanishes on a set $\Omega$ of positive measure, and that a solution of the Müller equations is a minimizer provided the density does not vanish on such a set. They write: "Presumably such a vanishing does not occur, but we do not know how to prove this and leave it as an open problem." Section I.6 lists it as Open Problem 4: is the domain on which $\rho>0$ all of $\mathbb R^3$ up to null sets? Later work on Müller minimizers does not settle it. Frank, Nam and Van Den Bosch (arXiv:1608.05625) bound the maximal excess charge. Frank, Meng, Nam and Siedentop (arXiv:2604.18386, April 2026) prove $\lambda_k\sim A_*k^{-8/3}$ for the nonzero eigenvalues of atomic minimizers with large $Z$ and $N\le Z-C_0Z^{1/3}$, which says nothing about zero eigenvalues. arXiv searches in December 2026 (abstracts "Müller functional"; titles "minimizers" with abstracts "Müller"; abstracts "Müller" with "reduced density matrix") and a web search found no resolution. Related site entries on density-functional theory: MATH-AN-AN-0084 (the Lieb–Oxford constant) and MATH-AN-AN-0087 (a lower bound on the exact exchange energy).

## Sources

- [Müller's Exchange-Correlation Energy in Density-Matrix-Functional Theory](https://arxiv.org/abs/0705.1587)
- [Eigenvalue asymptotics of Müller minimizers for atoms and molecules](https://arxiv.org/abs/2604.18386)

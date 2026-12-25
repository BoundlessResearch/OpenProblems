# Can arbitrary finite metrics be embedded online into the plane $\mathbb{R}^2$ with polynomial worst-case distortion by a deterministic algorithm?

## Question

An online embedding algorithm receives the points of a finite metric space $(X,\rho)$ one at a time; upon seeing the $i$-th point it must irrevocably place it at a location in $\mathbb{R}^2$, using only the pairwise distances among the points seen so far. The distortion of the resulting map $f$ is the smallest $D$ for which there is a scale $s>0$ with $s\,\rho(x,y)\le\lVert f(x)-f(y)\rVert\le D\,s\,\rho(x,y)$ for all $x,y$. Is there a deterministic online algorithm whose worst-case distortion, over all $n$-point metric spaces, is bounded by a polynomial in $n$?

## Known

Licht, Newman and Rabinovich (arXiv:2607.10624v1, 12 Jul 2026) show that for the line ($d=1$) the worst-case online distortion grows exponentially in the number of exposed points, while for unbounded dimension it is polynomial, and write that "even for $d=2$ it remains unknown whether the worst-case distortion grows exponentially with the number of exposed points … or whether it is polynomial." The paper resolves only restricted input classes: metrics of solid $K_5$ graphs embed into $\mathbb{R}^2$ with polynomial distortion (refuting a conjectured exponential lower bound from non-planarity), and a class including ultrametrics and HSTs embeds into $\mathbb{R}^d$ with distortion $n^{\Theta(1/d)}$. The general arbitrary-metric $d=2$ question stays open. No 2025–2026 resolution is recorded (arXiv/web searches for "deterministic online embedding", "online metric embedding distortion plane"). Unrelated to the Steinhaus lattice online problem (site entry CS-F-CG-0056).

## Sources

- [Deterministic Online Embedding of Metric Spaces into Low Dimensional Spaces](https://arxiv.org/abs/2607.10624)

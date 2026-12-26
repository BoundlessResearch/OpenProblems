# Four-dimensional self-avoiding walk: is the mean-square displacement $E_n|\omega(n)|^2\sim A\,n(\log n)^{1/4}$ on $\mathbb Z^4$?

## Question

Let $\mathcal S_n$ be the set of $n$-step self-avoiding walks on $\mathbb Z^4$ from the origin (nearest-neighbour paths $\omega(0)=0,\omega(1),\dots,\omega(n)$ with distinct vertices) and let $E_n|\omega(n)|^2=|\mathcal S_n|^{-1}\sum_{\omega\in\mathcal S_n}|\omega(n)|^2$. Is there a constant $A>0$ with $E_n|\omega(n)|^2/(n(\log n)^{1/4})\to A$ as $n\to\infty$?

## Known

T. Hutchcroft (Dimension dependence of critical phenomena in long-range percolation, arXiv:2510.03951v1, §1) recalls that for $d>4$ the walk rescaled by $Cn^{-1/2}$ converges to Brownian motion (Hara and Slade, via the lace expansion), and that for $d=4$ it is conjectured that the same holds with scaling factor $Cn^{-1/2}(\log n)^{-1/8}$, the power of the logarithm coming from non-rigorous renormalisation-group computations: "For SAW this conjecture remains open despite significant progress on related problems for the four-dimensional continuous time weakly self-avoiding walk via rigorous RG methods". The cited progress is by Bauerschmidt, Brydges and Slade on the continuous-time weakly self-avoiding walk on $\mathbb Z^4$ (critical two-point function, Comm. Math. Phys. 338 (2015); logarithmic correction for the susceptibility, arXiv:1403.7422, Comm. Math. Phys. 337 (2015); with Tomberg and Wallace, finite-order correlation length, Ann. Henri Poincaré 18 (2017)); none of it concerns the strictly self-avoiding walk. The statement here is the mean-square form of the prediction, which is weaker than the scaling-limit statement in that it concerns only the second moment of the endpoint. N. Clisby (Monte Carlo study of four-dimensional self-avoiding walks of up to one billion steps, arXiv:1703.10557) finds numerical support for the renormalisation-group scaling form, estimating the logarithmic exponent as $0.2516(14)$ against the predicted $1/4$. A positive answer would imply the case $d=4$ of MATH-AN-PR-0007 (whether $E_n|\omega(n)|^2\ge c\,n$ for $d=2,3,4$), which is also open. arXiv searches (titles self-avoiding walk, 2025–2026; abstracts self-avoiding walk with four dimensions and end-to-end) and a web search in December 2026 found only numerics and weakly self-avoiding results. The OpenAI release proves exponents for the honeycomb (two-dimensional) walk, not this.

## Sources

- [Dimension dependence of critical phenomena in long-range percolation](https://arxiv.org/abs/2510.03951)
- [Logarithmic correction for the susceptibility of the 4-dimensional weakly self-avoiding walk: a renormalisation group analysis](https://arxiv.org/abs/1403.7422)
- [Monte Carlo study of four-dimensional self-avoiding walks of up to one billion steps](https://arxiv.org/abs/1703.10557)

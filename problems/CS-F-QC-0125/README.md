# Is the adaptive randomized classical query complexity of $k$-cyclic Forrelation $\tilde\Omega(N^{1-2/k})$ for every $k\ge4$?

## Question

Let $N=2^n$ and for a fixed integer $k\ge4$ let $T_k(f_1,\dots,f_k)$ be the $k$-cyclic Forrelation of sign functions $f_j:\{0,1\}^n\to\{-1,+1\}$, i.e. $T_k=N^{-(k+2)/2}\sum_{x_1,\dots,x_k}\prod_j f_j(x_j)\,(-1)^{x_j\cdot x_{j+1}}$ with indices cyclic mod $k$. Does every adaptive randomized classical query algorithm that, for all oracle tuples, estimates $T_k$ within additive error $1/4$ with probability at least $2/3$ require $\tilde\Omega(N^{1-2/k})$ queries?

## Known

Zhang and Shao ("Exponential quantum-classical query separations for cyclic Forrelation", arXiv:2610.41694, 30 Oct 2026) write: "Its classical query complexity was left open in [JLS+26, FOCS'26], which conjectured a lower bound of $\tilde\Omega(N^{1-2/k})$." They prove, in the NONADAPTIVE model, a tight $\Theta_k(N^{1-2/k})$ bound for even $k\ge4$, and for odd $k\ge5$ only the gap $\Omega_k(N^{1-2/(k-1)})\le\cdot\le O_k(N^{1-2/k})$; for $k=3$ they give a polylogarithmic-query nonadaptive algorithm, which DISPROVES the conjectured bound at $k=3$. Allowing ADAPTIVITY, they prove only a lower bound $\Omega(N^{1/4})$ for every $k\ge4$, so the adaptive form of Ji et al.'s ([JLS+26], FOCS 2026) conjectured $\tilde\Omega(N^{1-2/k})$ bound remains open for $k\ge4$ (the $k=3$ case is refuted and is excluded here). This problem is from the same paper as site entry CS-F-QC-0098, which asks the separate open question of closing the odd-$k\ge5$ NONADAPTIVE upper-bound gap; the present record is the adaptive randomized LOWER bound and is a distinct question. arXiv searches (including a title query) and a web search in December 2026 found no resolution.

## Sources

- [Exponential quantum-classical query separations for cyclic Forrelation](https://arxiv.org/abs/2610.41694)

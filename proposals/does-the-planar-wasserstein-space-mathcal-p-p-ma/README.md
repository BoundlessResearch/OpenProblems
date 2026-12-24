# Does the planar Wasserstein space $(\mathcal P_p(\mathbb R^2),W_p)$, equivalently the space of persistence diagrams with $W_p$, coarsely embed into Hilbert space for $1\le p\le2$?

## Question

For $p\ge1$ let $\mathcal P_p(\mathbb R^2)$ be the set of Borel probability measures on $\mathbb R^2$ with finite $p$-th moment, with the metric $W_p(\mu,\nu)=\bigl(\inf_\gamma\int|x-y|^p\,d\gamma(x,y)\bigr)^{1/p}$. The infimum is over couplings $\gamma$ of $\mu$ and $\nu$. A map $f$ into a Hilbert space $H$ is a coarse embedding if there are functions $\rho_1,\rho_2$ with $\rho_1$ nondecreasing, $\rho_1(t)\to\infty$, and $\rho_1(W_p(\mu,\nu))\le\|f(\mu)-f(\nu)\|\le\rho_2(W_p(\mu,\nu))$. For which $p\in[1,2]$ does $(\mathcal P_p(\mathbb R^2),W_p)$ admit a coarse embedding into a Hilbert space? In particular, does it admit one for every $p\in[1,2]$?

## Known

Pritchard and Weighill (arXiv:2307.12884v2, abstract and Section 3) write that whether coarse embeddings exist for the $p$-Wasserstein distance with $1\le p\le2$ "remains an open question for the space of persistence diagrams and for Wasserstein space on the plane". They prove that, for each $p$, the space of persistence diagrams with the $p$-Wasserstein metric coarsely embeds into Hilbert space if and only if $(\mathcal P_p(\mathbb R^2),W_p)$ does. For $p>1$ they also show that the two spaces are both $1/p$-snowflake universal or both not. Known negative results include Andoni, Naor and Neiman ($\mathcal P_p(\mathbb R^3)$ is $1/p$-snowflake universal and does not coarsely embed into Hilbert space for $p>1$), Bubenik and Wagner (persistence diagrams with the bottleneck distance) and Wagner (arXiv:1910.13935, persistence diagrams with $p>2$). The case of $\mathbb R^2$ with $p=1$ is singled out as open and important for stability results. Related work: Majhi, Mitra and Virk (arXiv:2611.12866, November 2026) build coarse embeddings for diagrams with a bounded number of points and prove non-embeddability for some multiparameter modules, but they do not treat the full space of diagrams. arXiv searches in December 2026 (titles "coarse" with "Wasserstein"; abstracts "persistence diagrams" with "coarse embedding"; authors Pritchard and Weighill) and a web search found no resolution. The Lean `Goal` asks for every $p\in[1,2]$ at once, so a negative answer for any single $p$ in the range disproves it. The per-$p$ question is `GoalAt p`.

## Sources

- [Coarse embeddability of Wasserstein Space and the Space of Persistence Diagrams](https://arxiv.org/abs/2307.12884)
- [Coarse Embeddings Beyond Doubling: Persistence Diagrams and Multiparameter Modules](https://arxiv.org/abs/2611.12866)

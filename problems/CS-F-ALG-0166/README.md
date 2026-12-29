# Constant-Factor Treedepth Approximation in Subquadratic-Exponential Parameterized Time

## Question

Does there exist a constant $\alpha \ge 1$ and an $\alpha$-approximation algorithm for graph treedepth $\mathrm{td}(G)$ that runs on $n$-vertex graphs $G$ in time $2^{o(\mathrm{td}(G)^2)} \cdot n^c$ for some fixed constant $c \in \mathbb{N}$?

Formally, given a simple undirected graph $G = (V, E)$ with $n = |V|$ vertices, $\mathrm{td}(G)$ is the minimum depth of a rooted *elimination forest* $F$ on $V$ such that every edge $uv \in E$ joins an ancestor-descendant pair in $F$. Can an algorithm compute an estimate (or witnessing elimination forest of depth) within $[\mathrm{td}(G), \alpha \cdot \mathrm{td}(G)]$ in $2^{o(\mathrm{td}(G)^2)} \cdot n^c$ time?

## Known

- Pilipczuk (*Graph classes through the lens of logic*, `arXiv:2501.04166v1`, Section 3.1.1 *Treedepth*, p. 16) observes that depth-first search gives a $2^{\mathrm{td}(G)}$-approximation in linear time and Reidl et al. (`arXiv:1401.7540v4`) compute exact treedepth in $2^{O(\mathrm{td}(G)^2)} \cdot n$ time (also in polynomial space via Nadara, Pilipczuk, and Smulewicz), writing verbatim: *"Obtaining a constant-factor approximation algorithm running in time $2^{o(\mathrm{td}(G)^2)}\cdot n^c$, for any constant $c\in \mathbb{N}$, remains a notorious open problem."*
- Bonnet, Neuen, and Sokołowski (*Treedepth Inapproximability and Exponential ETH Lower Bound*, `arXiv:2507.13818v1`, July 2025) proved that $1.0003$-approximating treedepth is $\mathrm{NP}$-hard and that any $(1+\delta)$-approximation requires time $2^{\Omega(n/\log^c n)}$ under ETH, while the best polynomial-time approximation remains $O(\mathrm{OPT}\log^{3/2}\mathrm{OPT})$.
- Bergougnoux, Chekan, and Stamoulis (*A Logic-based Algorithmic Meta-Theorem for Treedepth: Single Exponential FPT Time and Polynomial Space*, SODA 2026 / `arXiv:2510.19793v2`, updated October 2026, Section 1) explicitly reaffirm that it remains *"a major open question whether one can obtain a constant-factor approximation of treedepth in time $2^{o(\mathrm{td}^2)}n^{O(1)}$."*

## Sources

- **Primary source:** Michał Pilipczuk (2025), *Graph classes through the lens of logic*, `arXiv:2501.04166v1`, Section 3.1.1 ([arXiv:2501.04166](https://arxiv.org/abs/2501.04166)).
- **Follow-up confirmations:** Édouard Bonnet, Daniel Neuen, and Marek Sokołowski (2025), *Treedepth Inapproximability and Exponential ETH Lower Bound* ([arXiv:2507.13818](https://arxiv.org/abs/2507.13818)); Benjamin Bergougnoux, Vera Chekan, and Giannos Stamoulis (SODA 2026 / 2026), *A Logic-based Algorithmic Meta-Theorem for Treedepth: Single Exponential FPT Time and Polynomial Space* ([arXiv:2510.19793](https://arxiv.org/abs/2510.19793)).

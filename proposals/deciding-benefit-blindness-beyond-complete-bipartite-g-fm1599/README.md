# Deciding Benefit-Blindness Beyond Complete Bipartite Graphs Under Death-Birth Updating

## Question

Characterize which connected graphs $G$ outside the family of complete bipartite graphs $K_{a, b}$ are blind to benefits under pure death-Birth updating with accumulated donation-game payoffs, and determine an efficient graph-theoretic or algorithmic decision procedure for recognizing benefit-blind graphs.

## Known

Consider evolutionary game dynamics on a finite simple connected undirected graph $G = (V, E)$ with $N = |V|$ vertices and two strategies -- cooperator ($C$) and defector ($D$) -- playing the donation game with benefit $b > 0$ and cost $c > 0$ ($b > c > 0$) under **accumulated payoffs**. Each cooperator pays cost $c$ per neighbor and confers benefit $b$ to each neighbor, so the total payoff $\pi_{i}$ of vertex $i$ is the sum of payoffs received from all adjacent vertices, and its fitness at selection strength $w \ge 0$ is $f_{i} = 1 - w + w \pi_{i}$.

Under **$\delta$-mixed updating** ($\delta \in [0, 1]$), each discrete time step independently executes a **death-Birth (dB)** step with probability $\delta$ (a uniformly random vertex dies, and its neighbors compete for the vacancy with probabilities proportional to their fitnesses) and a **Birth-death (Bd)** step with probability $1 - \delta$ (a vertex reproduces with probability proportional to its fitness across the entire population and replaces a uniformly random neighbor). Pure dB updating corresponds to $\delta = 1$ and pure Bd updating to $\delta = 0$.

For any initial mutant vertex $v \in V$ (or initial placement distribution $\mu$ on $V$), let $\rho_{C}^{v}(w; b, c)$ denote the fixation probability of a single cooperator placed at $v$ in an otherwise all-defector population. A graph $G$ is **blind to benefits** (Sections 3.2 and 4 of `arXiv:2612.17061v1`) if, under pure dB updating ($\delta = 1$), the weak-selection derivative
$$\left.\frac{d\rho_{C}^{v}(w; b, c)}{dw}\right|_{w=0}$$
is independent of the benefit parameter $b$ for every initial vertex $v \in V$.

Brewster proves that on the star graph $S_{N} = K_{1, n}$ ($n = N - 1 \ge 2$), pure dB updating is blind to benefits (Theorem 1: $\left.\frac{d\rho_{C}^{\mathrm{hub}}}{dw}\right|_{w=0} = -\frac{c(n-1)}{4(n+1)}$ and $\left.\frac{d\rho_{C}^{\mathrm{leaf}}}{dw}\right|_{w=0} = -\frac{3c(n-1)}{4n(n+1)}$), and pure Bd updating also never favors cooperation (Theorem 3), whereas $\delta$-mixed updating with $t := (1 - \delta) n$ unlocks cooperation on large stars whenever $b/c > 2t + 8 + 4/t$ (Theorem 5, Corollaries 6-8), reaching minimum critical ratio $8 + 4\sqrt{2} \approx 13.66$ at $t = \sqrt{2}$. Moreover, every complete bipartite graph $K_{a, b}$ is blind to benefits under pure dB updating (all neighbors of any dying vertex share the same neighborhood and therefore receive identical benefit), while adding even a single edge between two leaves of a star breaks benefit-blindness.

Primary source open-problem quote: > "The second open question is how to decide whether a graph outside the complete bipartite graphs is blind to benefits."

## Sources

- [Mixed updating unlocks cooperation on star graphs (arXiv:2612.17061)](https://arxiv.org/abs/2612.17061)

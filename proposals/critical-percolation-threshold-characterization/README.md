# Critical Percolation Threshold Characterization for Oriented Percolation MDPs

## Question

Let $I \subset \mathbb{Z}^d$ be a finite nonempty set of moves defining an *oriented* Percolation Markov Decision Process (PMDP) on $\mathbb{Z}^d$, meaning that there exists $u \in \mathbb{R}^d$ with $\langle u, i \rangle > 0$ for all $i \in I$ (or equivalently $0$ does not lie in the convex hull of $I$). At each site $z \in \mathbb{Z}^d$, an environment assigns a $\mathrm{Bernoulli}(p)$ payoff independently in space, and a decision maker who observes the entire realization $\omega$ moves from $z_m$ to $z_{m+1} = z_m + i_m$ ($i_m \in I$) to maximize the long-run average payoff $\gamma_n^\omega(z, \sigma) = \frac{1}{n} \sum_{m=1}^n g_\omega(z_m)$.

Conjecture 7.1 of González García and Vigeral (`arXiv:2609.19905v2`, Section 7, Point 3):
For any oriented PMDP with $\mathrm{Bernoulli}(p)$ payoffs and $p \in [0, 1]$, is it true that
$$
v_\infty(p) = 1 \quad \text{if and only if} \quad p \ge p_c^*,
$$
where $v_\infty(p)$ denotes the deterministic uniform value of the PMDP and $p_c^*$ is the critical parameter of an associated oriented percolation process defined on the same transition graph of the decision process?

## Known

- **Existence of deterministic uniform value and stationary optimal strategies**: For oriented (as well as controllable) PMDPs with bounded i.i.d. payoffs, González García and Vigeral (`arXiv:2609.19905v2`) prove that the $n$-stage value $v_n(z)$ converges almost surely to a deterministic constant $v_\infty$ independent of the initial state, that the uniform value $v_\infty$ exists, and that there exists a $0$-optimal stationary strategy $\sigma^*$.
- **Classical 2D oriented percolation case and 1D approximations**: When $d = 2$ and $I = \{e_1, e_2\}$, the PMDP corresponds to standard oriented Bernoulli site percolation on $\mathbb{Z}^2$; the authors prove $v_\infty(p) = 1$ if and only if $p \ge p_c$ (with $p_c \approx 0.644700185$ from series-expansion estimates) and construct a sequence of 1D PMDPs with action set $\{1, m\}$ whose uniform values converge to the 2D value.
- **Solved 1D examples and non-canonical simulations**: For Bernoulli$(p)$ vertex payoffs in $d = 1$, they explicitly solve the action sets $\{1, 2\}$ ($v_\infty(p) = 2p - p^2$), $\{2, 3\}$, and $\{1, 3\}$, as well as an edge-payoff model, and present numerical simulations on $\mathbb{Z}^2$ with step set $\{e_1, e_2, 2e_1\}$ exhibiting a sharp transition to $v_\infty(p) = 1$.
- **Status through December 2026**: `arXiv:2609.19905v2` (updated November 2026; HAL `hal-05752370v1`), building on Sepúlveda and Ziliotto (`arXiv:2408.13796v1`) and Garnier and Ziliotto (`arXiv:2110.12227v2`), leaves Conjecture 7.1 open for general oriented PMDPs; no proof or counterexample was found through December 2026.

In the primary source ([arXiv:2609.19905](https://arxiv.org/abs/2609.19905)), the authors state verbatim: "First, we address general asymptotic control-theoretic questions by proving the existence of the uniform value and 0-optimal strategies."

## Sources

- Melissa González García and Guillaume Vigeral, *Percolation Markov Decision Processes*, [`arXiv:2609.19905v2`](https://arxiv.org/abs/2609.19905) (November 2026; HAL `hal-05752370`; Section 4, Section 5, and Section 7 Perspectives Point 3, Conjecture 7.1).
- Avelio Sepúlveda and Bruno Ziliotto, *The game behind oriented percolation*, [`arXiv:2408.13796v1`](https://arxiv.org/abs/2408.13796) (August 2024).
- Guillaume Garnier and Bruno Ziliotto, *Percolation games*, [`arXiv:2110.12227v2`](https://arxiv.org/abs/2110.12227) (December 2021).

# Linear Multiplicative Bound on the Equitable Chromatic Number of Connected Block Graphs

## Question

An **equitable $q$-coloring** of a finite simple graph $G = (V, E)$ is a proper vertex coloring with $q \ge 1$ colors in which every two color classes differ in size by at most $1$ (equivalently, each class has size $\lfloor |V|/q \rfloor$ or $\lceil |V|/q \rceil$). The **equitable chromatic number** $\chi_{=}(G)$ is the least $q$ admitting such a coloring. A graph $G$ is a **block graph** if every $2$-connected component (block) of $G$ is a clique—equivalently, if $G$ is chordal (has no induced cycle of length $\ge 4$) and diamond-free (has no induced $K_4 - e$).

Define the parameter
$$L(G) = \max\!\left\{\omega(G),\; \left\lceil \frac{|V(G)| + 1}{\alpha_{\min}(G) + 1} \right\rceil\right\},$$
where $\omega(G)$ is the clique number of $G$ and $\alpha_{\min}(G) = \min_{v \in V(G)} \max\{|I| : I \text{ independent},\; v \in I\}$. Every graph satisfies $\chi_{=}(G) \ge L(G)$, and Dybizbański, Furmańczyk, and Mkrtchyan (*Discrete Appl. Math.* 354, 2024) conjectured that every block graph satisfies $\chi_{=}(G) \le L(G) + 1$. Lauri (`arXiv:2608.14517`, Aug 2026) disproved that gap-one conjecture by constructing connected block graphs $G_{d,k}$ with $\chi_{=}(G_{d,k}) - L(G_{d,k}) = d$ arbitrarily large.

**Open Problem (`arXiv:2608.14517v1`, Section 3, p. 5):** Does there exist an absolute constant $C > 0$ such that every connected block graph $G$ satisfies $\chi_{=}(G) \le C \cdot L(G)$?

## Known

- **Universal lower bound:** Every finite simple graph $G$ satisfies $\chi_{=}(G) \ge L(G)$ (`arXiv:2608.14517`, Section 1): $\chi_{=}(G) \ge \omega(G)$ is immediate, and placing a vertex $v$ realizing $\alpha_{\min}(G)$ into one color class forces that class to have size at most $\alpha_{\min}(G)$ and all other $q-1$ classes to have size at most $\alpha_{\min}(G) + 1$, giving $|V(G)| \le q(\alpha_{\min}(G) + 1) - 1$.
- **Disproof of $\chi_{=}(G) \le L(G) + 1$:** Lauri (`arXiv:2608.14517v1`, Theorem 1 & Theorem 2) constructs connected block graphs $G_{d,k}$ ($d \ge 2$, $k \ge 4d - 1$) with $L(G_{d,k}) = k$ and $\chi_{=}(G_{d,k}) = k + d$, proving that the additive gap $\chi_{=}(G) - L(G)$ is unbounded on connected block graphs; the conjecture fails even with a non-isolated single vertex / connected block graphs, while yielding $\chi_{=}(G_{d,k})/L(G_{d,k}) \le 1 + d/(4d-1) \le 5/4$ on Lauri's family (`arXiv:2608.14517v1`, Section 3).
- **Algorithmic context:** Equitable $q$-coloring is $\mathrm{W}[1]$-hard on block graphs parameterized by $q$ (Gomes, Guedes, and dos Santos, 2020/2024).

In the primary source ([arXiv:2608.14517](https://arxiv.org/abs/2608.14517)), the authors state verbatim: "Math. 354 (2024), 15--28) conjectured that every block graph $G$ satisfies $L(G)\leq\chi_{=}(G)\leq L(G)+1$, where $\chi_{=}(G)$ is the equitable chromatic number of $G$."

## Sources

- Juho Lauri, "A disproof of a gap-one conjecture for the equitable chromatic number of block graphs", [arXiv:2608.14517](https://arxiv.org/abs/2608.14517), Aug 14, 2026, Sections 1, 2, and 3.
- Janusz Dybizbański, Hanna Furmańczyk, and Vahan Mkrtchyan, "Equitable coloring of block graphs", *Discrete Applied Mathematics* 354:15–28, 2024 (`arXiv:2402.05289`).

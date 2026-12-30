# No-Tree Conjecture for Swap Equilibria under Extreme Vertex Destruction

## Question

In the vertex destruction network formation game on $n$ players, an extreme destroyer attacks a vertex chosen uniformly at random from the set $V_{\max}(G)$ of *max-sep* vertices (vertices $u$ maximizing the number $\operatorname{sep}_G(u)$ of ordered vertex pairs disconnected by removing all edges incident to $u$). Each player $v$ seeks to minimize its expected number $C_G(v) = \frac{1}{|V_{\max}(G)|}\sum_{u \in V_{\max}(G)} \operatorname{rel}_G(u, v)$ of unreachable other players (with cost $\infty$ if $G$ is disconnected), under single-edge swaps $G + (a, b, c)$ and single-edge removals $G - ab$.

For sufficiently large $n$ ($n = \Omega(1)$), is it true that no tree on $n$ vertices can be a swap equilibrium (SE) under extreme vertex destruction?

## Known

- Kliemann, Sheykhdarabadi, and Srivastav (2017, Theorem 5 / Section 8) proved that for $n \ge 8$, there is no tree SE under extreme vertex destruction having only one max-sep vertex ($n_{\max} = 1$).
- In contrast, under the *uniform* vertex destroyer (which selects a vertex uniformly at random among all $n$ vertices), every SE graph is either $2$-connected or a tree (in fact a star, giving $O(n)$ social cost).
- For extreme vertex destruction, the authors constructed a family of SE graphs (a clique of size $t \ge 4$ with attached paths of length $k \le 4t - 5$) achieving super-linear social cost $\Omega(n^{3/2})$, while leaving open whether any tree SE exists for $n_{\max} \ge 2$ and large $n$ (for $n = 3$, the path $P_3$ is a tree SE).

In the primary source ([arXiv:1611.05656](https://arxiv.org/abs/1611.05656)), the authors state verbatim: "We conjecture that this result can be generalized, in particular we conjecture that there is no SE that is a tree."

## Sources

- Lasse Kliemann, Elmira Shirazi Sheykhdarabadi, and Anand Srivastav (2017), *Swap Equilibria under Link and Vertex Destruction*, Games 8(1), 14 ([doi:10.3390/g8010014](https://doi.org/10.3390/g8010014)), Section 2.2, Conjecture (ii).
- Lasse Kliemann, Elmira Shirazi Sheykhdarabadi, and Anand Srivastav (2016), *Swap Equilibria under Link and Vertex Destruction* ([arXiv:1611.05656v1](https://arxiv.org/abs/1611.05656)), Abstract and Section 1.

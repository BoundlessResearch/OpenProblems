# Equitable 4- and 5-Coloring of Outerplanar Graphs under Local Independence Bound

## Question

A proper $s$-coloring of an $n$-vertex graph $G$ is *equitable* if every color class has size $\lfloor n / s \rfloor$ or $\lceil n / s \rceil$. For each vertex $v \in V(G)$, let $\alpha_v(G)$ denote the maximum size of an independent set in $G$ containing $v$. A necessary condition for $G$ to admit an equitable $s$-coloring is that $\min_{v \in V(G)} \alpha_v(G) \ge \lfloor |G| / s \rfloor$.

**Open Problem (`arXiv:2509.16123v2`, Conjecture 1):** Fix $s \in \{4, 5\}$. If $G$ is outerplanar and $\min_{v \in V(G)} \alpha_v(G) \ge \lfloor |G| / s \rfloor$, must $G$ admit an equitable $s$-coloring?

## Known

From the source abstract (arXiv:2509.16123):

> "A proper $s$-coloring of an $n$-vertex graph is \emph{equitable} if every color class has size $\lfloor n/s\rfloor$ or $\lceil n/s\rceil$."


- When $G$ is a tree and $s \ge 3$, the condition $\min_{v \in V(G)} \alpha_v(G) \ge \lfloor |G| / s \rfloor$ is both necessary and sufficient for an equitable $s$-coloring; Kierstead, Kostochka, and Xiang asked whether this sufficiency extends to all outerplanar graphs.
- Cranston and Mahmoud (`arXiv:2509.16123v2`, Sep 2025) resolved the question for all $s \notin \{4, 5\}$: the answer is **no** when $s = 3$ and **yes** for every $s \ge 6$.
- In the appendix of `arXiv:2509.16123v2`, Cranston and Mahmoud further showed that if the conjecture holds for $s = 4$, then it also holds for $s = 5$.

## Sources

- Daniel W. Cranston and Reem Mahmoud, "Equitably Coloring Planar and Outerplanar Graphs", [arXiv:2509.16123v2](https://arxiv.org/abs/2509.16123), Sep 2025, Conjecture 1.

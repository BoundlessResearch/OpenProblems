# Existence of Graphs Strongly ℓ-Walk-Regular for Exactly One ℓ ≠ 3

## Question

For an integer $\ell \ge 2$, a finite simple undirected graph $G = (V, E)$ is called **strongly $\ell$-walk-regular** if the number of walks of length $\ell$ from $u$ to $v$ depends only on whether $u = v$, $\{u, v\} \in E$, or $u \neq v$ with $\{u, v\} \notin E$. Does there exist a finite simple graph $G$ and an integer $\ell \ge 2$ with $\ell \neq 3$ such that $G$ is strongly $\ell$-walk-regular and is not strongly $\ell'$-walk-regular for any other integer $\ell' \ge 2$ ($\ell' \neq \ell$)?

## Known

- In *Strongly walk-regular graphs* (*J. Combin. Theory Ser. A* 120(4):803–810, 2013 / `arXiv:1208.3067v2`), Edwin R. van Dam and Gholamreza R. Omidi classify all strongly $\ell$-walk-regular graphs into empty graphs, disjoint unions of equal-order complete graphs, connected strongly regular graphs, disjoint unions of equal-size complete bipartite graphs and isolated vertices (strongly $\ell$-walk-regular for every odd $\ell$), and connected regular graphs with four distinct eigenvalues.
- Van Dam and Omidi prove that a connected regular four-eigenvalue graph cannot be strongly $\ell$-walk-regular for even $\ell$; if $\theta_1 + \theta_2 + \theta_3 = 0$ among its non-valency eigenvalues, it is strongly $\ell$-walk-regular for every odd $\ell$, whereas every other connected regular four-eigenvalue graph is strongly $\ell$-walk-regular for at most one odd $\ell$.
- Infinite families exist that are uniquely strongly $3$-walk-regular (for example, $3$-clique extensions of conference graphs, the Perkel graph, $H(3,3)$, and the line graph of the Fano plane's incidence graph). For $\ell > 3$, van Dam and Omidi note algebraic non-integer eigenvalue triples for $\ell = 5$ (such as $5, \frac{1}{2}(-3 \pm \sqrt{281})$) without known graph realizations. Kiermaier, Kurz, Solé, Stoll, and Wassermann (`arXiv:2012.06160v3`, 2022) proved via algorithmic arithmetic geometry that the corresponding degree-$(\ell-2)$ eigenvalue curves have no nontrivial rational solutions for $\ell = 5$ and $\ell = 7$, leaving irrational eigenvalues and all odd $\ell \ge 9$ open.

In the primary source ([arXiv:1208.3067](https://arxiv.org/abs/1208.3067)), the authors state verbatim: "It however remains open whether there are any graphs that are strongly $\ell$-walk-regular for only one particular $\ell$ different from 3."

## Sources

- Edwin R. van Dam and Gholamreza R. Omidi (2013), *Strongly walk-regular graphs*, *Journal of Combinatorial Theory, Series A* 120(4):803–810 ([arXiv:1208.3067v2](https://arxiv.org/abs/1208.3067)), Abstract and Section 4.
- Michael Kiermaier, Sascha Kurz, Patrick Solé, Michael Stoll, and Alfred Wassermann (2022), *On strongly walk regular graphs, triple sum sets and their codes* ([arXiv:2012.06160v3](https://arxiv.org/abs/2012.06160)).

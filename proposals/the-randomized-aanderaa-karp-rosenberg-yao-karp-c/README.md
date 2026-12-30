# The randomized Aanderaa–Karp–Rosenberg (Yao–Karp) conjecture: is $R_{1/3}(f)=\Omega(n^2)$ for every nontrivial monotone graph property?

## Question

A graph property on vertex set $\{1,\dots,n\}$ is a Boolean function of the $\binom n2$ adjacency bits that is invariant under relabeling the vertices; it is monotone if adding edges never changes its value from $1$ to $0$, and nontrivial if it is neither constantly $0$ nor constantly $1$. Let $R_{1/3}(f)$ be the minimum, over randomized edge-query decision trees that compute $f$ with error at most $1/3$ on every input graph, of the worst-case number of edge queries. Is it true that $R_{1/3}(f)=\Omega(n^2)$ for every nontrivial monotone graph property $f$ on $n$ vertices?

## Known

Sun (arXiv:2612.06110v1, 3 Dec 2026) states the conjecture $R(f)=\Omega(n^2)$ for every nontrivial monotone graph property and proves only the improved lower bound $R(f)=\Omega(n^{7/5})$, superseding Hajnal's earlier $\Omega(n^{4/3})$ bound; the full quadratic conjecture is left open. (For zero-error complexity $R_0(f)$ the best bound is Chakrabarti–Khot's $\Omega(n^{4/3}(\log n)^{1/3})$.) This randomized version is distinct from the deterministic evasiveness conjecture $D(f)=\binom n2$ (site entry CS-F-CPLX-0002), for which the best bound is $\Omega(n^2)$ (Rivest–Vuillemin / Kleitman–Kwiatkowski), and from the Saks–Wigderson read-once-formula question. No 2025–2026 resolution of the randomized conjecture is recorded (arXiv/web searches for "randomized Aanderaa–Karp–Rosenberg", "Yao–Karp conjecture", "monotone graph property randomized query"); known work gives only the quantum version and $\Omega(n^{4/3})$-type bounds.

## Sources

- [An $\Omega(n^{7/5})$ Randomized Query Lower Bound for Monotone Graph Properties](https://arxiv.org/abs/2612.06110)

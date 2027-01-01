# Combinatorial Characterization of Approximate Differentially Private PAC Learnability for Total Multiclass and k-List Concept Classes

## Question

1. **Multiclass Combinatorial Characterization**: Identify a necessary and sufficient combinatorial dimension $\Phi(\mathcal{C}) \in \mathbb{N} \cup \{\infty\}$ (defined purely in terms of finite projections or tree/graph shattering patterns of $\mathcal{C}$) such that a total multiclass concept class $\mathcal{C} \subseteq \mathcal{Y}^{X}$ with an arbitrary (possibly countably infinite) label space $\mathcal{Y}$ is approximately differentially privately PAC learnable if and only if $\Phi(\mathcal{C}) < \infty$. Determine whether the optimal private PAC sample complexity on finite $N$-point domains with $\mathrm{LD}(\mathcal{C}) = 2$ exhibits a sharp dichotomy between $O_{\alpha, \beta, \varepsilon}(1)$ and $\Theta(\log N)$ or allows intermediate domain-dependent growth rates.
2. **$k$-List Combinatorial Characterization**: For every integer $k \ge 2$, identify a necessary and sufficient combinatorial characterization of approximate differentially private PAC $k$-list learnability for total concept classes $\mathcal{C} \subseteq \mathcal{Y}^{X}$ with $|\mathcal{Y}| \ge k + 1$ that strictly refines $\max(\mathrm{LD}_{k}(\mathcal{C}), \mathrm{MD}_{k}(\mathcal{C})) < \infty$ and separates private $k$-list learnable classes from the separated-clique random-graph obstruction $\mathcal{C}_{k}$ of Theorem 4.

## Known

For a domain $X$ and label space $\mathcal{Y}$, a total concept class $\mathcal{C} \subseteq \mathcal{Y}^{X}$ is **approximately privately PAC learnable** if there exist a randomized learner $F$, a fixed $0 < \varepsilon \le 1$, and a negligible function $\delta(n) = n^{-\omega(1)}$ such that $F$ is $(\varepsilon, \delta(n))$-differentially private on every sample of size $n$ and $(\alpha, \beta)$-PAC accurate on all realizable distributions for every $\alpha, \beta \in (0, 1)$ at all sufficiently large $n$. For binary and bounded-label-space total classes, approximate private PAC learnability is equivalent to finite Littlestone dimension $\mathrm{LD}(\mathcal{C}) < \infty$ (Alon et al., JACM 2022; Bun-Livni-Moran, FOCS 2020; Jung-Kim-Tewari, NeurIPS 2020).

In `arXiv:2612.36889v1`, Moran, Shlimovich, and Yan resolve the long-standing equivalence question beyond bounded label spaces using separated cliques in random graphs $G(N, 1/2)$ satisfying a $(k, \nu)$-uniform-patterns property (Property 1):
- **Theorem 2 (Total Multiclass)**: Every total multiclass concept class with $\mathrm{LD}(\mathcal{C}) \le 1$ is approximately privately PAC learnable even over an infinite label space, whereas there exists a total multiclass class $\widetilde{\mathcal{H}}$ with $\mathrm{LD}(\widetilde{\mathcal{H}}) = 2$ on a countably infinite label space that is **not** approximately privately PAC learnable.
- **Theorem 4 (Total $k$-List Learning)**: For every list size $k \ge 2$, there exists a total concept class $\mathcal{C}_{k}$ on a countable domain with $k + 1$ labels satisfying $\mathrm{LD}_{k}(\mathcal{C}_{k}) = \mathrm{MD}_{k}(\mathcal{C}_{k}) = 1$ (both the $k$-Littlestone dimension and the $k$-monotone dimension equal $1$), yet $\mathcal{C}_{k}$ is **not** approximately privately PAC $k$-list learnable.

Because finite Littlestone dimension is necessary (Fioravanti et al., FOCS 2024) yet no longer sufficient at $\mathrm{LD} = 2$ for unbounded-label multiclass learning, and finite $\mathrm{LD}_{k}$ and $\mathrm{MD}_{k}$ are necessary (Hanneke et al., COLT 2025) yet no longer sufficient at $\mathrm{LD}_{k} = \mathrm{MD}_{k} = 1$ for $k$-list learning, the exact combinatorial characterization of approximate differentially private PAC learnability in both total settings is now open.

## Sources

- [Separating Online and Private Learnability Using Random Graphs (arXiv:2612.36889)](https://arxiv.org/abs/2612.36889)

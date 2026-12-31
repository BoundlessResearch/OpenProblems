# Polynomial-Time Termination of Weak Bipartization on Sparse Weighted Random Intersection Graphs G_{n,n,c/n} for c >= 1

## Question

Let $G(V, E, R^T R)$ be a weighted random intersection graph drawn from the $G_{n, m, p}$ model with $|V| = n$ vertices, $m = n$ labels, and an $m \times n$ matrix $R$ of i.i.d. $\mathrm{Bernoulli}(p)$ entries where $p = c/n$ for a constant $c \ge 1$ (treating $G$ as the multigraph $\bigcup_{\ell \in [m]}^+ K^{(\ell)}$ of cliques $K^{(\ell)}$ induced by label sets $L_\ell = \{v \in V : R_{\ell, v} = 1\}$).

In **Algorithm 2 (Intersection Graph Weak Bipartization)** of Nikoletseas, Raptopoulos, and Spirakis (ISAAC 2021):
1. For each $\ell \in [m]$, sample a random maximal matching $M^{(\ell)}$ of $K^{(\ell)}$, and set $G^{(b)} = \bigcup_{\ell \in [m]}^+ M^{(\ell)}$.
2. While the set $C_{\mathrm{odd}}(G^{(b)})$ of odd cycles containing at least one label $\ell$ with $|L_\ell| \ge 3$ is nonempty, select $\sigma \in C_{\mathrm{odd}}(G^{(b)})$ and a label $\ell$ in $\sigma$ with $|L_\ell| \ge 3$, and replace $M^{(\ell)}$ in $G^{(b)}$ by a new random maximal matching of $K^{(\ell)}$.

**Conjecture 14 (ISAAC 2021):** For $m = n$ and $p = c/n$ with any constant $c \ge 1$, does Algorithm 2 terminate in polynomial time with high probability over the choices of $R$ (and does polynomial-time termination also hold when $m = n$ and $p = \omega(1/n)$)?

## Known

From the source abstract (arXiv:2009.01567):

> "Let $V$ be a set of $n$ vertices, ${\cal M}$ a set of $m$ labels, and let $\mathbf{R}$ be an $m \times n$ matrix of independent Bernoulli random variables with success probability $p$."


- **Correctness upon termination (Nikoletseas, Raptopoulos, and Spirakis, ISAAC 2021, Theorem 11):** For $m = n$ and $p = c/n$ with any constant $c > 0$, with high probability over $R$, whenever Algorithm 2 terminates on $G$, its output $G^{(b)}$ (which retains only $0$-strong odd cycles formed by size-2 labels) can be used to construct a 2-coloring $x^{(\mathrm{disc})} \in \arg\min_{x \in \{\pm 1\}^n} \mathrm{disc}(\Sigma, x)$ minimizing the discrepancy of the set system $\Sigma$ with incidence matrix $R$, which simultaneously achieves $\mathrm{Cut}(G, x^{(\mathrm{disc})}) = \mathrm{Max\text{-}Cut}(G)$.
- **Subcritical termination proof for $c < 1$ (ISAAC 2021, Theorem 12):** When $m = n$ and $p = c/n$ for any constant $0 < c < 1$, closed vertex-label sequences in $C_{\mathrm{odd}}(G^{(b)})$ are label-disjoint and fewer than $\log n$ in number with high probability, so Algorithm 2 terminates in $O((n + \sum_{\ell \in [m]} |L_\ell|)\log n)$ time with high probability. Extending this termination bound to $c \ge 1$ (Conjecture 14) and $p = \omega(1/n)$ remains open as of late 2026.
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`tc1359_weak_bipartization_conjecture14_open`) replaces the randomized matching replacements of Algorithm 2 with a deterministic `WeakBipartDynamics` system and substitutes a single-matrix `bernoulliWeight` check for the $\mathrm{Bernoulli}(p)$ product measure over $m \times n$ matrices $R$.

## Sources

- Sotiris Nikoletseas, Christoforos Raptopoulos, and Paul Spirakis, *MAX CUT in Weighted Random Intersection Graphs and Discrepancy of Sparse Random Set Systems*, 32nd International Symposium on Algorithms and Computation (ISAAC 2021), LIPIcs Vol. 212, Article 28, pp. 28:1--28:16, DOI [`10.4230/LIPIcs.ISAAC.2021.28`](https://doi.org/10.4230/LIPIcs.ISAAC.2021.28), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol212-isaac2021/LIPIcs.ISAAC.2021.28/LIPIcs.ISAAC.2021.28.pdf), [`arXiv:2009.01567v2`](https://arxiv.org/abs/2009.01567).

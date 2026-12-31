# Is [N, G] Abelian When a Normal Subgroup N Has Minimal G-Invariant Character Degrees {1, p^a}?

## Question

Let $G$ be a finite group and let $N \trianglelefteq G$ be a normal subgroup. The group $G$ acts by conjugation on the set $\mathrm{Irr}(N)$ of irreducible complex characters of $N$. For each $\theta \in \mathrm{Irr}(N)$, the *minimal $G$-invariant character* associated with $\theta$ is the orbit sum
$$\hat{\theta} = \sum_{i=1}^{t_\theta} \theta^{g_i},$$
whose degree is $\hat{\theta}(1) = |\mathrm{Orb}_G(\theta)| \cdot \theta(1) = [G : I_G(\theta)] \cdot \theta(1)$. Let $\mathrm{Mcd}_G(N) = \{\hat{\theta}(1) \mid \theta \in \mathrm{Irr}(N)\}$.

Suppose $\mathrm{Mcd}_G(N) = \{1, p^a\}$ where $p$ is a prime and $a \ge 2$ is an integer. Must the commutator subgroup $[N, G]$ be abelian?

> "Furthermore, it is shown that if these degrees are $\{1, f\}$ for some integer $f$, then either $f$ is a prime power or the commutator subgroup $[N, G]$ is abelian. Whether $[N, G]$ is abelian when $f$ is a prime power remains an open problem. Specifically, we prove that this holds when $f = p$."
> — María José Felipe, Iris Gilabert, and Lucia Sanus, *On degrees of minimal invariant characters* (`arXiv:2606.14333v1`, Abstract and Conjecture B).

The formalization in [FM591.lean](../../Boundless/Problems/Curated/FM591.lean) defines conjugation on class functions [`conjChar`](../../Boundless/Problems/Curated/FM591.lean#L32), the set of minimal $G$-invariant character degrees [`Mcd`](../../Boundless/Problems/Curated/FM591.lean#L40), the open conjecture [`MinimalInvariantCharDegCommutatorAbelian`](../../Boundless/Problems/Curated/FM591.lean#L49), and the abelian-group sanity lemma [`sanity_comm_group_commutator_abelian`](../../Boundless/Problems/Curated/FM591.lean#L57).

## Known

From the source abstract (arXiv:2606.14333):

> "It is well known that finite groups with exactly two character degrees have an abelian derived subgroup and, consequently, are solvable."


- When $N = G$, $\mathrm{Mcd}_G(G) = \mathrm{cd}(G)$ is the ordinary set of irreducible character degrees of $G$; by a classical theorem of Isaacs and Passman (1964), $|\mathrm{cd}(G)| = 2$ implies that $G$ is metabelian (in fact $G'$ is abelian when $\mathrm{cd}(G) = \{1, f\}$ only with exceptions handled by Isaacs–Passman's complete classification of two-degree groups, whereas for minimal invariant characters of normal subgroups the prime-power behavior is subtler).
- Felipe, Gilabert, and Sanus (`arXiv:2606.14333v1`, Jun 2026) proved that if $|\mathrm{Mcd}_G(N)| = 2$, then $N$ is solvable (Theorem A); if $\mathrm{Mcd}_G(N) = \{1, f\}$ with $f > 1$, then either $f$ is a prime power or $[N, G]$ is abelian (Theorem C); and if $f = p$ is prime, then $[N, G]$ is abelian (Theorem D).
- Consequently, the remaining case $f = p^a$ with $a \ge 2$ is equivalent to full Conjecture B of `arXiv:2606.14333v1`, and was reconfirmed open in the authors' follow-up survey `arXiv:2606.20379v1` (Jun 18, 2026).

## Sources

- María José Felipe, Iris Gilabert, and Lucia Sanus, *On degrees of minimal invariant characters*, `arXiv:2606.14333v1` [math.GR], Jun 2026, https://arxiv.org/abs/2606.14333.
- María José Felipe, Iris Gilabert, and Lucia Sanus, *Linking conjugacy classes and minimal invariant characters of normal subgroups*, `arXiv:2606.20379v1` [math.GR], Jun 2026, https://arxiv.org/abs/2606.20379.

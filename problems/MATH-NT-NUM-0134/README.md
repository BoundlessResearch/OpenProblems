# Non-Vanishing of p-adic Artin L-Functions at Non-Zero Integers

## Question

Let $p$ be a prime number, let $k$ be a totally real number field with absolute Galois group $G_k = \operatorname{Gal}(\overline{\mathbb{Q}}/k)$, and let $\chi : G_k \to \overline{\mathbb{Q}}_p$ be a non-trivial irreducible even Artin character of $k$ (meaning $\chi(c) = \chi(1)$ for every complex conjugation $c \in G_k$). Let $L_p(k, \chi, s)$ denote the $p$-adic Artin $L$-function associated with $\chi$, interpolating twisted classical Artin $L$-values at negative integers $m < 0$ via
$$L_p(k, \chi, m) = L^*(k, \chi \omega_p^{m-1}, m) \prod_{v \in P} \operatorname{Eul}_v^*(k, \chi \omega_p^{m-1}, m),$$
where $\omega_p$ is the Teichmüller character and $P$ is the set of places of $k$ lying above $p$.

For every prime $p$, every totally real number field $k$, every non-trivial irreducible even Artin character $\chi \neq 1_k$ of $G_k$, and every non-zero integer $m \in \mathbb{Z} \setminus \{0\}$, is $L_p(k, \chi, m)$ always defined and strictly non-zero?

## Known

In *Conjectures, consequences, and numerical experiments for $p$-adic Artin $L$-functions* (arXiv:1910.07739v2, Section 1, Conjecture 1.3), Rob de Jeu and Xavier-François Roblot formulate this conjecture in five equivalent forms—for $\zeta_{k,p}(m)$ ($m \neq 1$, with a simple pole at $m = 1$) across totally real fields $k$, for $1$-dimensional even Artin characters, and for irreducible even Artin characters over $\mathbb{Q}$ or arbitrary totally real $k$: *"We conjecture that the $p$-adic $L$-function of a non-trivial irreducible even Artin character over a totally real field is non-zero at all non-zero integers."*

While non-vanishing at $m < 0$ holds directly from the interpolation formula, the case $m \ge 1$ remains open in general (the $m = 0$ case is the subject of Gross's conjecture). De Jeu and Roblot prove the conjecture theoretically for certain families (such as $k = \mathbb{Q}$ with $\chi$ of $p$-power order and conductor $p^n$ in Proposition 7.4, and for Teichmüller powers $\omega_p^a$ at regular primes in Lemma 3.4) and verify it numerically across a large corpus of characters over $\mathbb{Q}$ and real quadratic fields. As shown in Section 4, Conjecture 1.3 implies extensions to all positive integers of the Coates–Lichtenbaum conjecture (on the finiteness of twisted étale cohomology / $K$-groups) and Schneider's conjecture, as well as the non-vanishing of $p$-adic syntomic regulators in algebraic $K$-theory.
## Sources

- [Conjectures, consequences, and numerical experiments for p-adic Artin L-functions (de Jeu and Roblot, 2019)](https://arxiv.org/abs/1910.07739)

# Quasi-Isometry Between the Additional Length Complex of Braid Groups and the Curve Complex of the Punctured Disk

## Question

Let $B_n$ ($n \ge 4$) denote the $n$-strand braid group equipped with its classical Garside structure $(B_n, B_n^+, \Delta)$, where $B_n^+$ is the positive braid monoid, $\Delta = \Delta_n$ is the half-twist Garside element, and $\inf(x), \sup(x) \in \mathbb{Z}$ denote the standard Garside infimum and supremum of $x \in B_n$. Call an element $y \in B_n$ *absorbable* if $\inf(y) = 0$ or $\sup(y) = 0$ and there exists $x \in B_n$ such that $\inf(xy) = \inf(x)$ and $\sup(xy) = \sup(x)$.

The **additional length complex** $\mathcal{C}_{AL}(B_n)$ (Definition 2.7 of Calvez and Wiest) is the connected metric graph whose vertex set is $B_n / \langle \Delta \rangle$ and in which two distinct vertices $v = v\Delta^{\mathbb{Z}}$ and $w = w\Delta^{\mathbb{Z}}$ are joined by an edge of length $1$ whenever either:
1. $vm \in w\Delta^{\mathbb{Z}}$ for a nontrivial, non-$\Delta$ simple braid $m$ (Bestvina normal-form complex edges), or
2. $vy \in w\Delta^{\mathbb{Z}}$ for an absorbable element $y \in B_n$.

Let $\mathcal{C}(D_n)$ denote the curve complex of the $n$-times punctured disk $D_n$ (whose vertices are isotopy classes of essential simple closed curves in $D_n$, i.e., enclosing at least $2$ and at most $n-1$ punctures, with edges joining disjoint isotopy classes), and let $\widehat{\mathcal{C}\mathcal{C}}$ be the Masur–Minsky electric space obtained by coning off cosets of stabilizers of the finitely many round simple closed curves in $D_n$. Choosing a base curve $c_0$ and mapping $\widehat{\mathcal{C}\mathcal{C}} \to \mathcal{C}_{AL}(B_n)$ via the identity on Cayley vertices and bounded paths of length at most $9$ on cone edges yields a $9$-Lipschitz $B_n$-equivariant map $\phi : \widehat{\mathcal{C}\mathcal{C}} \to \mathcal{C}_{AL}(B_n)$.

For every $n \ge 4$, is the additional length complex $\mathcal{C}_{AL}(B_n)$ (for the classical Garside structure) quasi-isometric to the curve complex $\mathcal{C}(D_n)$—equivalently, is $\phi : \widehat{\mathcal{C}\mathcal{C}} \to \mathcal{C}_{AL}(B_n)$ a quasi-isometry?

## Known

This conjecture was formulated by Matthieu Calvez and Bert Wiest in *Curve complexes and Garside groups* (`arXiv:1503.02482v2`, Abstract, Section 1, Open Problems 2.19(6), and Section 3.3 Conjecture 3.14). The restriction $n \ge 4$ is essential: for $n = 2$, $B_2 / \langle \Delta^2 \rangle$ (and hence $\mathcal{C}_{AL}(B_2)$) is trivial; for $n = 3$, the only absorbable braids are $\sigma_1^{\pm 1}$ and $\sigma_2^{\pm 1}$, so $\mathcal{C}_{AL}(B_3)$ coincides with Bestvina's normal form complex while $\mathcal{C}(D_3)$ has no disjoint essential curves (Example 3.1).

In the primary paper, Calvez and Wiest prove:
- **Theorem (A) / Theorem 2.12:** For every finite-type Garside group $(G, P, \Delta)$, $\mathcal{C}_{AL}(G)$ is $60$-hyperbolic (uniformly), and left-normal-form paths stay within Hausdorff distance $39$ of geodesics.
- **Theorem (B) / Theorems 3.5 & Proposition 3.4:** For classical $(B_n, B_n^+, \Delta)$ with $n \ge 4$, $\mathcal{C}_{AL}(B_n)$ has infinite diameter, periodic and reducible braids act elliptically, and specific pseudo-Anosov braids act loxodromically.
- **Lemma 3.3 & Section 3.3:** Every $n$-braid ($n \ge 4$) sending a round curve to a round curve is a product of at most $9$ absorbable braids, yielding the Lipschitz map $\phi : \widehat{\mathcal{C}\mathcal{C}} \to \mathcal{C}_{AL}(B_n)$. Because Masur and Minsky showed $\widehat{\mathcal{C}\mathcal{C}}$ is quasi-isometric to $\mathcal{C}(D_n)$, proving Conjecture 3.14 reduces to showing there exists a uniform constant $D > 0$ such that every absorbable braid $y \in B_n$ ($d_{AL}(1, y) = 1$) satisfies $d_{\widehat{\mathcal{C}\mathcal{C}}}(1, y) \le D$ (for instance, is a product of at most $D$ braids fixing round curves).

Later works, including Calvez and Wiest's *On the loxodromic actions of Artin-Tits groups* (`arXiv:1706.08377`), have used $\mathcal{C}_{AL}$ to study generic loxodromicity and hyperbolicity for spherical-type Artin–Tits groups, while the quasi-isometry $\mathcal{C}_{AL}(B_n) \simeq_{\mathrm{QI}} \mathcal{C}(D_n)$ for $n \ge 4$ remains open.

From the abstract of arXiv:1503.02482: "We conjecture that, apart from obvious counterexamples, additional length complexes are always of infinite diameter."

## Sources

- [Curve complexes and Garside groups (Matthieu Calvez and Bert Wiest, arXiv:1503.02482v2, 2015)](https://arxiv.org/abs/1503.02482)
- [On the loxodromic actions of Artin-Tits groups (Matthieu Calvez and Bert Wiest, arXiv:1706.08377, 2017)](https://arxiv.org/abs/1706.08377)

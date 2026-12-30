# Classification of Finite Groups of Order 2n with n Even Admitting a G-Regular 1-Factorization and a Complete Set of Rainbow Spanning Trees

## Question

Let $K_{2n}$ be the complete graph on $2n$ vertices, and let $\mathcal{F}$ be a $1$-factorization of $K_{2n}$—that is, a partition of the edge set $E(K_{2n})$ into $2n - 1$ edge-disjoint perfect matchings ($1$-factors). A $1$-factorization $\mathcal{F}$ is said to be **$G$-regular** (or regular under $G$) if a finite group $G$ of order $2n$ acts as an automorphism group of $\mathcal{F}$ (permuting the $1$-factors) while acting sharply transitively on the vertex set $V(K_{2n})$.

Given a $1$-factorization $\mathcal{F}$, a spanning tree $T$ of $K_{2n}$ is **rainbow** (or *orthogonal* to $\mathcal{F}$) if its $2n - 1$ edges lie in $2n - 1$ distinct $1$-factors of $\mathcal{F}$. A **complete set of rainbow spanning trees** is a partition of $E(K_{2n})$ into $n$ edge-disjoint rainbow spanning trees. Since no complete set exists in $K_4$, nontrivial instances require $n \ge 3$.

**Open Problem (`arXiv:2203.01653v1`, Abstract & Section 1):** Determine which finite groups $G$ of order $2n$ with $n$ even admit a $G$-regular $1$-factorization of $K_{2n}$ together with a complete set of rainbow spanning trees. As stated by Rinaldi (2022/2023): *"The problem of determining for which groups $G$ a $G$-regular $1$-factorization, together with a complete set of rainbow spanning trees, exists remains open when the order of $G$ is twice an even number."*

## Known

- **Odd $n$ completely settled:** Mazzuoccolo et al. (2019) and Rinaldi (2021) proved that for every finite group $G$ of order $2n$ with $n \ge 3$ odd, there exists a $G$-regular $1$-factorization of $K_{2n}$ together with a complete set of rainbow spanning trees. Moreover, Rinaldi (2021) showed that a $G$-regular $1$-factorization admitting a rainbow spanning tree whose orbit under a subgroup of $G$ forms a complete set exists if and only if $n \ge 3$ is odd.
- **Known obstructions for even $n$:** For $n = 2$ ($K_4$), no $1$-factorization admits a complete set of rainbow spanning trees. Furthermore, Hartman and Rosa (1985) proved that cyclic $2$-groups $G \cong \mathbb{Z}_{2^s}$ with $s \ge 2$ ($n = 2^{s-1}$ even, $n \ge 4$) do not admit any $G$-regular $1$-factorization at all.
- **Constructive existence for special even-$n$ group families:** For even $n > 2$, existence of a $G$-regular $1$-factorization together with a complete set of rainbow spanning trees has been established via explicit starter constructions when $G$ has a cyclic subgroup of index $2$ (excluding cyclic $2$-groups):
  - cyclic groups $\mathbb{Z}_{2n}$ when $n$ is not a power of $2$ (Mazzuoccolo et al., 2019, extending Caughman et al., 2017);
  - dihedral groups $D_{2n}$ of order $2n \ge 6$ (Rinaldi, 2021);
  - abelian groups admitting a cyclic subgroup of index $2$ other than cyclic $2$-groups, all dicyclic groups (including generalized quaternion groups), and all non-cyclic $2$-groups admitting a cyclic subgroup of index $2$ (Rinaldi, `arXiv:2203.01653v1`, Theorem 1).
- **Remaining gap and related conjectures:** Finite groups of order $2n$ ($n$ even) lacking a cyclic subgroup of index $2$ remain broadly unclassified for both the joint existence of a complete set of rainbow spanning trees and, in many cases, the underlying Hartman–Rosa existence problem for $G$-regular $1$-factorizations itself. Independently, without requiring $G$-regularity, Glock, Kühn, Montgomery, and Osthus (`arXiv:1903.04262v2`) resolved the Brualdi–Hollingsworth (1996) and Constantine (2002) rainbow spanning tree decomposition conjectures for all sufficiently large $K_{2n}$.

In the primary source ([arXiv:2203.01653](https://arxiv.org/abs/2203.01653)), the authors state verbatim: "The problem of determining which groups can realize such a situation dates back to a result by Hartman and Rosa (1985) on cyclic groups and, when $n$ is even, the problem is still open."

## Sources

- Gloria Rinaldi, "Quaternionic $1$-factorizations and complete sets of rainbow spanning trees", *Graphs and Combinatorics* **39**(1):1–25 (2023), [arXiv:2203.01653v1](https://arxiv.org/abs/2203.01653), Mar 3, 2022, Abstract and Section 1.
- Gloria Rinaldi, *Australasian Journal of Combinatorics* **80**(2):178–196 (2021) (cited in `arXiv:2203.01653v1` for odd $n$ and dihedral groups).
- Giuseppe Mazzuoccolo et al., *Discrete Mathematics* **342**(4):1006–1016 (2019) (cited in `arXiv:2203.01653v1` for cyclic groups and odd $n$).
- Alan Hartman and Alexander Rosa, *European Journal of Combinatorics* **6**:45–48 (1985) (cited in `arXiv:2203.01653v1` for cyclic $1$-factorizations and non-existence for cyclic $2$-groups).
- Stefan Glock, Daniela Kühn, Richard Montgomery, and Deryk Osthus, "Decompositions into isomorphic rainbow spanning trees", [arXiv:1903.04262v2](https://arxiv.org/abs/1903.04262), Mar 6, 2020.

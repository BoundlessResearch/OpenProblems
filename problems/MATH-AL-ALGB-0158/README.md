# Decidability Separation Between Positive Intersection Knapsack and Intersection Knapsack in Finitely Generated Groups

## Question

For a finitely generated group $H$, a **knapsack expression** $E = e_1 \cdots e_n$ consists of factors $e_i$ that are either group elements $g_i \in H$ or powers $g_i^{x_i}$ with distinct exponent variables $x_i$ ranging over $\mathbb{N}$. A valuation $\nu$ assigning nonnegative integers to the variables induces a factorized walk $\pi_{\nu, E} = \pi_1 \cdots \pi_n$ in the Cayley graph of $H$, where each factor $\pi_i$ traces the progression $(\nu(e_1 \cdots e_{i-1}) g_i^k)_{0 \le k \le \nu(x_i)}$ (or the single step $(\nu(e_1 \cdots e_{i-1}), \nu(e_1 \cdots e_{i-1}) g_i)$ if $e_i = g_i$).

Bergsträßer, Ganardi, and Zetzsche (STACS 2021) define two decision problems over $H$:
- **Intersection knapsack $\mathrm{KP}^{\pm}(H)$:** Given a knapsack expression $E$, a set $L \subseteq [0, n]^2$ of *loop constraints*, and a set $D \subseteq [1, n]^2$ of *disjointness constraints*, does there exist a valuation $\nu$ such that $\nu(E) = 1$, $\pi_{i+1} \cdots \pi_j$ is a loop for every $(i, j) \in L$, and $\pi_i, \pi_j$ have disjoint supports for every $(i, j) \in D$?
- **Positive intersection knapsack $\mathrm{KP}^+(H)$:** The restriction of $\mathrm{KP}^{\pm}(H)$ to instances with no disjointness constraints ($D = \emptyset$).

**Open Problem (Bergsträßer, Ganardi, and Zetzsche, STACS 2021, Sections 3 & 7):** Does there exist a finitely generated group $H$ for which $\mathrm{KP}^+(H)$ is decidable, but $\mathrm{KP}^{\pm}(H)$ is undecidable?

## Known

From the source abstract (arXiv:2101.06132):

> "The knapsack problem for groups was introduced by Miasnikov, Nikolaev, and Ushakov."


- **Wreath-product characterization (Theorem 3.1 of Bergsträßer, Ganardi, and Zetzsche, STACS 2021):** For finitely generated groups $G$ and $H$ with $G \neq 1$ and $H$ infinite, the ordinary knapsack problem $\mathrm{KP}(G \wr H)$ is decidable if and only if solvability of systems of exponent equations $\mathrm{ExpEq}(G)$ is decidable and either (i) $G$ is abelian and $\mathrm{KP}^+(H)$ is decidable, or (ii) $G$ is non-abelian and $\mathrm{KP}^{\pm}(H)$ is decidable. Thus, a group $H$ separating $\mathrm{KP}^+(H)$ from $\mathrm{KP}^{\pm}(H)$ is equivalent to an infinite group $H$ for which $\mathrm{KP}(\mathbb{Z} \wr H)$ is decidable while $\mathrm{KP}(F_2 \wr H)$ (or $\mathrm{KP}(G \wr H)$ for non-abelian finite $G$) is undecidable.
- **Knapsack-semilinear groups:** Both $\mathrm{KP}^+(H)$ and $\mathrm{KP}^{\pm}(H)$ are decidable for every knapsack-semilinear group $H$ (including graph groups, hyperbolic groups, and their closures under wreath products, graph products, amalgamated free products and HNN-extensions over finite subgroups, and finite-index overgroups).
- **Non-separating examples proved in STACS 2021:** For the discrete Heisenberg group $H_3(\mathbb{Z})$, $\mathrm{KP}^+(H_3(\mathbb{Z}))$ is already undecidable (even though ordinary $\mathrm{KP}(H_3(\mathbb{Z}))$ is decidable). For solvable Baumslag–Solitar groups $\mathrm{BS}(1, q)$ ($q \ge 1$), $\mathrm{KP}^{\pm}(\mathrm{BS}(1, q))$ is decidable. The authors note that among groups with known decidable knapsack, only $\mathrm{BS}(p, q)$ ($p, q$ coprime) and $G \wr \mathrm{BS}(1, q)$ remain as natural candidates.

## Sources

- Pascal Bergsträßer, Moses Ganardi, and Georg Zetzsche, *"A Characterization of Wreath Products Where Knapsack Is Decidable"*, 38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021), LIPIcs Vol. 187, Article 11, pp. 11:1–11:17 (Sections 3 & 7). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.11/LIPIcs.STACS.2021.11.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.11/LIPIcs.STACS.2021.11.pdf)
- Pascal Bergsträßer, Moses Ganardi, and Georg Zetzsche, *"A characterization of wreath products where knapsack is decidable"*, `arXiv:2101.06132v1` [math.GR], January 15, 2021. [https://arxiv.org/abs/2101.06132](https://arxiv.org/abs/2101.06132)

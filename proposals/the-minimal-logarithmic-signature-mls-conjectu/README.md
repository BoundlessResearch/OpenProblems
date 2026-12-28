# The Minimal Logarithmic Signature (MLS) Conjecture for Finite Simple Groups

## Question

Let $G$ be a finite group. A *logarithmic signature* (LS) of $G$ is an ordered tuple $\alpha = [A_1, \dots, A_s]$ of subsets $A_i \subseteq G$ (called *blocks*) such that every element $g \in G$ can be uniquely written as an ordered product
$$g = a_1 a_2 \cdots a_s, \qquad a_i \in A_i \text{ for } 1 \le i \le s.$$
The *length* of $\alpha$ is $\ell(\alpha) = \sum_{i=1}^s |A_i|$. If $|G| = \prod_{j=1}^k p_j^{\beta_j}$ is the prime factorization of $|G|$ (with distinct primes $p_j$ and exponents $\beta_j \ge 1$), González Vasco and Steinwandt (2002) observed that every logarithmic signature satisfies
$$\ell(\alpha) \ge \sum_{j=1}^k \beta_j p_j,$$
and $\alpha$ is called a *minimal logarithmic signature* (MLS) if equality $\ell(\alpha) = \sum_{j=1}^k \beta_j p_j$ holds. Equivalently, a logarithmic signature of a nontrivial finite group is minimal if and only if every block size $|A_i|$ is prime or $4$.

Does every finite simple group $G$ possess a minimal logarithmic signature? (Equivalently, since minimal logarithmic signatures lift along group extensions, does every finite group possess a minimal logarithmic signature?)

## Known

- Logarithmic signatures were introduced by Magliveras (1986) for finite-group symmetric-key (`PGM`) and public-key (`MST1`, `MST2`, `MST3`) cryptosystems. González Vasco and Steinwandt (2002) established the sharp lower bound $\sum_{j=1}^k \beta_j p_j$, and reductions by González Vasco, Rötteler, and Steinwandt (2003) and Lempken and van Trung (2005) showed that every finite group has an MLS if and only if every finite simple group has an MLS (every finite solvable group already admits an MLS).
- MLSs have been constructed for alternating groups $A_n$, projective special linear groups $\mathrm{PSL}_n(q)$, projective symplectic groups $\mathrm{PSp}_{2n}(q)$, many orthogonal and exceptional groups of Lie type, and most sporadic simple groups (e.g., Holmes 2004; Singhi and Singhi 2011; Hong, Wang, Yang, and Ahmad 2014; Hong et al., `arXiv:1507.01162`; Rahimipour, Ashrafi, and Gholami 2015, 2018).
- Hong, Wang, and Yang (*Des. Codes Cryptogr.* 77(1), 2015, 179–191) claimed MLS constructions for all unitary groups $U_n(q)$ and $\mathrm{PSU}_n(q)$. However, Rahimipour and Ashrafi (`arXiv:1908.04125v1`, August 2019, Sections 3 and 5) identified fatal errors in that proof (incorrectly assuming the subspace $W'$ is totally isotropic without $p \mid n$, and misstating Singer subgroup orders in $\mathrm{SU}_n(q)$ as $q^n+1$ instead of $(q^n+1)/(q+1)$ and transversal orders as $(q^{n-1}-1)/(q-1)$ instead of $(q^{n-1}-1)/(q^2-1)$), concluding that *"the MLS conjecture is still open."*
- Rahimipour and Ashrafi (`arXiv:1908.04125v1`, Theorems 4.1–4.5) proved that $\mathrm{PSU}_{2n}(q)$ has an MLS whenever $\mathrm{SU}_{2n-1}(q)$ does, and constructed MLSs for $\mathrm{PSU}_3(q)$ and $\mathrm{PSU}_4(q)$ under primality conditions on $q+1$, $q^2-q+1$, or $(q+1)/2$, leaving eight simple unitary groups of order $\le 10^{12}$ ($\mathrm{PSU}_3(17)$, $\mathrm{PSU}_3(19)$, $\mathrm{PSU}_3(23)$, $\mathrm{PSU}_3(27)$, $\mathrm{PSU}_3(29)$, $\mathrm{PSU}_3(31)$, $\mathrm{PSU}_3(32)$, and $\mathrm{PSU}_5(3)$) unresolved alongside $\mathrm{Ree}(27)$, $\mathrm{O'N}$, and $G_2(7)$.
- Searches across arXiv and the group-factorization literature through December 2026 (including subsequent developments on uniform cyclic group factorizations) find no general proof or counterexample for all finite simple groups; the MLS conjecture remains open.

## Sources

- A. R. Rahimipour and A. R. Ashrafi, *The Existence of Minimal Logarithmic Signatures for some Finite Simple Unitary Groups*, [`arXiv:1908.04125v1`](https://arxiv.org/abs/1908.04125) (August 2019; Abstract, Sections 1, 3, and 5).
- Haibo Hong, Licheng Wang, Haseeb Ahmad, Jing Li, and Yixian Yang, *Minimal Logarithmic Signatures for Sporadic Groups*, [`arXiv:1507.01162v1`](https://arxiv.org/abs/1507.01162) (July 2015).

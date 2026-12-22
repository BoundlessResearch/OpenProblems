# Does every finite poset have a bounded external saturation number $\mathrm{exsat}(n,P)$?

## Question

Work in the Boolean lattice $\mathcal{B}_m = (2^{[m]}, \subseteq)$ on $[m] = \{1, \dots, m\}$. A family $\mathcal{G}$ is a *strong copy* (induced copy) of a poset $P$ if some poset-isomorphism maps $P$ onto $\mathcal{G}$; $\mathcal{F}$ is *strong $P$-free* if it contains no strong copy of $P$. For $A \subseteq \{n+1, \dots, N\}$, write $A\mathcal{B}_n = \{A \cup B : B \subseteq [n]\}$ and $\pi(S) = S \cap [n]$. A family $\mathcal{F} \subseteq \mathcal{B}_N$ is *external $P$-saturated* for $\mathcal{B}_n$ (with witness $A$) if: (i) $\mathcal{F}$ is strong $P$-free, (ii) for every $G \in A\mathcal{B}_n \setminus \mathcal{F}$ the family $\mathcal{F} \cup \{G\}$ contains a strong copy of $P$, and (iii) $\pi$ is injective on $\mathcal{F}$. Let $\mathrm{exsat}(n, P)$ (a readable alias for the source paper's notation $\top\top\perp\perp\mathrm{sat}(n, P)$ in arXiv:2306.10387v1 and $\perp\perp\mathrm{sat}(n, P)$ in *Order* 42, 2025) be the minimum size of such a family over all $N \ge n$ and $A$. Is it true that for every finite poset $P$ there is a constant $C_P$, independent of $n$, such that $\mathrm{exsat}(n, P) \le C_P$ for all $n$?

## Known

Dömötör Pálvölgyi and Balázs Patkós ("Projective and external saturation problem for posets", arXiv:2306.10387; *Order* 42:157–167, 2025, doi:10.1007/s11083-024-09674-w) introduce external saturation (Definition 1.8) as a symmetric relaxation of poset saturation, state this as Conjecture 1.9, prove it in special cases, and report that they have no example of a poset with unbounded external saturation number.

For ordinary induced poset saturation $\mathrm{sat}^*(n, P)$, Andrea Freschi, Simón Piga, Maryam Sharifzadeh, and Andrew Treglown ("The induced saturation problem for posets", arXiv:2207.03974) established the $\Omega(\sqrt{n})$ dichotomy lower bound (every finite poset has $\mathrm{sat}^*(n, P)$ either bounded by a constant or $\Omega(\sqrt{n})$), while Paul Bastide, Carla Groenland, Maria-Romina Ivan, and Tom Johnston ("A polynomial upper bound for poset saturation", *European Journal of Combinatorics*, 2024, 103970, arXiv:2310.04634) established the polynomial upper bound $\mathrm{sat}^*(n, P) = O(n^c)$ with $c \le |P|^2/4 + 1$. Recent 2025–2026 work—including Maria-Romina Ivan and Sean Jaffe ("Gluing Posets and the Dichotomy of Poset Saturation Numbers", arXiv:2503.12223, v4 May 2026, *Mathematika* 2026; and "Saturation for sums of posets and antichains", arXiv:2509.10294) and Çiçeksiz, Falgas-Ravry, Lato, and Sharifzadeh (arXiv:2604.12641, 2026, hypergrid dichotomy)—does not resolve boundedness of external saturation (Conjecture 1.9), which remains open as of December 2026.

## Sources

- [Projective and external saturation problem for posets (arXiv:2306.10387)](https://arxiv.org/abs/2306.10387)
- [Order (Springer), vol. 42, pp. 157–167 (2025)](https://doi.org/10.1007/s11083-024-09674-w)
- [Freschi, Piga, Sharifzadeh & Treglown, The induced saturation problem for posets (arXiv:2207.03974)](https://arxiv.org/abs/2207.03974)
- [Bastide, Groenland, Ivan & Johnston, A polynomial upper bound for poset saturation (arXiv:2310.04634)](https://arxiv.org/abs/2310.04634)
- [Ivan & Jaffe, Gluing Posets and the Dichotomy of Poset Saturation Numbers (arXiv:2503.12223)](https://arxiv.org/abs/2503.12223)

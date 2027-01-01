# Query Complexity and Identifiability of Hybrid Linear/Non-Linear DRAM Address-Mapping Recovery From Row-Buffer Timing Side Channels

## Question

Let $x \in \mathbb{F}_2^n$ denote a normalized $n$-bit DRAM physical address (with $n \in [28, 48]$) and let $h : \mathbb{F}_2^n \to \{0, \dots, B - 1\}$ be an unknown hierarchical bank-selection function of the hybrid form
$$h(x) = \left(A x \bmod 2,\; g(x)\right),$$
where $A \in \mathbb{F}_2^{k_1 \times n}$ is a linear XOR selector matrix and $g : \mathbb{F}_2^n \to \mathbb{F}_2^{k_2}$ (or $\mathbb{Z}_m$) is a vendor-specific non-linear Boolean/modular function of algebraic degree at most $d \ge 2$ (or $s$-sparse algebraic normal form / $N$-way modular interleaving).

An active timing-based reverse-engineering algorithm queries a noisy pair-collision oracle $\mathcal{O}_\eta(x, y)$ that returns $1$ (row-buffer conflict) iff $h(x) = h(y)$ and $r(x) \neq r(y)$, flipped independently with probability at most $\eta < 1/2$. Notice that $h$ is only identifiable up to an arbitrary bijection $\pi$ on the bank label space $\{0, \dots, B - 1\}$ (partition equivalence: $h_1 \sim h_2 \iff \forall x, y,\; h_1(x) = h_1(y) \Leftrightarrow h_2(x) = h_2(y)$).

**Open Questions:**
1. **Tight Query Complexity of Hybrid Linear/Degree-$d$ Partition Recovery:** Characterize the exact adaptive and non-adaptive query complexity $Q(n, B, d, s, \eta)$ required to recover the exact bank equivalence partition of a hybrid linear/degree-$d$ ($s$-sparse) DRAM mapping $h$ with probability at least $1 - \delta$ using only noisy pair-collision queries $\mathcal{O}_\eta(x, y)$, and determine whether adaptive querying strictly separates from non-adaptive querying by a factor super-polynomial in $d$.
2. **Polynomial-Time Identifiability Frontier for Hybrid $\mathbb{F}_2$/Non-Linear Solvers:** Determine the maximal algebraic class of non-linear functions $g$ (e.g., degree-$d$ polynomials, bent functions, or composed modular-plus-XOR maps) for which exact partition recovery from noisy pair-collision queries is solvable in $\mathrm{poly}(n, B, s)$ time, versus classes where recovery reduces to learning parity with noise (LPN) or algebraic cryptanalysis of low-degree Boolean systems.

## Known

Exact physical-to-DRAM address mappings (mapping physical addresses to memory controllers, sub-channels, ranks, bank groups, banks, and rows) underpin both Rowhammer defense and deterministic memory-isolation systems. In *DRAMA++* (arXiv:2612.50466), Heechul Yun overcomes major limitations of classical $\mathbb{F}_2$-linear DRAMA reverse-engineering by adding L1D cache-set conflict filtering, PCI/MMIO hole normalization, multi-region piecewise-linear recovery for asymmetric DIMMs and $N$-way modulo channel interleaving, and nested $\mathbb{F}_2$ subspace decomposition across five-level DDR5/LPDDR5 hierarchies (up to 512 banks).

However, modern memory controllers increasingly incorporate vendor-specific *non-linear* hash functions (such as low-degree Boolean polynomials, modular arithmetic over non-power-of-two channel counts, or lookup-table permutations combined with XOR trees) to mitigate bank-conflict hotspots and obfuscate Rowhammer layouts. Because row-buffer timing measurements expose only an *equivalence-relation oracle* $\mathcal{O}(x, y) = \mathbb{1}[h(x) = h(y) \wedge r(x) \neq r(y)]$ (whether two addresses collide in the same bank on different rows) with measurement noise $\eta$, extending $\mathbb{F}_2$-linear Gaussian elimination to hybrid linear/non-linear hash maps remains open. As the author explicitly states:
> "Vendor-specific non-linear functions can be handled by extending the GF(2) solver to a hybrid linear/non-linear model, but this is left for future work."

- **Primary Source Confirmation**: arXiv:2612.50466 (2026-12-31) handles piecewise-linear $\mathbb{F}_2$ subspaces and $N$-way modulo interleaving, and explicitly leaves extending the $\mathrm{GF}(2)$ solver to a hybrid linear/non-linear model for vendor-specific non-linear functions to future work.
- **Openness Check (through 2026-12-31)**: Classical equivalence-query learning and $\mathbb{F}_2$ subspace recovery (DRAMA, ZenHammer, DRAMA++) assume linear XOR kernels, whereas noisy pair-collision partition recovery for hybrid linear/non-linear DRAM address maps lacks tight query-complexity and computational-identifiability characterizations.

## Sources

- [DRAMA++: Reverse-Engineering Asymmetric and Hierarchical DRAM Address Mappings (arXiv:2612.50466)](https://arxiv.org/abs/2612.50466)

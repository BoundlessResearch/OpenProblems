# Existence of Rational-Center (1 + epsilon)-Approximate Packings for 2D Disk Geometric Knapsack

## Question

In the 2-dimensional geometric knapsack problem for disks, we are given a set $\mathcal{D} = \{D_1, \dots, D_n\}$ of closed circular disks with rational radii $r_i \in \mathbb{Q}_{>0}$ and non-negative profits $p_i \in \mathbb{Q}_{\ge 0}$, and the objective is to select a maximum-profit subset $S \subseteq \mathcal{D}$ together with center coordinates $(x_i, y_i) \in [0, 1]^2$ such that all selected disks lie inside the unit square $[0, 1]^2$ and have pairwise disjoint interiors. Acharya et al. (arXiv:2404.03981v2, ICALP 2024) obtain a polynomial-time $(1 + \varepsilon)$-approximation scheme (PTAS) for disks and hyperspheres in any constant dimension $d$, but for $O_\varepsilon(1)$ large disks their algorithm specifies center coordinates only up to an exponentially small real error rather than exact rational points. Determine whether for every 2D disk geometric knapsack instance and every $\varepsilon > 0$ there always exists a feasible $(1 + \varepsilon)$-approximate packing in $[0, 1]^2$ whose disk centers all have rational coordinates $(x_i, y_i) \in \mathbb{Q}^2$ (and whether their bit-complexity can be bounded polynomially in the input size and $1/\varepsilon$), or construct an instance where irrational center coordinates are unavoidable to achieve a $(1 + \varepsilon)$-approximation.

## Known

Exact circle packing in the unit square is intimately linked to the existential theory of the reals ($\exists\mathbb{R}$), where optimal packings can force algebraic irrational coordinates. Resolving whether $(1 + \varepsilon)$ slack restores rational-center feasibility would close a key complexity and bit-representation gap in geometric packing PTAS design.

As stated in the primary source: "However, it is unclear whether there always exists a (1+\varepsilon)-approximate solution that uses only rational coordinates for the disks' centers."

## Sources

- [Approximation Schemes for Geometric Knapsack for Packing Spheres and Fat Objects (arXiv:2404.03981)](https://arxiv.org/abs/2404.03981)

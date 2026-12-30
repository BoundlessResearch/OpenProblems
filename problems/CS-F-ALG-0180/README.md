# Rational-Center Approximate Solutions for 2D Disk Geometric Knapsack

## Question

Consider the two-dimensional Geometric Knapsack problem for disks: given a square knapsack container $[0, N]^2$ (equivalently normalized to $[0, 1]^2$) and a finite set of disks $D_1, \dots, D_n$ with rational radii $r_i \in \mathbb{Q}_{>0}$ and profits $p_i \ge 0$, pack a maximum-profit subset of disks non-overlappingly inside the knapsack.

For every $\varepsilon > 0$ and every instance of 2D disk Geometric Knapsack, does there always exist a $(1+\varepsilon)$-approximate feasible packing in which every packed disk has *rational* center coordinates $(x_i, y_i) \in \mathbb{Q}^2$?

## Known

- Acharya, Bhore, Gupta, Khan, Mondal, and Wiese (ICALP 2024; `arXiv:2404.03981v2`, December 2024) develop a $(1+\varepsilon)$-approximation algorithm (PTAS) for geometric knapsack of spheres and fat objects, including 2D disks, under resource augmentation or exact geometric placements.
- Their analysis highlights that optimal or near-optimal disk packings can in general require irrational center coordinates arising from circle-packing tangency constraints, and asks whether arbitrary instances always admit a $(1+\varepsilon)$-approximate solution with purely rational centers.
- As of December 2026, whether every 2D disk Geometric Knapsack instance always admits a $(1+\varepsilon)$-approximate packing using only rational center coordinates remains open.

In the primary source ([arXiv:2404.03981](https://arxiv.org/abs/2404.03981)), the authors state verbatim: "We leave this as an open problem that is related to well-studied geometric questions in the realm of circle packing."

## Sources

- [Approximation Schemes for Geometric Knapsack for Packing Spheres and Fat Objects (Pritam Acharya, Sujoy Bhore, Aaryan Gupta, Arindam Khan, Bratin Mondal, and Andreas Wiese, ICALP 2024; arXiv:2404.03981v2, December 2024)](https://arxiv.org/abs/2404.03981)

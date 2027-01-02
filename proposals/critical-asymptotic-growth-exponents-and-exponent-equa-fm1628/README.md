# Critical Asymptotic Growth Exponents and Exponent-Equality Separation Between Ruled-Arc Packings and Equal Tangent-Cylinder Packings Around the Unit Sphere

## Question

**Original Open Question (Path B)**:
1. **Exact Critical Exponents and Upper-Bound Breakthrough**: Determine $\beta_{M}$ and $\beta_{\mathcal{N}}$. In particular, does there exist $a < 3/2$ such that $M(t) = O(t^{-a})$ (which by Proposition 3 immediately improves the Brass-Wenk bound $\mathcal{N}(r) = O(r^{-3/2})$), or even $a < 2$ such that $M(t) = O(t^{-a})$ (improving Proposition 1)?
2. **Exponent Equality vs. Quadratic Separation**: Does $\beta_{\mathcal{N}} = \beta_{M}$ hold (extending the logarithmic equivalence $c_{M}/4 \le c_{\mathcal{N}} = c_{R} \le c_{M}/2$ of Corollary 2(iv) to the power-law regime), or is there a strict separation $\beta_{\mathcal{N}} < \beta_{M}$ forced by the $\Theta(t^{2})$ ruling-distance bottleneck of Lemma 4.1 and Theorem 4?

## Known

**Primary Source Anchor**: Alexey Glazyrin (School of Mathematical & Statistical Sciences, The University of Texas Rio Grande Valley), *Packings of ruled arcs and cylinders around the unit sphere*, `arXiv:2612.49716v1 [math.MG]`, December 31, 2026 (`https://arxiv.org/html/2612.49716v1`).

**Technical Context and Formal Statement**:
For a unit vector $v \in \mathbb{S}^{2} \subset \mathbb{R}^{3}$, let $C_{v} = \{x \in \mathbb{S}^{2} : x \cdot v = 0\}$ be the great circle orthogonal to $v$. A **ruled arc** $A \subset C_{v}$ of length $0 < t < \pi$ consists of the closed geodesic arc $A$ together with all tangent rulings $p + \mathbb{R}v$ for $p \in A$. A finite family of ruled arcs is a **packing** if no ruling through an interior point of one arc intersects a ruling through an interior point of another. Denote by $M(t)$ the maximal cardinality of a packing of ruled arcs of length $t$. For $r > 0$, denote by $\mathcal{N}(r)$ the maximal number of pairwise non-overlapping infinite circular cylinders of radius $r$ tangent externally to $\mathbb{S}^{2}$, and for $N \ge 3$ let $R_{N}$ be the maximal common radius of $N$ such cylinders.

In `arXiv:2612.49716v1` and the cited literature:
- **Upper Bounds**: The Brass-Wenk spherical-area method yields $\mathcal{N}(r) = O(r^{-3/2})$ (equivalently $R_{N} = O(N^{-2/3})$), while **Proposition 1** gives $M(t) \le \frac{2}{1 - \cos(t/2)} = (16 + o(1)) t^{-2}$ via disjoint spherical caps of angular radius $t/2$.
- **Lower Bounds**: **Theorem 1** and **Theorem 2** (via random great circles, Lemma 5.3, and Shearer's triangle-free independence theorem) establish $M(t) \ge (\frac{\pi}{4} - o(1))\frac{\log(1/t)}{t}$ and $\mathcal{N}(r) \ge (\frac{\pi}{8} - o(1))\frac{\log(1/r)}{r}$ (hence $N R_{N} \to \infty$). Independently, Vu-Le (December 2026) announced a power-law construction giving $R_{N} \ge c N^{-q}$ for every $q > q_{*} = 0.8777\dots$ (for instance $R_{N} \ge c N^{-22/25}$), which by **Proposition 3** implies $M(t) \ge c t^{-1/q_{*}}$ (for instance $M(t) \ge c t^{-25/22}$).
- **Asymmetric Quantitative Coupling (Proposition 3, Lemma 4.1, Theorem 4, Corollary 2)**: Setting $\alpha(r) = \arcsin\frac{r}{1 + r} \sim r$, **Proposition 3** gives $\mathcal{N}(r) \le M(2\alpha(r))$. In the reverse direction, **Lemma 4.1** and **Theorem 4** (eq. 5) show that shortening every arc of a length-$t$ packing to $s = (1 - \lambda)t$ guarantees ruling separation only at scale $2 \sin^{2}(\frac{\lambda t}{2}) = \Theta(t^{2})$, yielding $\mathcal{N}(\rho_{\lambda}(t)) \ge \frac{(1 - \lambda)t}{2\rho_{\lambda}(t)} M(t)$ with $\rho_{\lambda}(t) = \tan^{2}(\frac{\lambda t}{2}) \sim \frac{\lambda^{2} t^{2}}{4}$. Consequently, **Corollary 2(i)-(ii)** loses a factor of $2$ in the excess exponent: $M(t) = \Omega(t^{-1 - \gamma})$ yields only $\mathcal{N}(r) = \Omega(r^{-1 - \gamma/2})$, and $\mathcal{N}(r) = O(r^{-b})$ yields only $M(t) = O(t^{1 - 2b})$ (so $\mathcal{N}(r) = O(r^{-3/2})$ gives only $M(t) = O(t^{-2})$, matching Proposition 1).

Define the critical growth exponents
$$\beta_{M} := \limsup_{t \to 0^{+}} \frac{\log M(t)}{\log(1/t)} \in [1, 2], \qquad \beta_{\mathcal{N}} := \limsup_{r \to 0^{+}} \frac{\log \mathcal{N}(r)}{\log(1/r)} \in [1, 3/2].$$

## Sources

- [Packings of ruled arcs and cylinders around the unit sphere (arXiv:2612.49716)](https://arxiv.org/abs/2612.49716)

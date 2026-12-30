# Triangle-Inequality SDP Integrality Gap for Unique Games on the Hypercube

## Question

Let $Q_d = \{0,1\}^d$ be the $d$-dimensional Boolean hypercube ($d \ge 1$) and consider Unique Games instances on $Q_d$ with alphabet size $q \ge 2$ and edge constraints $\pi_e \in S_q$ on the edges of $Q_d$. Suppose an instance admits a solution to the standard Unique Games semidefinite program (SDP) augmented with all $\ell_2^2$ triangle inequalities on $\{0, v_0\} \cup \{v_{u, a}\}$ achieving objective value at least $1 - \varepsilon$.

For every $\eta \in (0, 1)$, does there exist $\varepsilon \in (0, 1)$ (independent of $d$, $q$, and the instance) such that whenever the SDP + $\triangle$ relaxation has value at least $1 - \varepsilon$, there exists an integral assignment $f : Q_d \to [q]$ satisfying at least a $1 - \eta$ fraction of the edges?

## Known

Agarwal, Kindler, Kolla, and Trevisan (*Unique Games on the Hypercube*, arXiv:1405.1374, 2014/2015) studied whether SDP relaxations with triangle inequalities solve Unique Games on the unweighted hypercube $Q_d$. Alongside the general $q \ge 2$ Unique Games SDP + $\triangle$ relaxation, Section 5 of arXiv:1405.1374 studies the specialized Max-2-LIN($\mathbb{Z}_2$) formulation using the Goemans–Williamson relaxation augmented with triangle inequalities (`GW+`, Definition 5.1, Definition 5.2, Theorem 5.3, Conjecture 5.4, and Theorem 5.5).

Later work by Bafna, Barak, Kothari, Schramm, and Steurer (STOC 2021, arXiv:2006.09969) solved *noisy* hypercube Unique Games using higher-degree Sum-of-Squares hierarchies, leaving the unweighted $Q_d$ triangle-SDP conjecture open.

From the abstract of arXiv:1405.1374: "We conjecture that adding triangle inequalities to the SDP provides a polynomial time algorithm to solve Unique Games on the hypercube."

## Lean statement

Formalized standalone under Mathlib `v4.36.0` in `TC1079.lean` as `DriveCurated.Batch205.TC1079.HypercubeUniqueGamesTriangleSDPConjecture`. Defines hypercube vertices `HypercubeVertex`, `flipBit`, `hypercubeEdges`, general `q ≥ 2` `HypercubeUG` instances, integral satisfaction `ugSatFrac`, `TriangleUGSDPSol` enforcing unit `v0`, partition-of-unity sum `sum_eq_v0`, orthogonality `orth`, and all-point `l2_triangle` constraints on `IsSDPPoint`, plus SDP objective `ugsdpSatFrac`. Includes three proved sanity theorems (`triangleSDP_nonneg_dot`, `integral_isTriangleUGSDPSol`, `integral_ugsdpSatFrac_eq`).

## Sources

- [Unique Games on the Hypercube (Agarwal, Kindler, Kolla, and Trevisan, 2014/2015)](https://arxiv.org/abs/1405.1374)
- [Bafna, Barak, Kothari, Schramm, and Steurer (STOC 2021, arXiv:2006.09969)](https://arxiv.org/abs/2006.09969)

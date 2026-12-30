# Existence of Steady-State Solutions for Gas Pipeline Networks Under the CNGA Equation of State

## Question

Consider a directed pipeline network $G = (V, E)$ with edge set $E = P \cup C$ partitioned into pipes $P$ (each with resistance $\beta^*_{ij} > 0$) and compressors $C$ (each with specified pressure boost ratio $\alpha^*_{ij} \ge 1$), and node set $V = N_s \cup N_{ns}$ partitioned into slack junctions $N_s$ (fixed pressures $p_i^*$) and non-slack junctions $N_{ns}$ (fixed nodal injections/withdrawals $q_i^*$). Assume the admissibility conditions of Srinivasan, Panda, and Sundar (`arXiv:2309.04494v4`, Section III):
- **(A1)** $|N_s| \ge 1$;
- **(A2)** whenever $|N_s| \ge 2$, every path connecting two slack junctions contains at least one pipe;
- **(A3)** every cycle in $G$ contains at least one pipe.

For a barotropic steady-state gas equation of state $\rho(p)$ with potential $\pi(p) = \int_0^p \rho(\tilde{p})\,d\tilde{p}$, the steady-state pressure-flow system `GFp` (Eq. (5)) for $(p, \phi) \in \mathbb{R}^{|V|} \times \mathbb{R}^{|E|}$ is:
$$\begin{aligned}
\pi(p_i) - \pi(p_j) &= \beta^*_{ij} \phi_{ij} |\phi_{ij}| &&\forall (i,j) \in P, \\
\alpha^*_{ij} p_i - p_j &= 0 &&\forall (i,j) \in C, \\
\sum_{(j,i)\in E} \phi_{ji} - \sum_{(i,j)\in E} \phi_{ij} &= q_i^* &&\forall i \in N_{ns}, \\
p_i &= p_i^* &&\forall i \in N_s.
\end{aligned}$$
Under the non-ideal California Natural Gas Association (CNGA) equation of state, $\rho(p) = b_1 p + b_2 p^2$ and $\pi^{\mathrm{cnga}}(p) = \frac{b_1}{2}p^2 + \frac{b_2}{3}p^3$ (with $b_1, b_2 > 0$, e.g., $b_1 = 1.003$, $b_2 = 2.968 \times 10^{-2}\text{ MPa}^{-1}$). A solution $(p, \phi) \in \mathbb{R}^{|V|} \times \mathbb{R}^{|E|}$ is called a **generalized pressure-solution**; it is physically **feasible** if $p_i \ge 0$ for all $i \in V$ and $\phi_{ij} \ge 0$ for all $(i,j) \in C$.

**Open Problem (`arXiv:2309.04494v4`, Section III Question (Q2), Abstract, and Section IV.B–V):**
- *Question (Q2):* *"For a non-ideal gas (with the CNGA equation of state), does the system (5) have a solution?"*
- *Abstract & Conclusion:* *"However, for gases following the CNGA equation of state, while the question of existence remains open, we construct an alternative system that always has a unique solution and show that the solution to this system is a good approximant of the true solution."*

More sharply, because $\pi^{\mathrm{cnga}}$ fails both global monotonicity (decreasing on $(-b_1/b_2, 0)$) and the scaled-monomial property $\pi(\alpha x) = g(\alpha)\pi(x)$, it remains open to establish existence conditions (or a sharp existence/infeasibility characterization analogous to Theorem 1 and Question (Q3) for ideal gases) for the nonlinear algebraic steady-state system `GFp` (5) under the CNGA equation of state on general cyclic networks with compressors and slack nodes.

## Known

- **Complete solution for scaled-monomial potentials (`arXiv:2309.04494v4`, Lemma 1, Theorem 1, Corollary 1):** Srinivasan, Panda, and Sundar prove that $\pi(\alpha x) = g(\alpha)\pi(x)$ holds for all $x, \alpha$ if and only if $\pi(x) = k x^r$ is a scaled monomial (covering ideal gas $\pi^{\mathrm{ideal}}(p) = p^2/2$). For any scaled monomial, compressor relations transform cleanly into potential space ($\gamma^*_{ij} \pi_i - \pi_j = 0$), and Brouwer topological degree theory with homotopy invariance on a hypercube bound $D_H$ proves that the potential-space system `GF_\pi` (6) **always** has a unique generalized-potential solution $(\pi, \phi)$. Physical feasibility for ideal gas holds if and only if all resulting $\pi_i \ge 0$ and all compressor flows $\phi_{ij} \ge 0$.
- **Why the degree-theoretic proof breaks down for CNGA (`arXiv:2309.04494v4`, Section IV.B & `arXiv:2204.00071v2`):** On any monotone domain $P^{\mathrm{gen}}$ containing $\{p > 0\}$, solutions to (5), if they exist, are unique (`arXiv:2204.00071v2`, Theorem 1; `arXiv:2309.04494v4`, Proposition 3), while physical positive-pressure solutions ($p > 0$) can fail to exist even on a single pipe under high demand (`arXiv:2204.00071v2`, Section V). Unlike $\pi^{\mathrm{ideal}}$, $\pi^{\mathrm{cnga}}$ is cubic (surjective onto $\mathbb{R}$) yet non-monotone on $(-b_1/b_2, 0)$ and violates Lemma 1 under compressor scaling $\alpha^*_{ij} p_i - p_j = 0$; constructing a homotopy $\chi(p, s)$ connecting $\pi^{\mathrm{ideal}}$ to $\pi^{\mathrm{cnga}}$ fails because no a priori solution bound analogous to Proposition 4 can be established. As a surrogate, Srinivasan et al. fit $\gamma_{\mathrm{opt}}(\alpha) \approx 0.9\alpha^2 + 0.1\alpha^3$ to obtain an unconditionally uniquely solvable `GF_\pi` approximation.
- **2026 developments (`arXiv:2602.08481v1`, `arXiv:2512.22124v2`, `arXiv:2602.17840v1`):** Göttlich, Schuster, and Ulke (`arXiv:2602.08481v1`, Feb 2026; *Commun. Math. Sci.*, 2026) prove existence of subsonic steady-state solutions for broad classes of non-constant compressibility factors $Z(\eta, p)$ on networks with compressors **only** for tree-shaped networks (Theorem 3.1) and single-cycle networks with one reference node and no compressors inside the cycle (Theorem 3.2). General multi-cycle networks with arbitrary compressor placement and multiple slack nodes remain open; in March 2026 (`arXiv:2512.22124v2`), Srinivasan and Sundar likewise note that theoretical existence guarantees for the steady-state system are still limited to the scaled-monomial setting of `arXiv:2309.04494`.

In the primary source ([arXiv:2309.04494](https://arxiv.org/abs/2309.04494)), the authors state verbatim: "However, for gases following the CNGA equation of state, while the question of existence remains open, we construct an alternative system that always has a unique solution and show that the solution to this system is a good approximant of the true solution."

## Sources

- Shriram Srinivasan, Nishant Panda, and Kaarthik Sundar, "On the Existence of Steady-State Solutions to the Equations Governing Fluid Flow in Networks", *IEEE Control Systems Letters* (2024), [doi:10.1109/LCSYS.2024.3394317](https://doi.org/10.1109/LCSYS.2024.3394317); [arXiv:2309.04494v4](https://arxiv.org/abs/2309.04494) [math.NA], Apr 8, 2024, Abstract, Sections III–V.
- Shriram Srinivasan, Kaarthik Sundar, Vitaliy Gyrya, and Anatoly Zlotnik, "Numerical Solution of the Steady-State Network Flow Equations for a Non-Ideal Gas", *IEEE Transactions on Control of Network Systems* (2022); [arXiv:2204.00071v2](https://arxiv.org/abs/2204.00071) [eess.SY], Nov 29, 2022.
- Simone Göttlich, Michael Schuster, and Alena Ulke, "On the Existence of Steady States for Blended Gas Flow with Non-Constant Compressibility Factor on Networks", [arXiv:2602.08481v1](https://arxiv.org/abs/2602.08481) [math.NA], Feb 9, 2026.
- Shriram Srinivasan and Kaarthik Sundar, "The Solution of Potential-Driven, Steady-State Nonlinear Network Flow Equations via Graph Partitioning", *IEEE Control Systems Letters* 10 (2026), 151–156; [arXiv:2512.22124v2](https://arxiv.org/abs/2512.22124).

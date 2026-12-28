# Asymptotic Minimization of 4-Cycles in Tournaments with Prescribed 3-Cycle Density

## Question

For a tournament $T$ on $n$ vertices, let $c_3(T) = \operatorname{pr}(C_3, T)$ be the fraction of $3$-element vertex subsets that induce a cyclic triangle $C_3$, and let $c_4(T) = \operatorname{pr}(C_4, T)$ be the fraction of $4$-element vertex subsets that induce the unique $4$-vertex tournament $C_4$ containing a directed $4$-cycle.

For a transitive $m$-vertex tournament $T_m$ and probability weights $w_1, \dots, w_m \ge 0$ with $\sum_{i=1}^m w_i = 1$, a random blow-up $T(T_m; w_1, \dots, w_m)$ asymptotically achieves
$$c_3 = \frac{1}{4}\sum_{i=1}^m w_i^3, \qquad c_4 = \frac{3}{8}\sum_{i=1}^m w_i^4.$$

For every $d \in (0, 1/4]$, is the asymptotic minimum of $c_4(T)$ over all $n$-vertex tournaments $T$ with $c_3(T) \to d$ ($n \to \infty$) attained by a random blow-up of a transitive tournament $T_m$, i.e. equal to
$$\inf\left\{\frac{3}{8}\sum_{i=1}^m w_i^4 \;\middle|\; m \ge 1,\; w_i \ge 0,\; \sum_{i=1}^m w_i = 1,\; \frac{1}{4}\sum_{i=1}^m w_i^3 = d\right\}?$$

## Known

Nati Linial and Avraham Morgenstern (*On the number of 4-cycles in a tournament*, arXiv:1405.1576v3, Section 2.2, Conjecture 2.2) posed this tournament analogue of the Erdős–Rademacher problem: *"We conjecture that the (asymptotic) minimizing T is a random blow-up of a constant-sized transitive tournament."* In Lemma 2.7 they showed that among all blow-ups with prescribed $\sum w_i^3 = 4d$, $\sum w_i^4$ is minimized by taking $m$ as small as possible with $w_1 = \dots = w_{m-1} \ge w_m > 0$. They settled $d = 1/4$ ($m=1$) and $d = 1/16$ ($m=2$) and noted $d = 1/36$ ($m=3$) as the first open test case.

Chan, Grzesik, Král', and Noel (*Cycles of length three and four in tournaments*, arXiv:1902.00572, 2019) proved the asymptotic minimum value conjecture for all $d \ge 1/36$ via spectral analysis of tournament adjacency matrices (while noting a broader extremal family for $d \ge 1/16$). Ma and Tang (arXiv:2011.14142, 2020) studied general cycle lengths $\ell$ and confirmed the conjecture for 4-cycles remains open for $0 < d < 1/36$. An unverified AI-generated draft by Jonathan A. Noel (`hexagon:2611.01404v1`, November 30, 2026) proposes the sharp bound $t(C_4) \ge \sqrt{2}\,t(C_3)^{3/2}$ (matching blow-ups at $d = 1/(4k^2)$) while leaving the exact minimum open between equality points below $c_3 = 1/36$.

## Lean statement

Re-formalized faithfully from the primary source in `Statement.lean` as `DriveCurated.Batch172.FM540.LinialMorgensternC4Conjecture`. Defines concrete finite `Tournament n`, `SpansC3`, `SpansC4`, `count3Cycles`, `count4Cycles`, densities `c3Density`, `c4Density`, `InBlowupC4Set`, and `BlowupMinC4`, together with five proved sanity theorems (`transitiveTournament_count3Cycles_zero`, `transitiveTournament_count4Cycles_zero`, `cyclicTriangle_count3Cycles_pos`, `three_eighths_mem_blowupC4Set`, `inBlowupC4Set_nonneg`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [On the number of 4-cycles in a tournament (Linial and Morgenstern, J. Graph Theory 2015/2016)](https://arxiv.org/abs/1405.1576)
- [Cycles of length three and four in tournaments (Chan, Grzesik, Král', and Noel, 2019)](https://arxiv.org/abs/1902.00572)
- [Minimizing cycles in tournaments and normalized q-norms (Ma and Tang, 2020)](https://arxiv.org/abs/2011.14142)

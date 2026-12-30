# Square-Root Factorial Upper Bound on Expected 2-Optimal TSP Tours

## Question

Let $G = K_n$ be the complete graph on $n \ge 4$ vertices, with edge weights $w_e$ drawn independently and uniformly from $[0, 1]$ for each edge $e \in E(K_n)$. A Hamiltonian cycle (TSP tour) $T$ is **2-optimal** if no 2-opt move—replacing two non-adjacent tour edges $\{u_1, v_1\}$ and $\{u_2, v_2\}$ by the unique alternate pairing $\{u_1, u_2\}$ and $\{v_1, v_2\}$ that preserves a single tour—strictly reduces the total weight of $T$.

By symmetry of the i.i.d. $U[0, 1]$ distribution, the expected number of 2-optimal tours equals
$$\mathbb{E}[\#\text{2-opt tours}] = \frac{(n - 1)!}{2} \cdot \operatorname{vol}(P_n),$$
where $P_n \subseteq [0, 1]^{\binom{n}{2}}$ is the polytope of edge weights under which the canonical tour $0 - 1 - \dots - (n - 1) - 0$ is 2-optimal.

**Open Problem (Manthey and van Rhijn, MFCS 2025, Conjecture 17):** Is the expected number of 2-optimal tours in $K_n$ with i.i.d. $U[0, 1]$ edge weights bounded above by $O(\sqrt{n!})$?

## Known

- **Counting complexity:** Manthey and van Rhijn (MFCS 2025, `arXiv:2410.18650`) proved that counting the exact number of 2-optimal tours in a given weighted complete graph is $\#\mathrm{P}$-complete.
- **Best known upper bound:** Theorem 3 of Manthey and van Rhijn (MFCS 2025) proved that the expected number of 2-optimal tours in $K_n$ with i.i.d. $U[0, 1]$ edge weights is $O(1.2098^n \sqrt{n!})$.
- **Numerical evidence:** Numerical experiments in Manthey and van Rhijn (2025) suggest that the exponential factor $1.2098^n$ is an artifact of the analysis and that the true expectation is at most $O(\sqrt{n!})$—and possibly even $c^n \sqrt{n!}$ for some $c < 1$.
- **Lean 4 formalization:** Replaced the batch's free-function `expNum`/`expDen` stand-in with a fully constructive Mathlib formalization (`TC1378.lean`, `tc1378_expected_two_opt_tours_sqrt_fact`) expressing the exact expectation via the Lebesgue volume of `TwoOptPolytope n`, verified on AXLE (`lean-4.36.0`).

In the primary source ([arXiv:2410.18650](https://arxiv.org/abs/2410.18650)), the authors state verbatim: "Based on numerical experiments, we conjecture that the true bound is at most $O(\sqrt{n!})$, which is approximately the square root of the total number of tours."

## Sources

- Bodo Manthey and Jesse van Rhijn, *Counting Locally Optimal Tours in the TSP*, 50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025), LIPIcs Vol. 345, Article 73, pp. 73:1–73:17, [`LIPIcs.MFCS.2025.73`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.73/LIPIcs.MFCS.2025.73.pdf) (Abstract, p. 73:1; Theorem 3 & Conjecture 17, p. 73:15; full version [`arXiv:2410.18650`](https://arxiv.org/abs/2410.18650)).

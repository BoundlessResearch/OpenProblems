# Is the Convex Relaxation for Discrete Time-Optimal Speed Planning Under Constant Jerk Constraints Always Exact?

## Question

Consider discrete time-optimal speed planning over $n \ge 3$ path discretization points with uniform arc-length step $h > 0$, constant tangential acceleration limit $A > 0$, constant jerk limit $J > 0$, boundary speeds $w_1 = w_n = 0$, and positive maximum squared-speed bounds $0 < w_i^{\max}$ ($i = 1, \dots, n$). Let $w \in \mathbb{R}^n$ represent squared longitudinal speeds along the trajectory.

In the nonconvex discrete problem (10) (`arXiv:2310.07583v1`), one minimizes total travel time $\sum_{i=2}^{n-1} h / \sqrt{w_i}$ subject to acceleration limits $|w_{i+1} - w_i| \le A h$, upper speed limits $0 < w_i \le w_i^{\max}$, and nonconvex jerk bounds $|w_{i-1} - 2 w_i + w_{i+1}| / (h J) \le h / \sqrt{w_i}$ for $i = 2, \dots, n - 1$ (including $w_1 = w_n = 0$). Replacing $h/\sqrt{w_i}$ with epigraph variables $t_i$ satisfying $t_i \ge h/\sqrt{w_i}$ and $t_i \ge |w_{i-1} - 2w_i + w_{i+1}|/(hJ)$ gives the convex SOCP-representable relaxation (13) minimizing $\sum_{i=2}^{n-1} t_i$.

Must every optimal solution $(w^\star, t^\star)$ of the convex relaxation (13) yield a feasible—and hence globally optimal—profile $w^\star$ for the original nonconvex problem (10), with identical optimal objective values?

> "Conjecture 4.1. The convex relaxation (13) is exact, i.e., its optimal value is equal to the optimal value of (10), and given an optimal solution $(w^\star, t^\star)$ for (13), $w^\star$ is feasible and optimal for (10). However, in spite of many attempts to give a formal proof of this conjecture, up to now we have not been able to derive it, apart under the mentioned sufficient condition that we will present in Corollary 5.1."
> — Luca Consolini and Marco Locatelli, *Is time-optimal speed planning under jerk constraints a convex problem?* (`arXiv:2310.07583v1`, Section 4.1, Oct 2023).

The formalization in [DB981.lean](../../Boundless/Problems/Curated/DB981.lean) defines feasible sets [`IsOrigFeasible`](../../Boundless/Problems/Curated/DB981.lean#L34) and [`IsRelaxFeasible`](../../Boundless/Problems/Curated/DB981.lean#L47), optimality [`IsOrigOptimal`](../../Boundless/Problems/Curated/DB981.lean#L69) and [`IsRelaxOptimal`](../../Boundless/Problems/Curated/DB981.lean#L75), Conjecture 4.1 [`SpeedPlanningConvexRelaxationExactness`](../../Boundless/Problems/Curated/DB981.lean#L84), and the verified exactness equivalence [`sanity_lemma_4_1`](../../Boundless/Problems/Curated/DB981.lean#L95).

## Known

- Consolini and Locatelli (`arXiv:2310.07583v1`) proved Proposition 5.1 showing that an optimal relaxed solution $w^\star$ **never** violates any negative jerk constraint, and Proposition 5.2 showing it can only violate a positive jerk constraint at indices $i$ where $w_i^\star = w_i^{\max}$ and $w^{\max}$ itself violates that constraint (Corollary 5.1).
- In 3,000+ randomized SOCP numerical experiments with constant $(A, J)$ (plus regularized variable-acceleration variants), zero non-exact relaxation instances were ever observed, whereas allowing step-dependent $(A_i, J_i)$ produces counterexamples (Section 7.2 and Section 8.2).
- Whether the constant-$(A, J)$ convex relaxation (13) is unconditionally exact in general remains open.

From the abstract of arXiv:2310.07583: "We consider the speed planning problem for a vehicle moving along an assigned trajectory, under maximum speed, tangential and lateral acceleration, and jerk constraints."

## Sources

- Luca Consolini and Marco Locatelli, *Is time-optimal speed planning under jerk constraints a convex problem?*, `arXiv:2310.07583v1` [math.OC], Oct 2023, https://arxiv.org/abs/2310.07583.

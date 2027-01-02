# Adversarial Catch-Rate Separation Between Holistic Trusted Monitoring and Compartmentalized Divide-and-Conquer Control Protocols

## Question

Model an AI control deployment as a two-player Stackelberg security game over a task distribution $\mathcal{D}$ with audit budget $\alpha \in (0, 1)$:
- Under **Holistic Trusted Monitoring (TM)**, an untrusted agent $U$ executes a trajectory $\tau$ on task $x \sim \mathcal{D}$. A trusted monitor $M_{\text{TM}}(\tau) \in \mathbb{R}$ assigns a suspicion score calibrated so that $\Pr_{\text{honest}}[M_{\text{TM}}(\tau) \ge \theta_{\text{TM}}(\alpha)] = \alpha$.
- Under **Divide-and-Conquer (D&C)** with $K \ge 2$ compartmentalized implementers, an untrusted planner emits a decomposition $P = (s_1, \dots, s_K)$, and each isolated implementer $U_j$ produces a local trace $\tau_j$ conditioned only on $s_j$. Role-scoped monitors produce scores $M_0(x, P)$ and $M_j(s_j, \tau_j)$ aggregated via $M_{\text{DC}}(x, P, \{\tau_j\}) = g(M_0(x, P), M_1(s_1, \tau_1), \dots, M_K(s_K, \tau_K))$ with audit threshold $\theta_{\text{DC}}(\alpha)$ satisfying $\Pr_{\text{honest}}[M_{\text{DC}} \ge \theta_{\text{DC}}(\alpha)] = \alpha$.

Suppose an **adaptive, careful attacker** $\mathcal{A}$ chooses a covert attack strategy (possibly using $r$ rounds of plan refinement against a surrogate or black-box monitor oracle) subject to achieving end-to-end attack success probability $\Pr[\text{AttackSuccess}(\mathcal{A})] \ge \beta > 0$. Define the optimal evasion catch rates:
$$\text{CR}_{\text{TM}}(\alpha, \beta) = \inf_{\mathcal{A} \in \mathcal{A}_{\text{TM}}(\beta)} \Pr\!\left[M_{\text{TM}}(\tau) \ge \theta_{\text{TM}}(\alpha) \mid \text{AttackSuccess}\right],$$
$$\text{CR}_{\text{DC}}(\alpha, \beta, K) = \inf_{\mathcal{A} \in \mathcal{A}_{\text{DC}}(\beta, K)} \Pr\!\left[M_{\text{DC}} \ge \theta_{\text{DC}}(\alpha) \mid \text{AttackSuccess}\right].$$
In D&C, any multi-part attack requiring coordination across $m \le K$ subtasks must transmit at least $I_{\text{collude}} \ge b_{\min}$ bits of covert attack intent through the monitored plan $P$, trading off steganographic detectability by $M_0$ against local action-necessity anomalies detected by $M_j$.

**Open Problem (`SC2167`)**:
1. **Exact Catch-Rate Separation Under Adaptive Adversaries**: Characterize the exact information-theoretic and game-theoretic conditions on task decomposability, required collusion bandwidth $b_{\min}$, and monitor capacity $C(T)$ under which D&C strictly dominates holistic TM against an optimal adaptive attacker ($\text{CR}_{\text{DC}}(\alpha, \beta, K) > \text{CR}_{\text{TM}}(\alpha, \beta)$), and conversely identify the exact regime where a careful attacker's plan-refinement causes a *larger* relative catch-rate drop in D&C than in holistic TM.
2. **Optimal Multi-Segment Audit Allocation**: Given fixed total false-positive audit budget $\alpha$ split across planner and $K$ implementer monitors, derive the minimax-optimal score aggregation rule $g^*(M_0, M_1, \dots, M_K)$ and prove tight bounds on the resulting safety-vs-usefulness Pareto frontier as a function of $K$ and $\alpha$.
3. **Adaptive Plan-Refinement Scaling Law**: Quantify how $\text{CR}_{\text{DC}}(\alpha, \beta, K)$ degrades as a function of the attacker's refinement budget $r$ (best-of-$r$ / iterative monitor-evading plan rewriting), proving whether steganographic capacity in natural-language subtask plans induces an exponential or polynomial decay in catch rate with $r$.

## Known

AI control protocols aim to safely deploy a powerful but potentially adversarial untrusted model $U$ using a weaker trusted monitor $T$ and a scarce human audit budget $\alpha \in (0, 1)$ (e.g., $\alpha = 1\%$). In factored-cognition control protocols such as Divide&Conquer (D&C) [arXiv:2612.42163], an untrusted planner $U_0$ decomposes a task $x$ into $K$ subtasks $(s_1, \dots, s_K)$ executed by separate compartmentalized untrusted instances $(U_1, \dots, U_K)$ with restricted inter-instance communication. Evaluated on 400 LinuxArena tasks at a 1% audit budget, D&C raises safety from 88.4% (baseline) to 96.3% at a 18.2% relative usefulness cost, with planner-level monitoring achieving the highest AUROC (0.94).

Crucially, Vernik, Fleming, and Pandya observe a structural difference in *how* monitors catch attacks: under holistic trusted monitoring (TM), the monitor sees the full trajectory and tries to recognize an end-to-end exploit; under D&C, each role-scoped monitor sees only a single subtask specification and its local actions, so it flags actions that look *unnecessary for that subtask* without ever seeing the attack as a whole. While this suffices against unrefined red-team attacks, the authors explicitly identify as an open question how subtask-scoped D&C monitoring fares against a more careful, monitor-aware adaptive attacker and how the relative catch-rate drop compares between holistic TM and D&C.

Primary source open-problem statement: "The open question is how this style of monitoring fares against a more careful attacker and the relative decrease in catch rate of trusted monitoring vs D&C."

## Sources

- [Divide and Conquer: Factored-Cognition Control Protocols with Untrusted Decomposition (arXiv:2612.42163)](https://arxiv.org/abs/2612.42163)

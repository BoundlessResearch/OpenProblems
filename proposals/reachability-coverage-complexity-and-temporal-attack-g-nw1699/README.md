# Reachability-Coverage Complexity and Temporal Attack-Graph Completeness in Contact-Aware Satellite-Ground Networks

## Question

Let $\mathcal{N} = (V, E, \mathcal{W}, \mathcal{M})$ be a contact-aware satellite-ground network over a finite mission horizon $[0, H]$, where:
- $V$ is the set of ground-station and spacecraft hosts,
- each directed link $e \in E$ is active only on a finite union of half-open orbital contact windows $\mathcal{W}(e) = \bigcup_{j=1}^{k_e} [a_{e,j}, b_{e,j}) \subseteq [0, H]$,
- $\mathcal{M}(t)$ tracks the time-varying TT&C mission phase (e.g., nominal vs. critical window), and
- each attacker action $a \in \mathcal{A}$ has execution duration $d(a) > 0$, prerequisite cyber state, link-contact requirement over $[t, t + d(a))$, and success probability $p(a) \in (0, 1]$.

Define the exact **temporal mission-impact attack graph** $G^*(\mathcal{N}) = (S^*, T^*)$ whose vertices $S^*$ are reachable tuples $(\text{cyber\_state}, \text{mission\_state}, \text{time\_class})$ and whose directed edges $T^*$ record feasible action intervals, block reasons, and state transitions leading to mission impact within $[0, H]$. Given $M$ Monte Carlo simulation episodes drawn from a family of schedulers $\Pi$ (such as cost-first or contact-aware earliest-impact), let $\hat{G}_M \subseteq G^*(\mathcal{N})$ be the empirical temporal attack graph induced by the observed trajectories.

**Open Questions:**
1. **Exact Complexity of Temporal Attack-Graph Coverage Verification:** Given a contact-aware network $\mathcal{N}$ and an empirical subgraph $\hat{G}_M$, determine the computational complexity of deciding whether $\hat{G}_M$ covers at least a $(1 - \varepsilon)$-fraction of all distinct mission-impact equivalence classes (or minimal temporal attack paths) in $G^*(\mathcal{N})$, and identify tractable contact-window structure parameters (e.g., bounded pass-overlap width or periodic orbital pass count $K$) admitting polynomial-time coverage certification.
2. **Sample Complexity of Scheduler-Guided Temporal Coverage:** Under stochastic action success probabilities $p(a) < 1$ and contact-window truncation, establish tight finite-sample bounds on the minimum number of simulation episodes $M^*(\varepsilon, \delta, |V|, K)$ required to estimate the true coverage ratio $\mathrm{Cov}(\hat{G}_M, G^*(\mathcal{N}))$ within additive error $\varepsilon$ with confidence $1 - \delta$ (generalizing Good-Turing / missing-mass estimation to temporally constrained contact graphs).

## Known

In satellite-ground networks, cyber-physical reachability is governed by intermittent orbital contact windows (half-open time intervals derived from orbital ephemerides / two-line elements), multi-tick exploit execution durations, waiting actions, and critical telemetry, tracking, and command (TT&C) mission phases. In *SpaceNASim* (arXiv:2612.49646), Cody and Beling show across 1-, 3-, and 6-LEO spacecraft benchmarks (3,600 episodes over 48-hour contact traces) that static always-on penetration-testing models overestimate six-hour mission-impact probability by 39.5 percentage points and underestimate restricted mean time-to-impact by 3.10--3.78 hours.

To separate technical cyber compromises from true mission-consequence impacts, the authors propose constructing a **simulation-derived temporal attack graph** whose edges retain the action execution interval $[t_s, t_e)$, the reason for any contact/policy block, and the coupled mission state alongside the cyber state. However, because orbital contact schedules induce an exponentially large continuous/discrete time-expanded state space and stochastic action outcomes, rigorously evaluating how much of the true reachable temporal attack-graph space is covered by a finite ensemble of simulated trajectories remains unresolved. As the authors explicitly state:
> "Evaluating the coverage of such a graph remains an open question."

- **Primary Source Confirmation**: arXiv:2612.49646 (2026-12-31) introduces contact-aware satellite-ground penetration testing and simulation-derived temporal attack graphs retaining action intervals, block reasons, and mission state, explicitly stating that evaluating the coverage of such a graph remains an open question.
- **Openness Check (through 2026-12-31)**: Static attack-graph generation (MulVAL, Sheyner et al.) assumes time-invariant reachability, while temporal-graph reachability (Kempe-Kleinberg-Kumar) does not incorporate stochastic multi-tick actions, coupled mission-phase consequence predicates, or empirical missing-mass coverage certification.

## Sources

- [SpaceNASim: Contact-Aware Penetration-Testing Simulation for Satellite-Ground Systems (arXiv:2612.49646)](https://arxiv.org/abs/2612.49646)

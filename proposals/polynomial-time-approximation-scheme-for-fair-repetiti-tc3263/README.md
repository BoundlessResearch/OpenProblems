# Polynomial-Time Approximation Scheme for Fair Repetitive Scheduling on Unrelated Heterogeneous Machines with Arbitrary Release Dates

## Question

Resolve the open problem **Polynomial-Time Approximation Scheme for Fair Repetitive Scheduling on Unrelated Heterogeneous Machines with Arbitrary Release Dates** in Scheduling Theory — Fair Repetitive Scheduling on Heterogeneous Machines. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch751D4D6.Domain6.TC3263_PTASFairRepetitiveSchedulingReleaseDates` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3263` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Moritz Buchem, Nicole Megow, Marc Uetz, Leoni Winschermann (2026-12-14), arXiv:2612.22435v1 [cs.DS] (AAAI-27), Approximating Fair Repetitive Scheduling on Heterogeneous Machines (https://arxiv.org/abs/2612.22435) in Scheduling Theory — Fair Repetitive Scheduling on Heterogeneous Machines.

Background from the primary source abstract: We study a scheduling problem over time in which a recurring set of agents competes for processing resources across multiple periods, such as days. In each period, every agent submits one job, and the task is to compute one schedule per period in order to achieve fairness over the full planning horizon. For each agent, we sum its weighted completion times over all periods. We seek a sequence of schedules that minimizes the maximum of these sums over all agents. Our main results concern this problem, which we call fair repetitive scheduling, in the general setting of unrelated parallel machines. For this model, we obtain the first approximatio

Verbatim excerpt from the primary source abstract: "For that special case, we show that we can even approximate the optimal solution arbitrarily well in time polynomial in the number of agents, days and machines, if all jobs are released at the same time."

## Sources

- [Approximating Fair Repetitive Scheduling on Heterogeneous Machines (arXiv:2612.22435)](https://arxiv.org/abs/2612.22435)

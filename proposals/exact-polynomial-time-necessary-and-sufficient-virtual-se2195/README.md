# Exact Polynomial-Time Necessary-and-Sufficient Virtual-Deadline Schedulability for Multi-Segment Tasks on Preemptive CPU-Accelerator Platforms under EDF

## Question

Resolve the open problem **Exact Polynomial-Time Necessary-and-Sufficient Virtual-Deadline Schedulability for Multi-Segment Tasks on Preemptive CPU-Accelerator Platforms under EDF** in Operating Systems and Real-Time Scheduling — Preemptive CPU-Accelerator EDF. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch758D4D6.Domain4.SE2195_PreemptiveCpuAccelEDFExactSchedulabilityPolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2195` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Yidi Wang, Yezhou Zhang, Hyunjong Choi (2026-11-09), arXiv:2612.08075v1 [cs.OS], Scheduling Multi-Segment Tasks on Preemptive CPU-Accelerator Platforms under EDF (https://arxiv.org/abs/2612.08075) in Operating Systems and Real-Time Scheduling — Preemptive CPU-Accelerator EDF.

Background from the primary source abstract: Real-time tasks on heterogeneous platforms consisting of multiple CPUs and hardware accelerators are conventionally analyzed by treating accelerator segments as self-suspension intervals, ignoring inter-task contention and incurring significant analytical pessimism. Yet recent advances have made preemptive accelerator execution practical, opening the door to a fundamentally different analysis. In this paper, we consider periodic tasks partitioned across CPU cores and sharing one preemptive hardware accelerator (HA). Building on deadline decomposition, per-segment virtual deadlines and fixed release guards enforce precedence and shape resource demand. These assignments also affect accelerator preemption overhead, coupling deadline assignment with schedulability analysis. We develop a sufficient schedulability test that combines offset-aware demand analysis with bounds on assignment-dependent accelerator preemption overhead and non-preemptive blocking. An iterative linear-programming heuristic searches for virtual deadlines using a max-min normalized resource-slack objective, with every accepted assignment checked by the schedulability test. Synthetic experiments show schedulability gains of up to 49% (8.5% on average) over the best of the suspension-based, fixed-priority, and distributed deadline-assignment baselines, andquantify the trade-off between refinement rounds and analysis cost. An implementation and case study on NVIDIA Jetson using a modified preemptive-EDF GPU driver demonstrate practical feasibility, where LP-SB accepts a taskset that the proportional and equal-slack assignments reject and avoids all the accelerator preemptions they incur.

Verbatim excerpt from the primary source abstract: "An implementation and case study on NVIDIA Jetson using a modified preemptive-EDF GPU driver demonstrate practical feasibility, where LP-SB accepts a taskset that the proportional and equal-slack assignments reject and avoids all the accelerator preemptions they incur."

## Sources

- [Scheduling Multi-Segment Tasks on Preemptive CPU-Accelerator Platforms under EDF (arXiv:2612.08075)](https://arxiv.org/abs/2612.08075)

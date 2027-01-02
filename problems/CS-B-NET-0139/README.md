# Traffic-Aware Reusable Subring Scheduling for Heterogeneous All-to-Allv Collectives in Reconfigurable Optical Networks

## Question

Let $V = \{0, 1, \dots, n-1\}$ be a set of $n$ accelerator nodes interconnected by an optical circuit switch fabric providing degree $d \ge 2$ optical ports per node (with $d = 2$ corresponding to ring/subring topologies), link bandwidth $B > 0$, per-hop propagation latency $\alpha \ge 0$, and optical reconfiguration delay $\delta > 0$.

Given an arbitrary non-negative heterogeneous traffic demand matrix $D = (d_{ij}) \in \mathbb{R}_{\ge 0}^{n \times n}$ with $d_{ii} = 0$ representing an All-to-Allv collective (where node $i$ must deliver $d_{ij}$ bytes to node $j$), a *reusable-subring schedule* of length $K \ge 1$ consists of:
1. A sequence of $R + 1$ optical topologies $G_0, G_1, \dots, G_R$ on $V$, where each $G_r$ is a vertex-disjoint union of directed cycles (reusable subrings) of maximum degree at most $d$, incurring total reconfiguration delay $R \cdot \delta$.
2. A partition of the $K$ communication rounds into $R + 1$ contiguous epochs $E_0, E_1, \dots, E_R$, where during every round $t \in E_r$ traffic is routed solely over the active topology $G_r$ (with multi-hop store-and-forward allowed along subrings).
3. A valid flow decomposition delivering every demand $d_{ij}$ from $i$ to $j$ across the sequence of epochs, where the duration of epoch $E_r$ is
$$T(E_r) = \sum_{t \in E_r} \left(\alpha \cdot h_t + \frac{L_t}{B}\right),$$
with $h_t$ denoting the maximum hop count and $L_t$ denoting the maximum edge load (congestion) across all active optical links in round $t$.

The total collective completion time is
$$C(D; \{G_r\}, \{E_r\}) = R \cdot \delta + \sum_{r=0}^{R} T(E_r).$$

**Open Problem (NW1720):**
1. **Exact Complexity Characterization**: Determine the computational complexity of computing a minimum-completion-time reusable-subring schedule minimizing $C(D; \{G_r\}, \{E_r\})$ for general heterogeneous demand matrices $D \in \mathbb{R}_{\ge 0}^{n \times n}$, and identify structural classes of skewed matrices (e.g., low-rank, block-sparse, or power-law MoE routing matrices) that admit polynomial-time exact algorithms.
2. **Approximation Guarantee**: Establish whether there exists a constant-factor polynomial-time approximation algorithm (independent of $n$, $\delta/\alpha$, and the demand skew ratio $\max_{d_{ij}>0} d_{ij} / \min_{d_{ij}>0} d_{ij}$) for traffic-aware reusable-subring scheduling, or prove a super-constant hardness-of-approximation lower bound.

## Known

Optical circuit switches (OCSs) allow AI data-center fabrics to reconfigure physical topologies at runtime, but millisecond-scale optical switching delays $\delta > 0$ make per-step reconfiguration prohibitively expensive for latency-sensitive collectives. Juerss and Schmid (2026) introduce Bridge, a schedule-synthesis framework that amortizes OCS reconfiguration overhead across Bruck's collective communication algorithm by reusing connected optical subrings across multiple communication rounds. For uniform All-to-All and Reduce-Scatter/AllReduce traffic on $n$ nodes, Bridge computes optimal sparse reconfiguration counts $R^{\star} \in \{0, \dots, s-1\}$ in polynomial time, achieving $3\times$ to $10\times$ speedups over static baselines and up to $1.5\times$ to $6.6\times$ speedups over Ring AllReduce.

However, distributed Mixture-of-Experts (MoE) training and sparse inference execute All-to-Allv collectives characterized by highly skewed, heterogeneous demand matrices where token volumes vary sharply across node pairs. In Section 5, the authors explicitly note that while reusable subring structures remain applicable, skewed traffic volumes alter which optical reconfigurations are worthwhile, leaving traffic-aware reusable schedule optimization open.

The exact verbatim quote appears in Section 5 of Juerss and Schmid (arXiv:2605.12766, 2026-05-12) immediately before Section 6 (Conclusion) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper solves only the uniform-traffic Bruck setting (All-to-All and uniform Reduce-Scatter/AllReduce) and leaves traffic-aware heterogeneous reusable-subring scheduling explicitly unresolved.

Primary source open-problem statement: "Extending Bridge to traffic-aware reusable schedules that explicitly account for heterogeneous communication volumes remains future work."

## Sources

- [Bridge: Optimizing Collective Communication Schedules in Reconfigurable Networks with Reusable Subrings (arXiv:2605.12766)](https://arxiv.org/abs/2605.12766)

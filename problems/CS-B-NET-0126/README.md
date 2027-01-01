# Worst-Case Synchronization-Error and Edge-Utilization Tradeoff Bounds for Collaborative Digital-Twin Provisioning in Vehicular Networks

## Question

Consider a software-defined vehicular Mobile Edge Computing (MEC) network with $M$ edge servers of compute capacities $\{C_j\}_{j=1}^M$ and time-varying wireless-backhaul latencies $\{\tau_{ij}(t)\}$ serving $V$ mobile connected autonomous vehicles (CAVs), each maintaining a real-time Digital Twin (DT) whose state drifts at rate $\sigma_i > 0$ between synchronized updates (Shahriar et al., arXiv:2508.11574v1, IEEE GLOBECOM 2025). While simulation-trained collaborative task provisioning empirically achieves synchronization errors down to 5% at up to 99.5% edge utilization, no analytical Pareto frontier is known for online DT migration and compute allocation under non-stationary mobility. Establish: (1) an exact minimax lower bound on the worst-case time-averaged DT synchronization error $\bar{\delta}(\rho)$ as a function of target edge compute utilization $\rho \in (0, 1)$, vehicle handover rate $\mu$, and link latency budget; and (2) an online decentralized provisioning policy with provable competitive ratio against an offline clairvoyant migrator that guarantees bounded synchronization error without queueing instability as $\rho \to 1^-$.

## Known

Digital Twins hosted at the mobile edge underpin low-latency safety coordination and control for connected autonomous vehicles, where high server utilization risks sudden queueing delays and state desynchronization. Shahriar et al. (arXiv:2508.11574v1, IEEE GLOBECOM 2025) demonstrate strong empirical synchronization and utilization in CAV simulations, leaving formal online competitive bounds and stability-error Pareto frontiers open.

## Sources

- [Intelligent Edge Resource Provisioning for Scalable Digital Twins of Autonomous Vehicles (arXiv:2508.11574)](https://arxiv.org/abs/2508.11574)

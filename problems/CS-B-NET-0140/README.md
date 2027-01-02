# Optimal Fault-Tolerant Collective Remapping and Optical Circuit Reconfiguration for Multi-Plane Direct-Connect AI Fabrics

## Question

Let $V = \{0, 1, \dots, N-1\}$ be $N \ge 4$ accelerators connected via $P \ge 2$ Optical Circuit Switch (OCS) planes. Each plane $p \in \{1, \dots, P\}$ realizes a directed permutation (matching) $\pi_p : V \to V$ (e.g., a Hamiltonian cycle / ring ordering) with link bandwidth $B > 0$ and optical reconfiguration switching latency $\tau_{\text{ocs}} > 0$ whenever $\pi_p$ is modified to a new permutation $\pi_p'$.

Suppose an adversarial failure event $(F_E, F_P)$ disables a set of physical optical links/transceivers $F_E \subseteq \{(p, u, \pi_p(u))\}$ ($|F_E| \le f$) and a set of entire OCS planes $F_P \subseteq \{1, \dots, P\}$ ($|F_P| \le s < P$). For a target collective operation $\mathcal{C} \in \{\text{AllReduce}(M), \text{AllToAll}(M)\}$ of message size $M$ bytes per accelerator, a **fault-tolerant recovery plan** $(\{\pi_p'\}_{p \notin F_P}, \mathcal{S})$ chooses:
1. Updated surviving OCS configurations $\pi_p'$ respecting the physical port-failure set $F_E$ (no surviving circuit may use a failed transceiver port), incurring reconfiguration stall $\Delta_{\text{reconf}} = \tau_{\text{ocs}} \cdot \mathbb{I}[\exists p, \pi_p' \neq \pi_p]$;
2. A valid collective communication schedule $\mathcal{S}$ executing $\mathcal{C}$ over the surviving multi-plane graph $G' = (V, \bigcup_{p \notin F_P} \pi_p')$ with completion time $T_{\text{coll}}(\mathcal{S}, G', M)$.

Define the **steady-state preserved throughput ratio** $\rho(G', \mathcal{C}) = T_{\text{coll}}^{\text{healthy}}(M) / T_{\text{coll}}(\mathcal{S}, G', M) \in (0, 1]$.

**Open Problem (`NW1718`)**:
1. **Tight Fault-Tolerance Throughput Bound**: For arbitrary $(N, P, f, s)$ and heterogeneous initial plane orderings $\{\pi_p\}_{p=1}^P$, characterize the exact worst-case maximum preserved throughput $\rho^*(N, P, f, s)$ achievable for `AllReduce` and `AllToAll` (a) *without* optical circuit reconfiguration ($\pi_p' = \pi_p$, remapping collectives only), and (b) *with* bounded-fanout OCS reconfiguration ($\pi_p' \neq \pi_p$ touching at most $k$ optical ports).
2. **Minimum-Disruption Circuit Remapping Complexity**: Determine the exact computational complexity of finding surviving permutations $\{\pi_p'\}$ that maximize collective throughput $\rho(G', \mathcal{C})$ while minimizing the number of reconfigured optical ports $\sum_{p \notin F_P} |\{u \in V : \pi_p'(u) \neq \pi_p(u)\}|$ (so unaffected flows experience zero optical switching blackout).
3. **Proactive Plane-Permutation Co-Design**: Construct explicit families of $P$ initial optical ring permutations $\{\pi_1, \dots, \pi_P\}$ (e.g., via edge-disjoint Hamiltonian decompositions or algebraic expander rings) that maximize worst-case $(f, s)$-fault-tolerant `AllReduce` throughput *without* requiring OCS reconfiguration, and prove matching cut-set upper bounds.

## Known

Modern AI training and inference clusters increasingly replace packet-switched electrical Clos networks with direct-connect Optical Circuit Switch (OCS) fabrics, where $N$ accelerators connect across $P$ independent OCS planes and each plane $p \in \{1, \dots, P\}$ configures a physical permutation (such as a ring or torus order) over the $N$ nodes. Unlike electrical Multipath Reliable Connection (MRC) over symmetric Clos planes, direct-connect optical planes can induce *different* ring orderings across planes and suffer correlated link flaps, NIC port faults, or whole-OCS plane failures that immediately stall synchronous collectives (`AllReduce`, `AllToAll`).

Ding, Pradeep, and Singh [arXiv:2610.30551] propose Optical MRC (OMRC), which dynamically remaps collective schedules and optical circuits around link and OCS failures without restarting the ML job -- preserving 95.7% of training throughput, restoring stalled inference, and achieving 4.7x MRC's simulated bandwidth. Yet the underlying combinatorial optimization problem -- characterizing the exact maximum achievable collective throughput and minimum OCS reconfiguration disruption under arbitrary $f$-link and $s$-plane failure patterns across heterogeneous optical ring permutations -- lacks a complete mathematical characterization.

## Sources

- [OMRC: Multipath Reliability for Direct-Connect Optical Interconnects (arXiv:2610.30551)](https://arxiv.org/abs/2610.30551)

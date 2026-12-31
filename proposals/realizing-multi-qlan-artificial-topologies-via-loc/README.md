# Realizing Multi-QLAN Artificial Topologies via Local Operations on n-Star Graph States

## Question

In a hierarchical Quantum Hub interconnecting $n \ge 3$ Quantum Local Area Networks (QLANs), each QLAN has a central orchestrator node connected to a set of client nodes in a physical star topology, while orchestrators are interconnected across QLANs by point-to-point quantum channels. Distributing a star graph state within each QLAN and entangling the orchestrators yields an **$n$-star graph state** (extending the two-QLAN bi-star graph state).

Single-qubit Pauli measurements and local Clifford unitaries on a graph state $|G\rangle$ correspond combinatorially to sequences of **local complementations** $\tau_v(G)$ and **vertex deletions** $G - v$ on the associated simple graph $G$ (up to local Pauli corrections).

**Open Problem (Cacciapuoti et al., 2026, Section 4, p. 14):**
For $n \ge 3$ QLANs sharing an $n$-star multipartite entangled graph state, determine whether all four primary inter-QLAN artificial-topology archetypes—**peer-to-peer**, **client hand-over**, **role delegation**, and **extranet**—can be implemented using only local operations and measurements (LOCC / local Clifford operations and single-qubit Pauli measurements) on the $n$-star graph state, and characterize the exact conditions (on $n$, client counts, and inter-orchestrator connectivity) under which each archetype is reachable.

## Known

- **Complete realization for $n = 2$ QLANs (bi-star graph state):** Chen, Illiano, Cacciapuoti, and Caleffi (2025) proved that when two QLANs share a bi-star graph state $|S_{n_1, n_2}\rangle$ (two star graphs joined by an edge between their central orchestrators), all four inter-QLAN artificial-topology archetypes—hierarchical and pure peer-to-peer, role delegation, clients hand-over, and extranet—can be synthesized deterministically (up to local Pauli corrections) using only local operations and single-qubit Pauli measurements, without additional quantum communication.
- **Graph-state manipulation calculus:** Local Clifford equivalence of graph states is completely characterized by sequences of local complementations $\tau_v$, and single-qubit Pauli-$Z$, Pauli-$Y$, and Pauli-$X$ measurements induce $G - v$, $\tau_v(G) - v$, and $\tau_{b_0}(\tau_v(\tau_{b_0}(G)) - v)$ (for any neighbor $b_0 \in N(v)$), respectively.
- **Multi-star GHZ extraction and neighbor connectivity:** Blanco, Fernández-Veiga, Fernández-Vilas, and Díaz-Redondo (2025) extended bi-star analyses to multi-star configurations of $m$ switches and $n$ clients per switch, studying the largest GHZ state and maximum neighbor connectivity achievable via local operations, but did not resolve reachability of the four inter-QLAN artificial-topology archetypes.
- **Continued openness through 2026:** The published journal version of Cacciapuoti et al. (*Phil. Trans. R. Soc. A*, February 2026; `arXiv:2506.02920v3`, January 2026) explicitly leaves the $n$-star ($n \ge 3$) realizability of the four primary inter-QLAN archetypes open.
- **Lean 4 formalization note:** Staged prose-only; the bundled `Module02_Networks.lean` (`NW1238_OpenProblem`) is trivially provable by taking `minFid := 1` (since `0 < qlanResidualFidelity q <= 1` holds unconditionally by structure invariants) and does not model graph states, local complementation, or the four archetypes, whose general $n$-QLAN target graph definitions are only sketched pictorially for $n = 3$ in Figure 9 of the source paper.

In the primary source ([arXiv:2506.02920](https://arxiv.org/abs/2506.02920)), the authors state verbatim: "We discuss the topological constraints of such a scaling and identify open challenges, including entanglement routing and synchronization."

## Sources

- Angela Sara Cacciapuoti, Claudio Pellitteri, Jessica Illiano, Laura d'Avossa, Francesco Mazza, Siyi Chen, and Marcello Caleffi, *Quantum Data Centres: Why Entanglement Changes Everything*, *Philosophical Transactions of the Royal Society A* 384(2315) (2026), 20240518, [`arXiv:2506.02920v3`](https://arxiv.org/abs/2506.02920) [quant-ph], January 8, 2026 (Section 3.2, pp. 10–12; Section 4, pp. 13–14; Figure 9, p. 12).
- Siyi Chen, Jessica Illiano, Angela Sara Cacciapuoti, and Marcello Caleffi, *Entanglement-based artificial topology: Neighboring remote network nodes*, *IEEE Open Journal of the Communications Society* 6 (2025), 2220–2238, [`doi:10.1109/OJCOMS.2025.3551292`](https://doi.org/10.1109/OJCOMS.2025.3551292).
- Mateo M. Blanco, Manuel Fernández-Veiga, Ana Fernández-Vilas, and Rebeca P. Díaz-Redondo, *From Physical to Logical: Graph-State-Based Connectivity in Quantum Networks*, [`arXiv:2509.08384v1`](https://arxiv.org/abs/2509.08384) [quant-ph], September 10, 2025.

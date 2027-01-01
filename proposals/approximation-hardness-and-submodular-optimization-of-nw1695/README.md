# Approximation Hardness and Submodular Optimization of Blast-Radius-Driven Remediation Scheduling in Inter-Domain Telecom Signaling Graphs

## Question

Let $G = (V \cup \{x_P\}, E)$ be a directed telecom signaling and interface-coupling graph, where $V$ denotes internal core network functions, $x_P$ denotes an external roaming partner boundary node, and each directed edge $e = (u, v) \in E$ carries an interface-coupling weight $w_e \in (0, 1]$ and protocol class (e.g., GTP, SS7, Diameter, SBA). Each node $v \in V$ has a local risk score $r_v \in [0, R_{\max}]$ and criticality weight $c_v > 0$.

For any subset of applied remediations $S \subseteq \mathcal{F}$ (where each remediation action $a \in \mathcal{F}$ has operational deployment cost $\mathrm{cost}(a) > 0$ and modifies a subset of local risks $r_v(S)$ and/or removes or attenuates interface edges $w_e(S)$), define the topological blast radius
$$R_{\mathrm{blast}}(S) = \sum_{u \in V \cup \{x_P\}} \alpha_u \sum_{v \in \mathrm{Reach}_{G(S)}(u)} c_v \cdot \mathrm{PathRisk}_{G(S)}(u, v),$$
where $\mathrm{PathRisk}_{G(S)}(u, v)$ aggregates edge-coupling weights along paths from $u$ to $v$ (via either strongest-path probability or damped reachability attenuation) and $\alpha_{x_P} > 0$ weights external partner exposure. Given an operational remediation budget $B > 0$, the **Blast-Radius Minimization Problem** seeks
$$S^* \in \arg\max_{S \subseteq \mathcal{F},\; \sum_{a \in S} \mathrm{cost}(a) \le B} \left(R_{\mathrm{blast}}(\emptyset) - R_{\mathrm{blast}}(S)\right).$$

**Open Questions:**
1. **Exact Approximation Threshold Under Coupled Edge-and-Node Remediations:** Determine whether the blast-radius reduction objective $f(S) = R_{\mathrm{blast}}(\emptyset) - R_{\mathrm{blast}}(S)$ is monotone submodular or non-submodular when remediations simultaneously reduce node risks $r_v$ and sever shared signaling interfaces (including external partner links incident to $x_P$). Establish tight polynomial-time approximation ratios (or NP-hardness of approximation bounds beyond $1 - 1/e$) for budgeted blast-radius minimization on bounded-treewidth and general telecom signaling graphs.
2. **Online Sequential Remediation Under Dynamic Re-Verification:** When each applied remediation $a_t$ triggers verification probes that reveal previously hidden edges or misconfigured partner exposures at $x_P$, characterize the optimal competitive ratio of adaptive blast-radius-driven remediation policies compared to the offline full-topology optimum $S^*$.

## Known

Multi-generation telecom core networks combine heterogeneous network functions, signaling interfaces (such as GTP, Diameter, SS7, and HTTP/2 SBA), and external roaming partner interconnections. In arXiv:2612.48555, Elfeky et al. build a knowledge-based topology-aware security assurance framework that infers an asset-and-interface graph using first-order logic, computes local vulnerability/compliance risk scores, and evaluates topological blast radius $R_{\mathrm{blast}}$ across reachable nodes, including an external partner node $x_P$.

However, their remediation prioritization ranks fixes using local node-type criticality and finding counts rather than directly optimizing the resulting change $\Delta R_{\mathrm{blast}}$ in topological blast radius across the signaling graph (including exposure of external roaming partners $x_P$). As the authors explicitly state in Section VI:
> "Incorporating changes in Rblast, including exposure of the external partner node xP (Section IV), remains future work (Section X)."

- **Primary Source Confirmation**: arXiv:2612.48555 (2026-12-30) models $R_{\mathrm{blast}}$ and external partner exposure $x_P$, prioritizes fixes by local node-type criticality, and explicitly leaves optimizing changes in $R_{\mathrm{blast}}$ (including $x_P$ exposure) to future work.
- **Openness Check (through 2026-12-31)**: Classical network interdiction and influence-blocking problems assume single-type edge deletion or monotone IC/LT cascades, whereas coupled node-risk/edge-attenuation blast-radius reduction with external partner boundary exposure $x_P$ in multi-protocol telecom graphs remains uncharacterized.

## Sources

- [A Knowledge-Based Framework for Topology-Aware Security Assurance in Mobile Networks (arXiv:2612.48555)](https://arxiv.org/abs/2612.48555)

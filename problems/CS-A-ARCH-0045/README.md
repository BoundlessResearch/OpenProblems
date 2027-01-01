# Thermal-Yield-Bandwidth Co-Optimization and Deadlock-Free Protocol-Bridged Routing on Heterogeneous Panel-Scale AI Substrates

## Question

1. **Minimum Escape-VC Overhead for Multi-Vendor Deadlock Freedom**: Given $K \ge 2$ distinct vendor chiplet protocols with heterogeneous native VC counts on a panel grid with up to $f$ link/site defects, determine the minimum number of bridge escape virtual channels $v_{\mathrm{esc}}^*(K, f)$ necessary and sufficient to guarantee deadlock-free minimal (or bounded-stretch) routing across arbitrary heterogeneous placements $\phi$.
2. **Thermal-Bandwidth Pareto Frontier**: Characterize the worst-case collective throughput loss (all-reduce / all-to-all) incurred by enforcing both the panel thermal envelope $T(\phi) \le T_{\max}$ and vendor-agnostic bridge-hop bounds relative to a thermally unconstrained homogeneous 256-accelerator panel.
3. **Fault-Tolerant Reconfiguration Complexity**: Determine whether computing a thermally feasible, deadlock-free remapping of a logical 256-accelerator collective topology onto a defect-bearing heterogeneous panel admits a polynomial-time constant-factor approximation, or is APX-hard even on $2$D mesh panels.

## Known

Conventional AI datacenters scale outward across racks, paying a steep infrastructure tax in hierarchical networking hardware, electrical-optical conversions, and cross-rack bandwidth mismatches. Miller et al. (2026) investigate scaling inward via panel-scale computing: integrating independently manufactured heterogeneous chiplets onto a single large panel substrate (modeling a system that folds a 256-accelerator multi-rack cluster into one panel).

While panel-level packaging allows known-good dies from multiple vendors to be co-packaged alongside high-bandwidth long-reach substrate interconnects, assembling a 256-accelerator heterogeneous panel introduces an unresolved architectural co-design problem: chiplets from different vendors use distinct native coherence/transport protocols and virtual-channel (VC) credit semantics, exhibit non-uniform thermal dissipation densities, and suffer spatially correlated assembly/bond defects across the large panel. Designing provably deadlock-free protocol-bridged routing and thermally feasible, fault-tolerant chiplet placement across heterogeneous multi-vendor panels remains open.

Primary source open-problem statement: "However, building a panel-scale system from existing heterogeneous devices and avoiding vendor lock-in remains a challenge."

## Sources

- [Toward Panel-Scale AI Systems (arXiv:2612.48458)](https://arxiv.org/abs/2612.48458)

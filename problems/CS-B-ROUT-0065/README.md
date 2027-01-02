# Exact Approximation and Online Competitive Ratio for Transition-Penalized GSNR-Constrained Protected Routing in Hybrid Hollow-Core and Single-Mode Fiber Networks

## Question

Let $G = (V, E)$ be an optical backbone graph where every edge $e \in E$ has a binary fiber type $\tau(e) \in \{\text{HCF}, \text{SMF}\}$, a physical-layer inverse-GSNR noise accumulation $q(e) > 0$, a wavelength/spectrum capacity $W(e) \in \mathbb{Z}_{>0}$, and a propagation latency $\ell(e) > 0$. For any simple path $P = (e_1, \dots, e_k)$ in $G$, define its fiber-transition count
$$\text{tr}(P) = \sum_{j=1}^{k-1} \mathbf{1}\bigl[\tau(e_j) \ne \tau(e_{j+1})\bigr].$$
A lightpath $P$ is *GSNR-feasible* for modulation threshold $\Gamma_{\min} > 0$ if
$$\sum_{e \in P} q(e) + \Delta_{\text{trans}} \cdot \text{tr}(P) \le \frac{1}{\Gamma_{\min}},$$
where $\Delta_{\text{trans}} > 0$ is the per-transition splice GSNR penalty.

Given a sequence of connection requests $r_1, \dots, r_T$ where each request $r_i = (s_i, t_i, w_i)$ requires a pair of link-disjoint GSNR-feasible paths $(P_i^{\text{work}}, P_i^{\text{prot}})$ assigned a contiguous spectrum slot of width $w_i$ on each link (under dedicated $1+1$ or shared protection), accepting $r_i$ yields carried-traffic reward $w_i$ while incurring splice-transition operational cost $\lambda \cdot (\text{tr}(P_i^{\text{work}}) + \text{tr}(P_i^{\text{prot}}))$.

**Open Problem (NW1723):**
1. **Offline Bicriteria Approximability**: For fixed spectrum capacity $W$ and arbitrary hybrid topologies $G$ with $\tau: E \to \{\text{HCF}, \text{SMF}\}$, determine whether maximizing net carried traffic minus transition cost $\sum_{i \in S} \bigl(w_i - \lambda (\text{tr}(P_i^{\text{work}}) + \text{tr}(P_i^{\text{prot}}))\bigr)$ subject to link-disjointness and GSNR feasibility admits a constant-factor polynomial-time approximation (or bicriteria $(1-\epsilon, 1+\delta)$ approximation relaxing GSNR threshold by $\delta$), or prove strong NP-hardness of approximation even on planar backbone topologies.
2. **Online Competitive Ratio**: Under dynamic online connection arrivals and departures (Erlang traffic), establish tight upper and lower bounds on the competitive ratio of online transition-aware protected routing as a function of the transition penalty $\Delta_{\text{trans}}$, maximum path length $L$, and HCF deployment fraction $p \in (0, 1)$.

## Known

Incremental deployment of ultra-low-latency, low-nonlinearity Hollow-Core Fiber (HCF) inside existing Single-Mode Fiber (SMF) optical backbones creates hybrid fiber topologies where lightpaths traverse both HCF and SMF spans. Every HCF-SMF boundary requires a physical fiber splice that incurs a non-trivial Generalized Signal-to-Noise Ratio (GSNR) transition penalty $\Delta_{\text{trans}} > 0$ and elevated splice-failure unavailability. Saber and Jiang (2026) evaluate six protected routing heuristics (including transition-penalty-aware routing TPAR, GSNR/transition joint GFJ, and bounded-detour BD-TPAR) across six reference topologies and five HCF deployment fractions at $300$ Erlang, observing a sharp empirical tradeoff: the strongest transition minimizers halve the mean transition count at the cost of a $20\%$ to $25\%$ carried-traffic throughput penalty, and no single heuristic dominates across all load regimes and operator cost structures.

Despite this empirical characterization, no exact combinatorial complexity classification, approximation algorithm, or online competitive analysis exists for GSNR-feasible link-disjoint protected routing with non-additive fiber-type transition penalties.

## Sources

- [Transition-Aware Routing in Hybrid Hollow-Core/Single-Mode Fiber Networks: A Cost--Throughput Investigation (arXiv:2607.14324)](https://arxiv.org/abs/2607.14324)

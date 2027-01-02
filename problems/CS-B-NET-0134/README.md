# Zero-Shot Topology-Generalization and Bounded-Failure Competitive Guarantees for Distributed Multi-Agent SRv6 Traffic Engineering

## Question

Let $G = (V, E, c)$ be a directed backbone network with capacities $c : E \to \mathbb{R}_{>0}$, and let $F \subseteq E$ be an unknown failure set of size $|F| \le k$ (covering correlated shared-risk link group failures) yielding residual graph $G_F = (V, E \setminus F, c)$. At discrete epoch $t$, a non-stationary traffic demand matrix $D^{(t)} \in \mathbb{R}_{\ge 0}^{|V| \times |V|}$ arrives (drawn from an evolving distribution $\mathcal{P}_t$ with bounded Wasserstein drift $W_1(\mathcal{P}_t, \mathcal{P}_{t+1}) \le \Delta$).

Each ingress node $u \in V$ runs a decentralized local agent $\pi_u$ with $r$-hop local neighborhood state $o_u^{(t)}$ (message-passing depth $r$) and bounded SRv6 segment-list depth $h \ge 1$, selecting splitting weights $w_{u,v,p}^{(t)} \ge 0$ ($\sum_{p \in \mathcal{P}_{u,v}^{(h)}(G_F)} w_{u,v,p}^{(t)} = 1$) over candidate $h$-segment SRv6 paths. Let
$$\text{MLU}(G_F, D^{(t)}, w^{(t)}) = \max_{e \in E \setminus F} \frac{1}{c(e)} \sum_{(u,v)} D_{u,v}^{(t)} \sum_{p \ni e} w_{u,v,p}^{(t)}$$
and let $\text{OPT}(G_F, D^{(t)})$ denote the centralized offline minimum MLU.

**Open Problem**:
1. **Local-Observability Approximation Lower Bound Under Unseen Topologies & $k$-Failures**: For any decentralized $r$-hop message-passing policy class $\Pi_r$ trained on a source family of topologies $\mathcal{G}_{\text{train}}$ and deployed zero-shot (or with $s$-step lightweight adaptation) on an unseen operational topology $G' \notin \mathcal{G}_{\text{train}}$ experiencing up to $k$ correlated link failures, determine the tight worst-case normalized MLU ratio
   $$\rho^*(r, h, k, \Delta) = \inf_{\pi \in \Pi_r} \sup_{G', |F| \le k, D^{(1:T)}} \frac{\text{MLU}(G'_F, D^{(t)}, \pi(o^{(t)}))}{\text{OPT}(G'_F, D^{(t)})}$$
   as an explicit function of local observability radius $r$, SRv6 segment depth $h$, failure multiplicity $k$, and traffic drift $\Delta$.
2. **Sample-Efficient Online Adaptation Complexity**: Prove tight upper and lower bounds on the minimum number of online adaptation epochs $T_{\text{adapt}}(\epsilon, \delta)$ required for a decentralized SRv6 multi-agent controller to recover within $(1 + \epsilon)$ of the best in-class fixed-topology policy after an abrupt topology change ($G \to G'$) or non-stationary traffic regime shift without centralized retraining.

## Known

Segment Routing over IPv6 (SRv6) enables fine-grained source-routed traffic engineering (TE) across wide-area and backbone networks by encoding explicit waypoint segments in packet headers. Centralized LP-based TE solvers struggle to react at millisecond timescales under bursty traffic and link failures, while single-agent RL controllers suffer from poor scalability and global-state staleness.

Chen et al. (2026, arXiv:2611.01831) introduce `MATE`, a topology-aware distributed multi-agent traffic engineering framework for SRv6 scheduling that achieves lower median normalized maximum link utilization (MLU) than `FIGRET` across most tested link-failure scenarios while maintaining $2.05$ to $3.14\text{ ms}$ mean neural-inference latency. However, like prior GNN/MARL traffic-engineering systems, `MATE` is trained on fixed topology families and synthetic failure/traffic regimes; the authors explicitly highlight lightweight adaptation to **unseen topologies**, **evolving traffic distributions**, and **larger operational networks with diverse multi-link failure patterns** as unresolved future work.

Primary source open-problem statement: "Future work will investigate lightweight adaptation to unseen topologies and evolving traffic distributions, and will evaluate MATE in larger operational networks with more diverse failure patterns."

## Sources

- [MATE: Multi-Agent Traffic Engineering for Topology-Aware Distributed SRv6 Scheduling under Bursty Traffic (arXiv:2611.01831)](https://arxiv.org/abs/2611.01831)

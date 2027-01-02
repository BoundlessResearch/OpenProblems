# Distributionally Robust Multi-Period Routing and Spectrum Allocation under Multi-Step Traffic Forecast Uncertainty in Elastic Optical Networks

## Question

Let $G = (V, E)$ be an elastic optical network where each fiber link $e \in E$ provides $F \in \mathbb{Z}_{>0}$ ordered frequency slots $\{1, \dots, F\}$. Consider a discrete multi-period planning horizon $t = 1, \dots, H$ serving a set of origin-destination demand pairs $\mathcal{D}$. At $t = 0$, a multi-step forecaster outputs, for each demand $d \in \mathcal{D}$ and future step $t \in \{1, \dots, H\}$, an ambiguity set $\mathcal{P}_{d, t}$ of probability distributions (e.g., Wasserstein ball of radius $\rho_t$ increasing in $t$, or moment-bounded support $[\hat{\mu}_{d, t} - \Delta_{d, t}, \hat{\mu}_{d, t} + \Delta_{d, t}]$) governing the realized slot demand $W_{d, t} \in \mathbb{Z}_{\ge 0}$.

A *multi-period Routing and Spectrum Allocation (RSA) policy* selects, for each demand $d$ and period $t$, a path $P_{d, t}$ and contiguous spectrum interval $[s_{d, t}, s_{d, t} + w_{d, t} - 1] \subseteq \{1, \dots, F\}$ satisfying:
1. **Spectrum Continuity and Non-Overlap**: Any two demands sharing an edge $e \in E$ in period $t$ must receive disjoint contiguous slot intervals.
2. **Disruption Budget**: Changing a demand's path or starting slot between $t - 1$ and $t$ incurs a service-disruption penalty $\gamma_{\text{dis}} \cdot \mathbf{1}[(P_{d, t}, s_{d, t}) \ne (P_{d, t-1}, s_{d, t-1})]$.
3. **Distributionally Robust Chance Constraint**: The worst-case under-provisioning (blocking) probability over the ambiguity set satisfies
$$\sup_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\Bigl(\exists d \in \mathcal{D},\; w_{d, t} < W_{d, t}\Bigr) \le \epsilon, \qquad \forall t \in \{1, \dots, H\}.$$

The objective is to minimize total peak spectrum utilization plus disruption cost $\max_{e, t} U_{e, t} + \lambda \sum_{d, t} \gamma_{\text{dis}} \mathbf{1}[\text{reconfig}_{d, t}]$.

**Open Problem (NW1725):**
1. **Price of Forecast Uncertainty**: Establish tight upper and lower bounds on the *price of uncertainty* (ratio of optimal distributionally robust peak spectrum usage to the hindsight deterministic multi-period ILP optimum) as a function of horizon length $H$, ambiguity radius $\rho_t$, risk level $\epsilon$, and disruption penalty $\gamma_{\text{dis}}$.
2. **Scalable Approximation with Provable Guarantees**: Determine whether there exists a polynomial-time bicriteria approximation algorithm (avoiding exponential-time multi-period ILP solving) for distributionally robust multi-period RSA with contiguous slot constraints, or prove strong APX-hardness even on bounded-degree ring/mesh optical topologies.

## Known

Elastic Optical Networks (EONs) allocate contiguous frequency-slot blocks (FSUs) dynamically across fiber links to serve time-varying traffic demands. Savva et al. (2026) investigate multi-period optical network planning using multi-step machine-learning traffic forecasts (over horizons such as $2$ hours ahead), comparing an exact multi-period Integer Linear Program (ILP) against scalable heuristics (`MAD-SA` and `MMD-SA`) across blocking probability, service disruptions, over-provisioning, and under-provisioning.

However, point forecasts of multi-step traffic inevitably exhibit growing prediction error variance across the planning horizon $h = 1, \dots, H$. Treating point forecasts as deterministic causes either spectrum under-provisioning (triggering connection blocking or disruptive re-routing) or ad-hoc margin over-provisioning (wasting scarce optical spectrum). In Section 5, Savva et al. explicitly leave incorporating forecast uncertainty into multi-period optical spectrum planning to further improve spectrum savings as open future work.

The exact verbatim quote appears at the end of Section 5 (Conclusions) of Savva et al. (arXiv:2605.25573, 2026-05-25) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper uses deterministic point forecasts and explicitly leaves uncertainty-aware spectrum planning open.

Primary source open-problem statement: "Future work entails the consideration of uncertainty to further improve spectrum savings."

## Sources

- [Leveraging Multi-Step Traffic Forecasts for Multi-Period Planning Optical Networks (arXiv:2605.25573)](https://arxiv.org/abs/2605.25573)

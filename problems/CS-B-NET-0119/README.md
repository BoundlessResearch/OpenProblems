# Percolation and False-Accusation Suppression Bounds for Contradiction-Rejecting Decentralized V2V Misbehavior Alert Dissemination

## Question

1. **Percolation Phase Separation in Dense Urban Topologies**: As vehicle density $\rho$ increases (moving from low-density highway to dense urban intersections), determine the exact critical conditions on $(\rho, R_{\mathrm{obs}}/R, \beta, p_{\mathrm{FP}}, \varepsilon_{\mathrm{sens}})$ under which contradiction-rejection forwarding achieves strict phase separation:
   $$R_{\mathrm{true}}(\phi, \rho, \beta) \to 1 - o(1) \quad \text{while} \quad R_{\mathrm{false}}(\phi, \rho, \beta) = O(1 / |V|)$$
   (exponential extinction of forged/false accusations beyond the immediate 1-hop neighborhood of the accuser).
2. **Information Gap Between Separate vs. Integrated Agents**: Quantify the exact minimax reduction in $R_{\mathrm{false}}$ achievable when the forwarding rule sees raw physical-layer/kinematic evidence $e$ (integrated agent) versus only binary/calibrated detector scores (separate agent) once local contradiction rejection is enabled.
3. **Resilience Against Selective-Contradiction Evasion**: Characterize the maximum false-accusation reach an adversary can still force by forging alerts that target honest vehicles outside the direct sensing radius $R_{\mathrm{obs}}$ of most nearby relays.

## Known

When connected vehicles operate outside the coverage of roadside units (RSUs), vehicles that detect local misbehavior must warn peers directly over Vehicle-to-Vehicle (V2V) links, and every receiving vehicle must decide whether to relay or drop incoming alerts in the presence of Byzantine attackers that drop, forge, or tamper with alerts. Medam (2026) evaluated architectural separation between misbehavior detection and alert dissemination on the VeReMi NextGen low-density highway benchmark ($15$ attack types): naive flooding carries more false accusations than true alerts under the rule-based CaTCH detector; with a learned detector, a separate dissemination agent cuts mistaken-accusation reach by $67\%$ relative to flooding while preserving $89\%$ of true-alert reach, and an integrated agent with access to raw evidence improves these figures to $80\%$ reduction and $92\%$ true-alert reach.

However, vehicles also possess direct local sensor/beacon observations of nearby transmitters that may directly contradict a forged or mistaken incoming alert. Analyzing a decentralized **contradiction-rejection forwarding rule** -- where receivers suppress alerts that conflict with their own local observations -- and establishing its exact percolation thresholds in dense urban V2V topologies under adversarial alert forgery remains open.

Primary source open-problem statement: "Future work should evaluate a rule by which receivers reject alerts that contradict their own observations, and repeat the comparison in the denser urban and 7 AM scenarios of the dataset."

## Sources

- [Separating Detection and Dissemination Agents for V2X Misbehavior Alerts Without a Roadside Unit (arXiv:2612.48833)](https://arxiv.org/abs/2612.48833)

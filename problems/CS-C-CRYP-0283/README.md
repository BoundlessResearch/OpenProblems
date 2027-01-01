# Minimax Availability Amplification Bounds Against Adaptive Learning Attackers in Free-Space Quantum Key Distribution Controllers

## Question

1. **Minimax Amplification Against Optimal Adaptive Attackers**: For a given turbulence Markov dynamics $(\theta_t)$, action set $\mathcal{A}$, and clean-key regret tolerance $\delta$ (requiring $K_{\mathrm{clean}}(\pi) \ge (1 - \delta) K_{\mathrm{clean}}^*$), determine the exact minimax amplification factor
   $$\Lambda^*(B, \delta) = \inf_{\pi : \text{clean loss} \le \delta} \Lambda(\pi, B)$$
   against an arbitrary adaptive/learning adversary $u \in \mathcal{U}_{\mathrm{adapt}}(B)$.
2. **Tightness of Bounded-Update Clipping**: Determine whether deterministic clipping ($\|\Delta s_t\| \le c$) is minimax-optimal against an adaptive RL/bandit attacker that spaces sub-threshold perturbations just below the clip boundary $c$ to induce slow drift without triggering clipping, or whether randomized exploration/refresh schedules strictly reduce $\Lambda(\pi, B)$.
3. **Eliminating Dimension Lock-Out Provably**: Characterize the minimum per-pass exploration budget needed to guarantee zero permanent dimension lock-out against any $B$-budgeted adaptive adversary while preserving composable finite-key secrecy.

## Known

Adaptive free-space Quantum Key Distribution (QKD) systems dynamically tune each finite-key block's Hilbert-space dimension $d$, acceptance thresholds, and extractable key length using public channel statistics (turbulence and count estimates) from preceding blocks. While fixed-length finite-key proofs preserve composable secrecy regardless of channel model error, Lemonwala and Kandel (2026) demonstrated a severe availability vulnerability: an active eavesdropper Eve can intentionally poison the controller's memory by disturbing a small fraction of blocks (via intercept-resend or a simple light source aimed at the receiver), causing the controller to adopt pessimistic parameters on subsequent clean blocks.

On a simulated aircraft-to-ground high-dimensional QKD link, disturbing just $5\%$ of blocks removes $11\%$ to $22\%$ of the secret key per pass ($2.8\times$ to $5.0\times$ amplification over the disturbed blocks), a $10\%$ partial intercept doubles its own cost, and a single disturbed block can induce daytime dimension lock-out for the remainder of the pass. Because intercept-resend and injected light are statistically indistinguishable from depolarizing noise in announced block summaries, the authors propose bounded (clipped) controller updates, which fire $4.3$ times per clean 160-block pass and alter clean key yield by only $+0.02\%$ to $+0.24\%$. However, their attack search was restricted to random and greedy bursts; characterizing the worst-case amplification achievable by an optimal adaptive/learning adversary against defended controllers remains open.

Primary source open-problem statement: "Our attacker search is not exhaustive: a learning attacker that optimises against the defended controller may do better than the attacks tried."

## Sources

- [Controller-Poisoning Denial-of-Service Attacks and Defenses for Adaptive Free-Space Quantum Key Distribution (arXiv:2612.47911)](https://arxiv.org/abs/2612.47911)

# Tracker-Invariant Intermediate Whole-Body Action Representations for Cross-GMT Humanoid Policy Transfer

## Question

In hierarchical humanoid control, a high-level egocentric policy $\pi_\theta$ maps visual observations, task instructions, and proprioceptive state $s_t$ to an intermediate whole-body action $u_t \in \mathcal{U}$, which a low-level general motion tracker (GMT) $G^{(m)}$ executes via an adapter $\psi_m$ to produce joint-level torque or position commands. Wang et al. (arXiv:2606.17833v1, HumanoidArena) benchmark leg-critical whole-body human-object and human-scene interactions and demonstrate that learned policies are strongly tracker-conditioned and that zero-shot cross-GMT transfer (e.g., between mimic-style and latent-motion-encoder trackers) remains fragile with elevated fall rates. Characterize mathematically the minimal dynamic-feasibility and kinematic-consistency constraints on an intermediate action space $\mathcal{U}$ and policy-tracker interface $(\pi_\theta, \psi_m)$ that guarantee bounded task-success degradation and bounded average fall rate across a family $\mathcal{G}$ of heterogeneous GMT backends with distinct tracking dynamics, and determine whether a single tracker-agnostic representation can achieve near-in-GMT performance without per-tracker policy retraining.

## Known

Decoupling high-level vision-language-action planning from low-level whole-body balance and locomotion trackers is the dominant paradigm for general-purpose humanoid robots, yet cross-tracker fragility prevents modular reuse of trained policies across robot controllers and hardware updates.

As stated in the primary source: "However, existing benchmarks rarely evaluate the policy-tracker interface itself, leaving open whether intermediate whole-body actions are executable, robust under task distribution shifts, and transferable across different GMT backends."

## Sources

- [HumanoidArena: Benchmarking Egocentric Hierarchical Whole-body Learning (arXiv:2606.17833)](https://arxiv.org/abs/2606.17833)

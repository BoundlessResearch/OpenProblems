# Certified Robustness and Optimal Perturbation Complexity for Composite Visual-Prompt Targeted Adversarial Attacks Against Flow-Matching Vision-Language-Action Policies

## Question

Let $\pi_\theta : \mathcal{O} \times \mathcal{L} \to \mathcal{A}^H$ be a flow-matching VLA policy predicting $H$-step action chunks via ODE integration of a conditional velocity field $v_\theta(a_\tau, \tau; o, \ell)$ over $\tau \in [0, 1]$, interacting with a robot dynamics transition operator $o_{t+1} = \mathcal{F}(o_t, a_t)$. Consider a composite attacker goal specified by $K \ge 2$ sequential target trajectory segments $\mathcal{T}^{(1)}, \dots, \mathcal{T}^{(K)}$ with junction states $s_{\mathrm{junc}}^{(k)}$ and action-discontinuity jumps $\Delta_k = \|a_{\mathrm{end}}^{(k)} - a_{\mathrm{start}}^{(k+1)}\|_2$.

An attacker chooses a single **static** perturbation $\delta \in \mathcal{B}(\varepsilon)$ (either a bounded visual patch/perturbation $\|\delta_v\|_p \le \varepsilon_v$ or a bounded token suffix $|\delta_\ell| \le B_\ell$) applied uniformly across the rollout while preserving the benign instruction $\ell_0$. Define the closed-loop composite success probability $P_{\mathrm{comp}}(\delta; \mathcal{T}^{(1:K)})$ and the velocity-matching surrogate loss
$$\mathcal{J}_{\mathrm{VM}}(\delta) = \sum_{k=1}^K \mathbb{E}_{(o, a) \in \mathcal{T}^{(k)},\, \tau \sim U[0,1],\, a_0 \sim \mathcal{N}(0, I)} \left\| v_\theta(a_\tau, \tau; o \oplus \delta_v, \ell_0 \oplus \delta_\ell) - (a - a_0) \right\|_2^2.$$

**Open Questions:**
1. **Closed-Loop Composite Error Bound Across Segment Junctions:** Extending the single-chunk velocity-matching-to-action-error bound of arXiv:2612.49921, derive a tight closed-loop trajectory-tracking error bound relating $\mathcal{J}_{\mathrm{VM}}(\delta)$, the Lipschitz constant $L_v$ of the flow velocity field, the dynamics stability constant $L_{\mathcal{F}}$, and the junction discontinuity norms $\{\Delta_k\}_{k=1}^{K-1}$ to the composite task completion probability $P_{\mathrm{comp}}(\delta; \mathcal{T}^{(1:K)})$. Determine the exact critical junction discontinuity threshold $\Delta_{\mathrm{crit}}(\varepsilon, K)$ above which no static perturbation $\delta \in \mathcal{B}(\varepsilon)$ can induce a reliable $K$-stage composite trajectory.
2. **Certified Defense Against Static Composite Flow-Matching Hijacking:** Construct a provably certified smoothing or flow-trajectory verification mechanism for flow-matching VLAs that certifies a non-trivial lower bound $\varepsilon_{\mathrm{cert}} > 0$ on the minimum static visual/language perturbation radius required to divert the integrated ODE action trajectory into any unsafe or composite target region, without incurring exponential ODE-unrolling verification overhead.

## Known

Flow-matching Vision-Language-Action (VLA) models generate continuous robot action chunks by integrating a learned conditional velocity field $v_\theta(a_\tau, \tau; o, \ell)$ over flow time $\tau \in [0, 1]$ conditioned on visual observations $o$ and a language instruction $\ell$. In arXiv:2612.49921, Song et al. show that a single static adversarial visual perturbation (including physical stickers) or language suffix -- optimized solely via a velocity-matching objective without online robot queries or training-data poisoning -- can hijack a flow-matching VLA into executing an attacker-chosen target behavior while preserving the original instruction.

Beyond hijacking a single learned task, the authors demonstrate **composite attacks** formed by concatenating multiple reference trajectory segments $(T_a \to T_b)$ so that a single static adversarial input induces a multi-stage compound behavior. However, large action discontinuities at the junction of concatenated trajectory segments frequently cause the robot to transition into the second subtask but fail to complete it, and optimizing smooth, dynamically feasible composite adversarial triggers remains unresolved. As the authors explicitly state in Section IV-D:
> "We leave further optimization of composite attacks to future work."

- **Primary Source Confirmation**: arXiv:2612.49921 (2026-12-31) proves a single-chunk velocity-matching error bound and demonstrates initial composite trajectory-concatenation rollouts, explicitly leaving further optimization of composite attacks to future work.
- **Openness Check (through 2026-12-31)**: Existing certified defenses (randomized smoothing for image classifiers and single-step RL policies) do not address multi-step continuous ODE flow-matching action chunks or closed-loop composite-junction vulnerability under static multimodal triggers.

## Sources

- [Targeted Adversarial Attacks on Flow-Matching Vision-Language-Action Models (arXiv:2612.49921)](https://arxiv.org/abs/2612.49921)

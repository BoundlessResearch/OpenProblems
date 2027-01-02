# Memory-Constrained Pareto Frontier for Joint EEG Electrode Montage Selection and Tiled INT8 MCU Execution

## Question

Motivated by EEG2MCU (Yukawa et al., DATE 2027, arXiv:2611.23619v1), which co-designs electrode count (e.g., 62 to 19 channels) with on-the-fly INT8 time-frequency tile generation, halo reuse, and Flash/SRAM/TCM placement on Cortex-M7 microcontrollers, model a wearable $C$-channel EEG sensing-to-inference pipeline where channel observations follow a spatially correlated Gaussian time-frequency process with task label $Y$, each selected subset $S \subseteq \{1, \dots, C\}$ incurs front-end sensing energy $E_{\mathrm{sense}}(|S|)$, and tiled INT8 execution with halo reuse satisfies peak memory $M_{\mathrm{peak}}(S, \tau) \le M_{\mathrm{SRAM}}$ and latency $L(S, \tau) \le L_{\max}$ for tile schedule $\tau$. Characterize the exact information-theoretic Pareto frontier trading off task mutual information $I(X_S; Y)$ (or Bayes excess risk) against $(M_{\mathrm{SRAM}}, L_{\max}, E_{\mathrm{total}})$, and prove whether polynomial-time submodular-knapsack montage selection coupled with greedy halo-reuse tiling achieves a constant-factor approximation to the globally optimal joint sensing-and-scheduling solution, or establish NP-hardness of approximation beyond a sharp threshold.

## Known

Rigorous co-design bounds linking sensor-channel mutual information to SRAM-bounded tiled neural execution are foundational for ultra-low-power wearable biomedical monitoring and ubiquitous brain-computer interfaces.

## Sources

- [EEG2MCU: Sensing-to-Execution Co-Design for Wearable EEG Inference (arXiv:2611.23619)](https://arxiv.org/abs/2611.23619)

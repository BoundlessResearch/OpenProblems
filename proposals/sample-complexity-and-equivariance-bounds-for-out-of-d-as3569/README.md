# Sample-Complexity and Equivariance Bounds for Out-of-Distribution Viewpoint Generalization in Multi-View Robot Imitation Policies

## Question

Consider a calibrated multi-view robot imitation policy $\pi_{\theta}$ mapping $M$ RGB observations $\{(I_m, K_m, T_m)\}_{m=1}^M$ with camera intrinsics $K_m \in \mathrm{GL}_3(\mathbb{R})$ and extrinsics $T_m \in \mathrm{SE}(3)$ to continuous robot control actions $a_t \in \mathcal{A}$, using relative projective camera encodings to modulate cross-view transformer self-attention (such as Cam-GRIP, Khalil et al., arXiv:2612.26913v1). Establish rigorous theoretical guarantees for out-of-distribution (OOD) viewpoint generalization when test-time camera rigs $(K'_m, T'_m)$ deviate from the training distribution by bounded projective shift $d_{\mathrm{proj}}((K, T), (K', T')) \le \rho$: (1) derive sharp minimax demonstration-complexity bounds quantifying how many distinct training camera rigs $R(\rho, \varepsilon)$ are necessary and sufficient for a relative-projective transformer policy to achieve closed-loop imitation risk at most $\varepsilon$ under unseen intrinsic and extrinsic perturbations of radius $\rho$; and (2) characterize the exact calibration-noise robustness threshold $\sigma_{\mathrm{cal}}^*$ beyond which explicit relative projective conditioning provably underperforms uncalibrated end-to-end visual policies.

## Known

Visuomotor imitation policies routinely fail when cameras shift in focal length, mount pose, or occlusion geometry at deployment time, hindering real-world robotic manipulation. Khalil et al. (arXiv:2612.26913v1, Dec 2026) show empirical gains from relative projective camera encodings in Cam-GRIP, leaving formal OOD viewpoint sample-complexity and calibration-noise phase boundaries open.

## Sources

- [Learn Your Geometry: Camera Geometry-Aware Multi-View Transformers for View-Robust Robot Imitation Policies (arXiv:2612.26913)](https://arxiv.org/abs/2612.26913)

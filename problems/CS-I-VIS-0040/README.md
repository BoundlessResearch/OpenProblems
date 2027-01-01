# Information-Theoretic Bandwidth Allocation and Closed-Loop Stability Bounds for Multi-Modal XR Robot Teleoperation Visualization

## Question

Consider a closed-loop XR robot teleoperation pipeline operating under a strict standalone-headset rendering and transmission budget $B$ (measured in points and pixels per frame at latency $\tau$), fusing global workspace RGB-D point clouds with a high-resolution wrist-mounted local RGB stream (Dincer et al., arXiv:2604.03730v2, IEEE RA-L 2026). While controlled human-in-the-loop experiments ($N = 31$) show that semantically filtered point clouds paired with wrist RGB (PC+RGB) cut mean contact-rich manipulation time to 44.13 s at 97.31% success compared with point-cloud-only (51.66 s), stereo video (56.54 s), and multi-view RGB (70.26 s), a mathematical theory governing optimal visual-bandwidth allocation in human-in-the-loop manipulation remains open. Establish: (1) a rate-distortion-control formulation characterizing the optimal split $B = B_{\mathrm{global}} + B_{\mathrm{local}}$ between global 3D geometric point-cloud density and local high-frequency RGB texture resolution that minimizes expected task-completion time and contact-force overshoot under bounded human visuomotor delay $\tau_h$; and (2) necessary and sufficient conditions on semantic point-filtering error under which global-plus-local XR fusion provably dominates single-modality stereo rendering across arbitrary occluded 3D manipulation topologies.

## Known

Immersive XR teleoperation is essential for dexterous robot demonstration collection, remote maintenance, and hazardous manipulation, yet standalone headsets impose tight compute and point-budget ceilings. Dincer et al. (arXiv:2604.03730v2, IEEE RA-L 2026) empirically establish the superiority of semantically filtered PC+RGB fusion, leaving formal bandwidth-allocation and closed-loop visuomotor stability bounds open.

## Sources

- [What Should the Operator See? Evaluating Visualization Modalities for XR Robot Teleoperation (arXiv:2604.03730)](https://arxiv.org/abs/2604.03730)

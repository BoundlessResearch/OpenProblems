# Information-Theoretic Midas-Touch vs. Retrieval-Latency Pareto Frontier for Eye-Gaze and Scale-Based 3D AR Annotation Interfaces

## Question

Consider a 3D Augmented Reality (AR) workspace containing $K$ heterogeneous spatial annotations projected onto a user's field of view with angular density $\rho$ and noisy eye-gaze tracking covariance $\Sigma_g$ (Borhani, Ebrahimpour-Boroojeny, and Ortega, arXiv:2509.11401v1). Empirical user studies demonstrate a sharp behavioral trade-off: eye-gaze hovering is preferred over hand-ray pointing yet induces significantly higher unintentional activations (the Midas-touch effect), while scale-based visual presentation lowers cognitive workload and retrieval time relative to opacity, marker, and bare encodings. Formulate and solve the sequential decision-theoretic problem characterizing: (1) the exact Pareto frontier between expected target-retrieval latency $\mathbb{E}[\tau]$ and false-activation probability $P_{\mathrm{FA}}$ as a function of annotation clutter density $\rho$, gaze-tracker noise $\Sigma_g$, and dynamic scale-expansion gain $\alpha(t)$; and (2) an optimal online dwell-and-scale control policy that provably dominates static-threshold eye-gaze hovering across dense, occluded 3D AR environments.

## Known

As head-worn AR devices scale to dense industrial, medical, and educational overlays, principled trade-offs between rapid gaze selection and false activation become central to ubiquitous computing. Borhani et al. (arXiv:2509.11401v1, Sep 2025) empirically establish the advantages of eye-gaze and scale-based presentation alongside the unintentional-activation bottleneck, leaving formal Pareto-optimal interaction bounds open.

## Sources

- [Small Cues, Big Differences: Evaluating Interaction and Presentation for Annotation Retrieval in AR (arXiv:2509.11401)](https://arxiv.org/abs/2509.11401)

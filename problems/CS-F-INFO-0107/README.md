# Rate Region for Distributed Function Computation in General Network Topologies

## Question

Consider a general directed network $G = (V, E)$ with capacity-constrained noiseless links in which distributed source nodes observe discrete information sources $X_1, \dots, X_m$ (possibly correlated or independent) and intermediate nodes perform arbitrary coding and in-network computation so that a sink node reconstructs a target deterministic function $f(X_1, \dots, X_m)$ (either with zero error or asymptotically losslessly in blocklength). What is an exact, computable (or single-letter) characterization of the achievable communication rate region $\mathcal{R}(G, f)$—and consequently the optimal network computing capacity—for general functions $f$ over general network topologies $G$?

> "However, the rate region for the function computation problem in general topologies is an open problem, and has only been considered under certain restrictive assumptions (e.g. tree networks, linear functions, etc.)."
> — Derya Malak, Alejandro Cohen, and Muriel Médard, *How to Distribute Computation in Networks* (`arXiv:1912.03531v2`, Abstract; cf. Section I-B: *"Since the rate region of the distributed function computation problem depends on the function, designing achievable schemes for the optimal rate region for function computation (or compression) (for general functions, with/without correlations) remains an open problem."*).

*Formalization note (`prose_only`):* Characterizing $\mathcal{R}(G, f)$ over arbitrary finite graphs, arbitrary joint source laws, and arbitrary target functions requires multi-letter asymptotic block-coding and characteristic-graph-entropy formulations rather than a static rational-ratio bound. The submitted batch definition (`Module02_Networks.lean`, `OpenProblem_NW1179`) reduces the question to the algebraic tautology $0 \le r / B \le 1$ whenever $0 \le r \le B$ with $B > 0$ over unconstrained fields, so this problem is staged as prose-only.

## Known

- **Point-to-point and side-information baselines:** Körner (1973) introduced graph entropy via source confusion/characteristic graphs, and Orlitsky and Roche (2001) established a single-letter characterization for lossless functional source coding $f(X, Y)$ with side information at the receiver using conditional graph entropy.
- **Tree networks, linear targets, and symmetric functions:** Doshi, Shah, Médard, and Effros (2010) and Feizi and Médard (2014) characterized functional compression over general tree networks via graph colorings and the coloring connectivity condition (C.C.C.). Kowshik and Kumar (2012) analyzed symmetric Boolean function computation in directed/undirected and tree networks, and Appuswamy and Franceschetti (2014) studied linear function computation via linear network coding.
- **Cut-set outer bounds and insufficiency of equivalence relations:** Huang, Tan, Yang, and Guang (`arXiv:1501.01084`) and Guang, Yeung, Yang, and Li (`arXiv:1710.02252`) refined cut-set upper bounds on network function computing capacity using strong partitions of cuts, while Malak, Cohen, and Médard (`arXiv:1912.03531v2`, Sec. II) note that equivalence-relation cut bounds are insufficient for general topologies and propose an orthogonal flow-delay minimization framework via *entropic surjectivity* without resolving $\mathcal{R}(G, f)$.
- **Status through December 2026:** The general-topology rate region remains open, with 2025–2026 progress restricted to partial bounds and special network/function classes:
  - Guang, Yang, and Zhang (`arXiv:2509.10775v1`, Sep 2025) derive clique-entropy lower bounds for uniquely-decodable zero-error network function computation and note that tightening fixed-length cut-set bounds remains open.
  - Sun, Zhang, Li, and Guang (*Entropy* **27**(12):1225, Dec 2025) extend strong-partition cut-set outer bounds to vector-linear multi-function computation on DAGs, prove tightness for a specific diamond-network example, and leave general tightness and nonlinear extensions explicitly open.
  - Xu and Ge (`arXiv:2608.01566v1`, Aug 2026) characterize linear computing capacity for three-layer networks with MDS vector-linear targets in dense and integral-cut sparse regimes.
  - Malak, Kizhakke Purakkal, and Deylam Salehi (`arXiv:2610.08202v1`, Oct 2026) establish characteristic-graph inner and outer bounds for non-linear function computation broadcast with additive-gap bounds for small user counts.
  - Zhou and Fu (`arXiv:2604.01051v1`, Apr 2026; `arXiv:2612.13139v1`, Dec 2026) obtain cut-set upper bounds for secure and robust network function computation that are tight only under restricted hypotheses (such as invertible linear target matrices or global minimum cuts).

In the primary source ([arXiv:1912.03531](https://arxiv.org/abs/1912.03531)), the authors state verbatim: "However, the rate region for the function computation problem in general topologies is an open problem, and has only been considered under certain restrictive assumptions (e.g. tree networks, linear functions, etc.)."

## Sources

- Derya Malak, Alejandro Cohen, and Muriel Médard, "How to Distribute Computation in Networks", *Proc. IEEE INFOCOM 2020*, DOI: `10.1109/INFOCOM41043.2020.9155442`, [arXiv:1912.03531v2](https://arxiv.org/abs/1912.03531).
- Xuan Guang, Jihang Yang, and Ruze Zhang, "Uniquely-Decodable Coding for Zero-Error Network Function Computation", [arXiv:2509.10775v1](https://arxiv.org/abs/2509.10775), Sep 13, 2025.
- Xiufang Sun, Ruze Zhang, Dan Li, and Xuan Guang, "Multi-Function Computation over a Directed Acyclic Network", *Entropy* **27**(12):1225 (Dec 3, 2025), https://www.mdpi.com/1099-4300/27/12/1225.
- Min Xu and Gennian Ge, "Linear network codes for vector-linear network function computation over three-layer networks", [arXiv:2608.01566v1](https://arxiv.org/abs/2608.01566), Aug 3, 2026.
- Derya Malak, Vijith Kumar Kizhakke Purakkal, and Mohammad Reza Deylam Salehi, "Graph-Theoretic Bounds for Non-Linear Function Computation Broadcast", [arXiv:2610.08202v1](https://arxiv.org/abs/2610.08202), Oct 6, 2026.
- Qin Zhou and Fang-Wei Fu, "Coding Bounds for Robust Network Function Computation", [arXiv:2612.13139v1](https://arxiv.org/abs/2612.13139), Dec 8, 2026.

# Minimum Prover-Overhead Bounds for Cache-Side-Channel-Oblivious Zero-Knowledge Machine Learning Circuits

## Question

Let $\mathcal{F}$ be a class of neural network computation graphs $G = (V, E, \tau, \theta)$, where each node $v \in V$ has an operator type $\tau(v) \in \mathcal{O}$ (e.g., Conv2D, Linear, ReLU, Pool, Softmax) and shape/hyperparameter tuple $p(v)$ (channels, kernel size, stride, spatial extent), with unpadded ZKML arithmetization work $W(G) = \sum_{v \in V} W(v)$.

Consider a ZKML prover compiler $\mathcal{C}$ mapping $G \in \mathcal{F}$ to a proving program $\Pi_G$ executed on a shared-LLC microarchitecture with cache geometry $(S_{\text{sets}}, W_{\text{ways}}, B_{\text{line}})$. Let $\mathcal{L}(\Pi_G; r)$ denote the random sequence of LLC cache-set eviction observations (Prime+Probe trace) collected by an unprivileged co-resident adversary during proof generation with prover randomness $r$.

We say compiler $\mathcal{C}$ is **$(\varepsilon, \delta)$-cache-oblivious** over architecture class $\mathcal{F}$ (with public total-work class $W_{\max}$) if there exists a simulator $\mathsf{Sim}$ depending *only* on $W_{\max}$ (independent of $G \in \mathcal{F}$) such that for every $G \in \mathcal{F}$ and every PPT cache-trace distinguisher $\mathcal{D}$:
$$\left|\Pr[\mathcal{D}(\mathcal{L}(\Pi_G; r)) = 1] - \Pr[\mathcal{D}(\mathsf{Sim}(W_{\max})) = 1]\right| \le \varepsilon,$$
or equivalently (under bounded mutual-information leakage), $I(G; \mathcal{L}(\Pi_G; r)) \le \delta$. Define the worst-case multiplicative proving overhead of $\mathcal{C}$:
$$\Omega(\mathcal{C}; \mathcal{F}) = \sup_{G \in \mathcal{F}} \frac{T_{\text{prove}}(\mathcal{C}(G))}{T_{\text{prove}}^{\text{base}}(G)}.$$

**Open Problem (`SC2170`)**:
1. **Tight Overhead Lower Bound for Full Graph + Operator Obliviousness**: For natural bounded-depth CNN/Transformer classes $\mathcal{F}$ with $|\mathcal{O}| \ge 2$ distinct arithmetization gadgets (e.g., linear MSM/FFT layers vs. nonlinear lookup-table layers), prove tight lower bounds on $\Omega(\mathcal{C}; \mathcal{F})$ for any $(0, 0)$-cache-oblivious (strictly data- and architecture-independent memory trace) ZKML prover. Specifically, must $\Omega(\mathcal{C}; \mathcal{F})$ scale linearly with the number of distinct gadget families $|\mathcal{O}|$ (universal-circuit superset cost), or can oblivious-RAM / randomized batch-MSM interleaving achieve $O(\log |V|)$ or $O(1)$ overhead?
2. **Optimal Layer-Grouping Approximation Under Leakage Budgets**: For relaxed $\delta$-leakage budgets (e.g., grouping layers into $k$ indistinguishable shape profiles as in ZKCache's defense), determine the exact computational complexity of partitioning $G$ to minimize proving overhead $\sum_{v} (\widehat{W}(v) - W(v))$ subject to $I(G; \mathcal{L}) \le \delta$, and establish whether a polynomial-time $(1 + \eta)$-approximation exists.
3. **Cryptographic-Physical Composition (Side-Channel-Resilient ZK)**: Formulate and construct a composable ZKML proving architecture (combining constant-time/oblivious NTT + MSM scheduling with oblivious lookup arguments) whose physical LLC trace is provably simulatable alongside the cryptographic zero-knowledge transcript without blowing up verifier complexity.

## Known

Zero-Knowledge Machine Learning (ZKML) allows a prover to convince a verifier that a neural network inference $y = f_\theta(x)$ was executed faithfully while keeping the proprietary model architecture and weights confidential. However, cryptographic zero-knowledge guarantees protect only the mathematical proof transcript, not the physical memory-access behavior of the proving software.

Deng, Liu, Yuan, Zhang, and Wang [arXiv:2611.39602] demonstrate **ZKCache**, a Prime+Probe Last-Level Cache (LLC) side-channel attack by an unprivileged co-resident process (with no shared memory and no privileged counters) that recovers operator types, per-layer hyperparameters, and the complete computation graph of a proprietary neural network during ZKML proof generation. They also explore a heuristic compiler defense that groups shape-compatible convolution layers into unified profiles under a developer budget, hiding per-layer parameters at 53% end-to-end proving overhead -- while noting that hiding distinct gadget/operator types and graph traversal paths would require a universal-circuit-like superset schedule whose cost falls outside their grouping model.

This exposes a fundamental open cryptographic-systems problem: what is the **minimum provable proving-time and circuit-size overhead** required to achieve full **cache-side-channel obliviousness** (hiding both per-layer hyperparameters and the computation graph topology) for ZKML provers on shared-LLC CPUs?

## Sources

- [ZKCache: Cache Side-Channel Attacks on Zero-Knowledge Machine Learning Systems (arXiv:2611.39602)](https://arxiv.org/abs/2611.39602)

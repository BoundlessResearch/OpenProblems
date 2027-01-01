# Exact Saddle-Node Bistability Separatrix and Approximation Hardness of Joint Topology-Compute Immunization Against Compute-Enhanced AI Worms

## Question

Let $G = (V, E)$ be a directed or undirected host network on $n = |V|$ nodes with adjacency matrix $A \in \{0, 1\}^{n \times n}$, per-node compute capacities $w = (w_1, \dots, w_n) \in \mathbb{R}_{>0}^n$, baseline infection rates $\beta_i > 0$, and recovery rates $\delta_i > 0$. Let $\phi : \mathbb{R}_{\ge 0} \to [1, \phi_{\max}]$ be a strictly increasing, smooth, concave compute-amplification function with $\phi(0) = 1$. The mean-field infection probability vector $p(t) \in [0, 1]^n$ evolves under the coupled compute-enhanced SIS dynamics:
$$\frac{dp_i}{dt} = -\delta_i p_i + (1 - p_i) \beta_i \phi\!\left(\sum_{j=1}^n w_j p_j\right) \sum_{j=1}^n A_{ij} p_j, \qquad i = 1, \dots, n.$$

Suppose the baseline system is locally subcritical at the disease-free equilibrium $p = \mathbf{0}$, i.e., the spectral radius satisfies $\rho(\mathrm{diag}(\beta_i / \delta_i) A) < 1$, yet a non-zero stable endemic fixed point $p^* \in (0, 1]^n$ coexists (bistability). A defender with budget $B > 0$ selects a joint defense vector $(u, y, z)$ consisting of node protection $u_i$ (raising $\delta_i$ or lowering $\beta_i$), link removal $y_{ij} \in \{0, 1\}$ (zeroing $A_{ij}$), and compute throttling $z_i \in [0, w_i]$ (reducing effective compromised compute $w_i - z_i$), subject to linear cost $\sum_i c_i^u u_i + \sum_{(i,j)} c_{ij}^y y_{ij} + \sum_i c_i^z z_i \le B$.

**Open Questions:**
1. **Exact Global Bifurcation Criterion and Separatrix Characterization:** For general heterogeneous graphs $(A, w, \beta, \delta)$ and concave gain $\phi$, derive a tight necessary and sufficient spectral-variational condition characterizing the exact saddle-node bifurcation boundary where *all* non-zero endemic fixed points $p^* \in (0, 1]^n$ vanish (restoring global asymptotic stability of $p = \mathbf{0}$), and characterize the minimum initial compromised compute $C_{\mathrm{crit}}(A, w, \phi)$ required to escape the basin of attraction of the DFE in the bistable regime.
2. **Approximation Hardness of Global Bistability Eradication:** Prove the exact complexity and polynomial-time approximability of the **Minimum-Budget Global Eradication Problem** -- finding the minimum-cost joint defense $(u, y, z)$ that eliminates all non-zero equilibria $p^* > \mathbf{0}$ -- and determine whether joint node-link-compute optimization admits a constant-factor or $O(\log n)$-approximation algorithm, or is inapproximable within $n^{1 - \varepsilon}$ under standard complexity assumptions.

## Known

Autonomous LLM-powered agents weaponized as self-propagating AI worms can harvest the compute resources (GPUs/CPUs) of compromised hosts to accelerate exploit discovery, lateral movement, and social engineering. In arXiv:2612.49886, Tao, Zhang, and Tan formalize this positive feedback loop via a heterogeneous-network SIS model in which total compromised compute $C(p) = \sum_{i=1}^n w_i p_i$ endogenously amplifies the infection rate through a concave adaptive gain $\phi(C(p))$. They prove that while the local disease-free equilibrium (DFE) retains the classical spectral threshold $\rho(A_{\mathrm{eff}}) < 1$, sufficiently strong compute feedback induces **bistability**: even when the baseline epidemic is locally subcritical, a compute-rich initial infection can cross a threshold and converge to a persistent large-scale endemic outbreak. To counter this, they propose the heuristic surrogate defense `SABER`, jointly allocating node protection, link removal, and compute throttling.

Two fundamental mathematical and algorithmic problems remain open beyond arXiv:2612.49886: (i) exactly characterizing the **global basin of attraction** (the saddle-node bistability separatrix) separating extinction from persistent outbreaks in heterogeneous networks with arbitrary compute weights $w_i$, and (ii) determining the exact computational complexity and approximation guarantees of the budget-constrained joint topology-compute immunization problem when eliminating the *bistable* endemic branch (not merely reducing the linear spectral radius below $1$).

## Sources

- [Compute-Enhanced AI Worms: Modeling, Bistability, and Active Cyber Defense (arXiv:2612.49886)](https://arxiv.org/abs/2612.49886)

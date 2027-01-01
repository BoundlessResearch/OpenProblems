# Closing the Logarithmic Regret Gap in Decentralized Online Exp-Concave Optimization over Gossip Networks

## Question

Consider Decentralized Online Convex Optimization (D-OCO) over a connected undirected communication graph $\mathcal{G} = ([N], E)$ of $N$ agents governed by a symmetric, doubly stochastic, positive semidefinite gossip matrix $P \in \mathbb{R}^{N \times N}$ supported on $\mathcal{G}$ with spectral gap $1 - \sigma_{2}(P) > 0$. Over $T \ge N$ rounds, each agent $i \in [N]$ plays $\mathbf{x}_{i}(t) \in \mathcal{X} \subset \mathbb{R}^{d}$ (compact, $0 \in \mathcal{X}$, Euclidean diameter $D$), an adversary selects $G$-Lipschitz $\alpha$-exp-concave local losses $f_{t,i} : \mathcal{X} \to \mathbb{R}$, each agent observes only its local gradient $\nabla f_{t,i}(\mathbf{x}_{i}(t))$, and agents exchange messages only with graph neighbors via gossip. The global regret of agent $i$ is
$$\mathrm{Reg}_{T,i} = \max_{\mathbf{x} \in \mathcal{X}} \left( \sum_{t=1}^{T} \sum_{j=1}^{N} f_{t,j}(\mathbf{x}_{i}(t)) - \sum_{t=1}^{T} \sum_{j=1}^{N} f_{t,j}(\mathbf{x}) \right).$$

In `arXiv:2610.25017v1`, Qiu, Zhang, and Wan introduce Decentralized Online Newton Step (D-ONS), combining block-based scheduling with epoch length $L = \Theta((1 - \sigma_{2}(P))^{-1/2} \log(NT))$, parallel accelerated gossip for both cumulative gradients and preparatory decisions, and a delayed ONS update. Theorem 1 proves the first logarithmic regret upper bound for decentralized online exp-concave optimization:
$$\mathrm{Reg}_{T,i} = \mathcal{O}\left(N d (1 - \sigma_{2}(P))^{-1/2} \log^{2}(T)\right),$$
and Theorem 3 extends the same $\mathcal{O}(N d (1 - \sigma_{2}(P))^{-1/2} \log^{2}(T))$ rate to unbounded-domain decentralized online linear regression by gossiping covariance and label-feature statistics. Complementarily, Theorem 2 adapts the Ordentlich-Cover portfolio hard instance to a 1-connected cycle graph and establishes a minimax lower bound:
$$\mathbb{E}[\mathrm{Reg}_{T,1}] \ge \Omega\left(\frac{N d}{\alpha \sqrt{1 - \sigma_{2}(P)}} \log(T / N)\right).$$
While the upper and lower bounds match in their polynomial dependence on $N$, $d$, and $(1 - \sigma_{2}(P))^{-1/2}$, a logarithmic gap in $T$ and $N$ (between $\log^{2}(T)$ and $\log(T/N)$, stemming from the $L = \Theta((1 - \sigma_{2}(P))^{-1/2} \log(NT))$ accelerated-gossip epoch factor multiplying the $\log(T)$ elliptical-potential term) remains unresolved.

**Open Question (Section 3.3, Lower Bound)**:
Close the remaining logarithmic gap in $T$ and $N$ for decentralized online $\alpha$-exp-concave optimization over gossip networks: either design a neighbor-gossip algorithm achieving $\mathcal{O}(N d (1 - \sigma_{2}(P))^{-1/2} \log(T))$ (or matching tight $\log(T/N)$) regret, or prove a stronger minimax lower bound establishing that the extra logarithmic factor in $T$ or $N$ is information-theoretically unavoidable under local gossip communication.

**Verbatim Open-Problem Quote (Section 3.3, Lower Bound)**:
> "Compared to this lower bound, our upper bounds are optimal in their polynomial dependence on $1-\sigma_{2}(P)$, $d$, $T$, and $N$. While a logarithmic gap in $T$ and $N$ remains, we leave bridging this gap as a future direction."

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal decentralized online convex optimization protocols, gossip spectral-gap contraction lemmas, exp-concave Online Newton Step elliptical-potential machinery, and adversarial minimax regret lower-bound frameworks needed to state this problem faithfully without stubs.

## Known

Consider Decentralized Online Convex Optimization (D-OCO) over a connected undirected communication graph $\mathcal{G} = ([N], E)$ of $N$ agents governed by a symmetric, doubly stochastic, positive semidefinite gossip matrix $P \in \mathbb{R}^{N \times N}$ supported on $\mathcal{G}$ with spectral gap $1 - \sigma_{2}(P) > 0$. Over $T \ge N$ rounds, each agent $i \in [N]$ plays $\mathbf{x}_{i}(t) \in \mathcal{X} \subset \mathbb{R}^{d}$ (compact, $0 \in \mathcal{X}$, Euclidean diameter $D$), an adversary selects $G$-Lipschitz $\alpha$-exp-concave local losses $f_{t,i} : \mathcal{X} \to \mathbb{R}$, each agent observes only its local gradient $\nabla f_{t,i}(\mathbf{x}_{i}(t))$, and agents exchange messages only with graph neighbors via gossip. The global regret of agent $i$ is
$$\mathrm{Reg}_{T,i} = \max_{\mathbf{x} \in \mathcal{X}} \left( \sum_{t=1}^{T} \sum_{j=1}^{N} f_{t,j}(\mathbf{x}_{i}(t)) - \sum_{t=1}^{T} \sum_{j=1}^{N} f_{t,j}(\mathbf{x}) \right).$$

In `arXiv:2610.25017v1`, Qiu, Zhang, and Wan introduce Decentralized Online Newton Step (D-ONS), combining block-based scheduling with epoch length $L = \Theta((1 - \sigma_{2}(P))^{-1/2} \log(NT))$, parallel accelerated gossip for both cumulative gradients and preparatory decisions, and a delayed ONS update. Theorem 1 proves the first logarithmic regret upper bound for decentralized online exp-concave optimization:
$$\mathrm{Reg}_{T,i} = \mathcal{O}\left(N d (1 - \sigma_{2}(P))^{-1/2} \log^{2}(T)\right),$$
and Theorem 3 extends the same $\mathcal{O}(N d (1 - \sigma_{2}(P))^{-1/2} \log^{2}(T))$ rate to unbounded-domain decentralized online linear regression by gossiping covariance and label-feature statistics. Complementarily, Theorem 2 adapts the Ordentlich-Cover portfolio hard instance to a 1-connected cycle graph and establishes a minimax lower bound:
$$\mathbb{E}[\mathrm{Reg}_{T,1}] \ge \Omega\left(\frac{N d}{\alpha \sqrt{1 - \sigma_{2}(P)}} \log(T / N)\right).$$
While the upper and lower bounds match in their polynomial dependence on $N$, $d$, and $(1 - \sigma_{2}(P))^{-1/2}$, a logarithmic gap in $T$ and $N$ (between $\log^{2}(T)$ and $\log(T/N)$, stemming from the $L = \Theta((1 - \sigma_{2}(P))^{-1/2} \log(NT))$ accelerated-gossip epoch factor multiplying the $\log(T)$ elliptical-potential term) remains unresolved.

**Open Question (Section 3.3, Lower Bound)**:
Close the remaining logarithmic gap in $T$ and $N$ for decentralized online $\alpha$-exp-concave optimization over gossip networks: either design a neighbor-gossip algorithm achieving $\mathcal{O}(N d (1 - \sigma_{2}(P))^{-1/2} \log(T))$ (or matching tight $\log(T/N)$) regret, or prove a stronger minimax lower bound establishing that the extra logarithmic factor in $T$ or $N$ is information-theoretically unavoidable under local gossip communication.

**Verbatim Open-Problem Quote (Section 3.3, Lower Bound)**:
> "Compared to this lower bound, our upper bounds are optimal in their polynomial dependence on $1-\sigma_{2}(P)$, $d$, $T$, and $N$. While a logarithmic gap in $T$ and $N$ remains, we leave bridging this gap as a future direction."

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal decentralized online convex optimization protocols, gossip spectral-gap contraction lemmas, exp-concave Online Newton Step elliptical-potential machinery, and adversarial minimax regret lower-bound frameworks needed to state this problem faithfully without stubs.

## Sources

- [Decentralized Online Exp-Concave Optimization (arXiv:2610.25017)](https://arxiv.org/abs/2610.25017)

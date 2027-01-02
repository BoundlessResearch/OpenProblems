# Environment-Complexity Scaling Laws for the Intrinsic Dimension of Continuous-Control Policy Manifolds

## Question

Consider a continuous-control Markov Decision Process $\mathcal{M} = (\mathcal{S}, \mathcal{A}, P, \gamma)$ with compact state space $\mathcal{S} \subseteq \mathbb{R}^{d_s}$, action space $\mathcal{A} \subseteq \mathbb{R}^{d_a}$, and a parameterized neural policy class $\{\pi_\theta : \theta \in \Theta \subseteq \mathbb{R}^D\}$ whose policies induce a behavioral manifold $\mathcal{B}(\Theta)$ equipped with behavioral divergence $D_B(\pi_\theta \| \pi_{\theta'})$ (such as action-distribution distance over reachable states or state-occupancy divergence). Tenedini, Zamboni, Mutti, and Restelli (ICLR 2026; arXiv:2509.22566v2) demonstrate empirically that a behavioral-reconstruction autoencoder $g : \mathcal{Z} \to \Theta$ compresses standard policy networks by up to five orders of magnitude while preserving expressivity for latent-space policy gradient adaptation. Formalize and prove or refute their manifold-dimension conjecture: define an intrinsic environment complexity invariant $C(\mathcal{M})$ (incorporating dynamics smoothness, effective controllable state-action dimension, and horizon $\gamma$) and establish whether the $\varepsilon$-covering dimension $d_\varepsilon(\mathcal{B}(\Theta))$ of the reachable near-optimal behavioral manifold is bounded solely as a function of $C(\mathcal{M})$ and $\varepsilon$, independent of the ambient network parameter count $D$, or exhibit smooth MDPs where $d_\varepsilon(\mathcal{B}(\Theta))$ grows unboundedly with $D$.

## Known

Establishing dimension-free behavioral manifold bounds explains why massive DRL policy networks allow orders-of-magnitude unsupervised compression and guides sample-efficient latent policy optimization for scientific control and robotics.

As stated in the primary source: "We conjecture that the inherent dimensionality of this manifold is a function of the environment's complexity, rather than the size of the policy network."

## Sources

- [From Parameters to Behaviors: Unsupervised Compression of the Policy Space (arXiv:2509.22566)](https://arxiv.org/abs/2509.22566)

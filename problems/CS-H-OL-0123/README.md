# Asymptotically Optimal Fixed-Confidence Odd Arm Identification for Restless Markov Bandits

## Question

Consider a $K$-armed bandit ($K \ge 3$) in which each arm evolves independently as a discrete-time, irreducible, aperiodic Markov chain on a common finite state space $\mathcal{S}$. One unknown *odd arm* $h \in \{1, \dots, K\}$ evolves with transition probability matrix $P_1$, while the remaining $K - 1$ arms evolve with transition probability matrix $P_2 \neq P_1$, where both $P_1$ and $P_2$ are unknown to the learner. At each discrete time step $n \ge 0$, the learner selects one arm $A_n$ without a trembling-hand perturbation ($\eta = 0$) and observes only $A_n$'s state, while unobserved arms continue to evolve independently according to their respective Markov transition laws (*restless* Markov arms).

For policies achieving error probability at most $\epsilon > 0$ uniformly across all valid instances $(h, P_1, P_2)$ (with common support/positivity for finite KL divergences), what is the exact instance-dependent asymptotic lower bound on $\mathbb{E}[\tau(\pi)] / \log(1/\epsilon)$ as $\epsilon \downarrow 0$, and is there a sequential policy without trembling-hand regularization ($\eta = 0$) or artificial arm-delay caps whose expected stopping time matches this lower bound asymptotically?

## Known

- Karthik and Sundaresan (`arXiv:1904.11361v4`, Abstract, Section 3, and Section 8) solved the *rested* Markov setting (where unobserved arms remain frozen), establishing both an instance-dependent asymptotic lower bound $D^*(h, P_1, P_2)^{-1} \log(1/\epsilon)$ (where $D^*(h, P_1, P_2)$ is the optimal rested information rate) and an asymptotically matching modified GLRT policy with forced exploration, while leaving the restless case open (*"The lower bound in the more general setting of ``restless'' arms in which the unobserved arms continue to undergo state transitions is still open."*).
- In follow-up papers, Karthik and Sundaresan solved restless odd-arm identification first for known $(P_1, P_2)$ (`arXiv:2005.06255v3`, 2020) and then for unknown $(P_1, P_2)$ (`arXiv:2105.03603v2`, 2021) strictly under a *trembling-hand* parameter $\eta > 0$ (where each arm is pulled with probability at least $\eta / K$ regardless of the policy's choice), together with continuous selection and transition-matrix regularity assumptions.
- Even under those follow-up results, the unperturbed restless setting $\eta = 0$ remains open: in `arXiv:2105.03603v2` (Section 6, item 7), Karthik and Sundaresan note that for known TPMs the matched upper and lower bounds for $\eta > 0$ may exhibit a gap as $\eta \downarrow 0$, and anticipate the same when $(P_1, P_2)$ are unknown.
- Subsequent work on restless *best-arm* identification by Karthik, Reddy, and Tan (`arXiv:2203.15236v1`, 2022) and Karthik, Tan, Mukherjee, and Tajer (`arXiv:2310.13393v2`, June 2024; accepted to *IEEE Trans. Inf. Theory*) studies parametric exponential families or $R$-bounded arm delays ($T_R^\star$), explicitly leaving the unrestricted limit $\lim_{R \to \infty} T_R^\star = T^\star$ open.

## Sources

- P. N. Karthik and Rajesh Sundaresan (2019), *Learning to Detect an Odd Markov Arm* ([arXiv:1904.11361v4](https://arxiv.org/abs/1904.11361)), Abstract, Section 3 (The Lower Bound), and Section 8 (Summary).
- P. N. Karthik and Rajesh Sundaresan (2020), *Detecting an Odd Restless Markov Arm with a Trembling Hand* ([arXiv:2005.06255v3](https://arxiv.org/abs/2005.06255)).
- P. N. Karthik and Rajesh Sundaresan (2021), *Learning to Detect an Odd Restless Markov Arm with a Trembling Hand* ([arXiv:2105.03603v2](https://arxiv.org/abs/2105.03603)), Section 6, item 7.
- P. N. Karthik, Vincent Y. F. Tan, Arpan Mukherjee, and Ali Tajer (2024), *Optimal Best Arm Identification with Fixed Confidence in Restless Bandits* ([arXiv:2310.13393v2](https://arxiv.org/abs/2310.13393)).
- P. N. Karthik, Kota Reddy, and Vincent Y. F. Tan (2022), *Fixed-Confidence Best Arm Identification in Restless Markov Bandits* ([arXiv:2203.15236v1](https://arxiv.org/abs/2203.15236)).

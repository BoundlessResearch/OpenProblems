# Inverse Hit-Ratio-Curve Realizability and Minimal Parameterization Complexity for Non-Concave Multi-Policy Storage Trace Synthesis

## Question

Let $\mathcal{U} = \{1, \dots, N\}$ be a finite address space of unit-size storage blocks, and let $\Pi = \{\pi_1, \dots, \pi_m\}$ be a finite family of deterministic online cache-replacement policies (specifically including LRU, LFU, and FIFO). For any finite or stationary ergodic request stream $X = (X_1, X_2, \dots)$ over $\mathcal{U}$ and any policy $\pi \in \Pi$, define its asymptotic Hit Ratio Curve $h_{\pi, X}: \{0, 1, \dots, N\} \to [0, 1]$ by
$$h_{\pi, X}(C) = \lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^{T} \mathbf{1}\bigl[\pi(C) \text{ hits on } X_t\bigr].$$

Note that for stack policies such as LRU, $h_{\text{LRU}, X}(C)$ is non-decreasing in $C$ (inclusion property), whereas for non-stack policies such as FIFO, Belady's anomaly permits non-monotonicity; moreover, real storage workloads exhibit $k \ge 1$ sharp *performance cliffs* (intervals where $h_{\pi, X}(C)$ jumps steeply after a flat plateau, violating concavity).

Let $\mathcal{G}_d$ denote the class of $d$-parameter stationary trace generators (e.g., finite-state Markov chains or renewal/stack-distance models parameterized by $d$ real numbers).

**Open Problem (AR1742):**
1. **Joint Multi-Policy HRC Realizability**: Given a pair of target non-decreasing functions $(f_{\text{LRU}}, f_{\text{LFU}}): \{0, \dots, N\} \to [0, 1]$ with $f_{\text{LRU}}(0) = f_{\text{LFU}}(0) = 0$ and $f_{\text{LRU}}(N) = f_{\text{LFU}}(N) = 1$, establish necessary and sufficient structural inequalities characterizing when there exists a single stationary ergodic trace $X$ satisfying $\|h_{\text{LRU}, X} - f_{\text{LRU}}\|_{\infty} \le \epsilon$ and $\|h_{\text{LFU}, X} - f_{\text{LFU}}\|_{\infty} \le \epsilon$ simultaneously.
2. **Minimal Parameterization Complexity for $k$-Cliff HRCs**: Determine the tight minimum parameter dimension $d^{\star}(k, \epsilon)$ of a portable, scale-invariant generator class $\mathcal{G}_d$ required to uniformly $\epsilon$-approximate every realizable $k$-cliff non-concave HRC pair $(f_{\text{LRU}}, f_{\text{LFU}})$, and determine whether computing the optimal generator parameters from an observed HRC is NP-hard or admits a polynomial-time inverse solver.

## Known

Storage and caching benchmarks rely on synthetic I/O trace generators to stress eviction algorithms and reproduce production cache behavior without sharing proprietary traces. Conventional generators (such as Zipfian Independent Reference Model streams) produce strictly concave Hit Ratio Curves (HRCs), failing to capture the sharp performance cliffs and flat plateaus observed in real storage systems. Wang, Khor, and Desnoyers (2026) introduce 2DIO, a configurable microbenchmark that encodes a workload via a compact parameter triplet combining short-term recency and long-term frequency to synthesize non-concave HRCs with tunable cliffs and plateaus across multiple eviction policies.

Despite the empirical effectiveness of low-dimensional parametric generators like 2DIO, no formal inverse-problem theory characterizes which non-concave hit-ratio curves (or joint multi-policy HRC tuples across LRU, LFU, and ARC) are realizable by a single stationary or finite-state Markovian trace, nor what minimum parameter dimension is necessary and sufficient to approximate an arbitrary $k$-cliff HRC within uniform error $\epsilon$.

## Sources

- [2DIO: A Cache-Accurate Storage Microbenchmark (arXiv:2603.19971)](https://arxiv.org/abs/2603.19971)

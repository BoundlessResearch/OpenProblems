# Quantum-Aware Key-Rank Lower Bounds and Coherent Indexing Complexity for Correlated Masked Side-Channel Posteriors

## Question

Let $k = (k_1, \dots, k_m) \in \Sigma^m$ be a block-cipher key ($|\Sigma| = 2^b$, e.g., $m = 16, b = 8$ for AES-128). Suppose classical side-channel traces $\mathcal{T}$ from a $t$-th order masked implementation (or a multi-round template attack exploiting key-schedule and MixColumns algebraic relations) induce a correlated posterior distribution represented as a factor graph / Markov random field $H = (\{1, \dots, m\}, \mathcal{F})$ of treewidth $w \ge 1$:
$$P(k \mid \mathcal{T}) = \frac{1}{Z} \prod_{f \in \mathcal{F}} \psi_f(k_f),$$
where each factor $\psi_f > 0$ depends on a subset $f \subseteq \{1, \dots, m\}$ of subkeys. Let $\pi_P: \{0, \dots, |\Sigma|^m - 1\} \to \Sigma^m$ be the exact (or $\delta$-approximate) decreasing posterior ordering of keys, and let $r = \pi_P^{-1}(k^{\star})$ be the true key's rank.

Consider a quantum adversary with coherent oracle access to a block-cipher verification oracle $O_{k^{\star}}$ of circuit gate count $g$ and depth $d$, subject to a total quantum circuit depth bound $D$ (`MAXDEPTH`) and a classical-to-quantum coherent indexing circuit $U_{\iota}$ implementing $|j\rangle |0\rangle \mapsto |j\rangle |\pi_P(j)\rangle$ (without unphysical free QRAM).

**Open Problem (SC2173):**
1. **Correlated Coherent-Indexing Overhead $\kappa(w)$**: Determine the minimum T-gate count and circuit depth $C_{\text{idx}}(m, b, w, \epsilon)$ required to coherently implement an $\epsilon$-approximate posterior-ordered key-indexing unitary $U_{\iota}$ (or coherent Gibbs/state-preparation unitary $U_P |0\rangle = \sum_k \sqrt{P(k \mid \mathcal{T})} |k\rangle$) for a factor-graph posterior of treewidth $w$, and establish how this overhead shifts the exact crossover rank $r_{\text{cross}}(w, D, g, d)$ between block search and state-preparation amplitude amplification.
2. **Depth-Constrained Lower Bound for Correlated Posteriors**: Prove a tight lower bound on the total gate-times-depth cost $G \cdot D$ of any depth-$D$ quantum key-recovery algorithm given classical access to a treewidth-$w$ correlated posterior $P(k \mid \mathcal{T})$ whose true key has rank $r$, resolving whether non-product correlations can widen or narrow the effective quantum advantage window relative to the product-posterior boundary $(4D / (\pi d))^2$.

## Known

Side-channel evaluation laboratories assess block-cipher implementations by estimating the residual *key rank* $r$: the position of the true secret key $k^{\star} \in \{0, 1\}^n$ when all $2^n$ candidate keys are sorted by decreasing posterior probability $P(k \mid \mathcal{T})$ given classical leakage traces $\mathcal{T}$. Kotukh (2026) introduces a quantum-aware key-rank framework for an adversary who collects traces classically and completes key recovery on a depth-constrained quantum computer (under NIST's `MAXDEPTH` budget $D$ and Grover oracle cost $(g, d)$). For independent subkey posteriors $P(k \mid \mathcal{T}) = \prod_{j=1}^{m} p_j(k_j)$, Kotukh proves a tight $\Theta(\sqrt{r})$ per-instance query bound via block search, shows that the quadratic quantum advantage collapses to a constant factor beyond rank $(4D / (\pi d))^2$ (near $2^{58.6}$ for AES-128 at $D = 2^{40}$), and notes two major open limitations: (i) masked implementations and key-schedule/MixColumns template attacks produce *non-product correlated posteriors*, and (ii) coherent realization of the rank-indexing map $\iota_s$ carries an uncharacterized gate-level overhead factor $\kappa$.

## Sources

- [Quantum-Aware Key Rank for Side-Channel Attacks evaluation (arXiv:2610.20537)](https://arxiv.org/abs/2610.20537)

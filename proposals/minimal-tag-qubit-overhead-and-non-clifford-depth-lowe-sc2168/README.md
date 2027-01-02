# Minimal Tag-Qubit Overhead and Non-Clifford Depth Lower Bounds for Reusable-Key Multi-Query Quantum Authentication

## Question

Let $\mathcal{M} = (\mathbb{C}^2)^{\otimes n}$ be the $n$-qubit message Hilbert space and $\mathcal{T} = (\mathbb{C}^2)^{\otimes t}$ an auxiliary $t$-qubit tag register. A **reusable-key Quantum Message Authentication (QMA) scheme** $\Pi = (\text{KeyGen}, \text{Auth}, \text{Ver})$ with security parameter $\lambda$ samples a classical secret key $k \leftarrow \text{KeyGen}(1^\lambda)$ of length $\kappa(\lambda)$ and specifies:
- An authentication CPTP map $\text{Auth}_k : \mathcal{L}(\mathcal{M}) \to \mathcal{L}(\mathcal{M} \otimes \mathcal{T})$ implemented by a quantum circuit of non-Clifford depth $d_{\text{NC}}$ (e.g., $T$-depth or controlled-phase depth) using key $k$ (and optional per-session randomness/nonce);
- A verification CPTP map $\text{Ver}_k : \mathcal{L}(\mathcal{M} \otimes \mathcal{T}) \to \mathcal{L}(\mathcal{M} \oplus \mathbb{C}|\bot\rangle\langle\bot|)$ satisfying correctness $\text{Ver}_k(\text{Auth}_k(\rho)) = \rho$ for all $\rho \in \mathcal{D}(\mathcal{M})$.

Consider a QPT (or query-bounded) adversary $\mathcal{A}^{\text{Auth}_k, \text{Ver}_k}$ allowed up to $q_A$ adaptive queries to $\text{Auth}_k$ and $q_V$ adaptive queries to $\text{Ver}_k$ while holding an arbitrary entangled side-register $\mathcal{E}$. Let $\text{Adv}_{\Pi}^{\text{QMA-AV}}(\mathcal{A}; q_A, q_V)$ denote the trace-distance distinguishing advantage between the real oracle $(\text{Auth}_k, \text{Ver}_k)$ and the ideal authenticating-and-rejecting simulator (as formalized in Jiang [arXiv:2612.00296]).

**Open Problem (`SC2168`)**:
1. **Tight Non-Clifford Depth / $T$-Count Lower Bound**: Given that pure Clifford encryption/authentication ($d_{\text{NC}} = 0$) is broken under key reuse even at $q_V = 0$, determine the minimum non-Clifford circuit depth $d_{\text{NC}}^*(n, \lambda, q_A, q_V)$ required for a reusable-key QMA scheme to achieve $\text{Adv}_{\Pi}^{\text{QMA-AV}} \le \text{negl}(\lambda)$. Specifically, is $\Omega(\log n)$ non-Clifford depth (as in QFT-based constructions) necessary, or does an $O(1)$ $T$-depth (e.g., constant-depth IQP or single-layer $T$-gate sandwich) construction achieve full $(q_A, q_V)$ security?
2. **Minimum Tag-Qubit Overhead Under Multi-Verification Queries**: Prove tight upper and lower bounds on the minimum tag size $t^*(n, q_A, q_V, \varepsilon)$ needed for $\varepsilon$-secure reusable-key QMA with $q_V \ge 1$ verification queries. Does supporting $q_V = \text{poly}(\lambda)$ adaptive verification queries with adversarial entanglement strictly require larger tag overhead than $q_V = 0$ (beyond standard $\log(q_V / \varepsilon)$ union-bound scaling)?
3. **Standard-Model Instantiation Without QROM**: Determine whether full $(q_A, q_V)$ reusable-key QMA can be instantiated in the standard model from minimal quantum-resistant assumptions (specifically, quantum-secure PRFs or one-way state generators alone, without Quantum Random Oracles) with optimal tag overhead $t = O(\lambda)$.

## Known

Authenticating quantum states under a reused secret key $k$ is fundamentally more delicate than classical message authentication because an adversary can maintain quantum entanglement with previously authenticated ciphertexts and submit forged quantum states to a verification oracle. Jiang [arXiv:2612.00296] formulates a comprehensive security model capturing multiple authentication queries ($q_A$), multiple verification queries ($q_V$), and adversarial entanglement, proving two striking separations:
1. There exists a quantum authentication scheme secure without verification queries ($q_V = 0$) that becomes completely insecure when multiple verification queries ($q_V \ge 1$) are allowed;
2. Clifford-based quantum authentication fails under a quantum polynomial-time attack when the key is reused across multiple authentication queries ($q_A \ge 2$), even with zero verification queries ($q_V = 0$).

To achieve security in the full $(q_A, q_V)$ model, Jiang introduces the `Auth-QFT-Auth` framework using Quantum Fourier Transform (QFT) layers combined with PRFs / quantum random oracles. This raises a sharp open foundational question: what are the **tight information-theoretic and circuit-complexity lower bounds** (on tag-qubit overhead $t$, key length $|k|$, and non-Clifford circuit depth / $T$-count) required by *any* reusable-key quantum authentication scheme secure against $(q_A, q_V)$ adaptive entangled queries?

## Sources

- [Quantum Authentication: Security against Authentication and Verification Queries (arXiv:2612.00296)](https://arxiv.org/abs/2612.00296)

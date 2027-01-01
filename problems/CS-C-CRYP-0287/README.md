# Minimal Cryptographic Assumptions and Black-Box Separation Barriers for Quantum One-Shot Signatures Without Indistinguishability Obfuscation

## Question

A **One-Shot Signature (OSS)** scheme consists of QPT algorithms $(\mathsf{Setup}, \mathsf{KeyGen}, \mathsf{Sign}, \mathsf{Ver})$ parameterized by security parameter $\lambda \in \mathbb{N}_{\ge 1}$ with:
- **Correctness:** For every message $m \in \{0, 1\}^\lambda$,
  $$
  \Pr\Big[\mathsf{Ver}(\mathrm{CRS}, \mathrm{pk}, m, \sigma) = 1 \;:\; \mathrm{CRS} \leftarrow \mathsf{Setup}(1^\lambda),\; (\mathrm{pk}, |\mathrm{sk}\rangle) \leftarrow \mathsf{KeyGen}(\mathrm{CRS}),\; \sigma \leftarrow \mathsf{Sign}(\mathrm{CRS}, |\mathrm{sk}\rangle, m)\Big] \ge 1 - \mathrm{negl}(\lambda).
  $$
- **One-Shot Unforgeability:** For every QPT adversary $\mathcal{A}$,
  $$
  \Pr\Big[(m_0, \sigma_0) \ne (m_1, \sigma_1) \wedge \forall b \in \{0, 1\},\; \mathsf{Ver}(\mathrm{CRS}, \mathrm{pk}, m_b, \sigma_b) = 1 \;:\; \mathrm{CRS} \leftarrow \mathsf{Setup}(1^\lambda),\; (\mathrm{pk}, m_0, \sigma_0, m_1, \sigma_1) \leftarrow \mathcal{A}(\mathrm{CRS})\Big] \le \mathrm{negl}(\lambda).
  $$

**Open Problem (Two-Part Minimal Assumption Characterization).**
1. **iO-Free Standard-Model Construction:** Does there exist a standard-model construction of One-Shot Signatures based solely on standard post-quantum falsifiable assumptions without indistinguishability obfuscation -- specifically, from polynomial-modulus Learning With Errors (LWE) or Short Integer Solution (SIS) alone?
2. **Black-Box Separation vs. Implication From Post-Quantum Public-Key Primitives:** Prove or refute a quantum black-box separation between One-Shot Signatures and (a) collision-resistant hash functions (CRHFs) alone, and (b) post-quantum trapdoor claw-free functions (TCFs) / public-key encryption without obfuscation. In particular, does the existence of OSS with a classical CRS imply any classical public-key primitive beyond CRHFs, or can OSS be constructed from post-quantum iO + one-way functions (eliminating CRHFs as well)?

## Known

One-shot signatures (OSS), introduced by Amos, Georgiou, Kiayias, and Zhandry (STOC 2020), are a uniquely quantum cryptographic primitive: given a classical common reference string $\mathrm{CRS} \leftarrow \mathsf{Setup}(1^\lambda)$, anyone can sample a classical public verification key $\mathrm{pk}$ paired with a quantum signing state $|\mathrm{sk}\rangle$ that enables producing a valid classical signature $\sigma$ on any single chosen message $m$, after which $|\mathrm{sk}\rangle$ self-destructs so no QPT adversary can output valid signatures on two distinct messages $m_0 \ne m_1$ under the same $\mathrm{pk}$.

Shmueli and Zhandry (CRYPTO 2025) achieved the breakthrough first standard-model construction of OSS assuming post-quantum indistinguishability obfuscation (iO) and the Learning With Errors (LWE) problem. Huang (2026) weakens the second assumption to generic collision-resistant hash functions (CRHFs), proving that post-quantum iO plus CRHFs suffice for strongly unforgeable OSS. However, post-quantum iO remains an exceptionally heavy and poorly understood assumption compared to standard lattice assumptions (LWE/SIS) or basic Minicrypt/Cryptomania primitives, leaving the true minimal assumption landscape for standard-model OSS wide open.

- **Beyond Background Paper:** Huang (2026) replaces LWE with CRHFs inside the Shmueli-Zhandry (2025) framework while still requiring full post-quantum iO and sub-exponential $(2^{2t}, 2^{-2t})$-secure CRHFs; eliminating iO (moving to standard LWE/SIS) or proving a black-box separation from CRHFs/TCFs remains a flagship open problem in quantum cryptography.
- **Degenerate Guards:** Require $\lambda \ge 1$, non-trivial message space $|\mathcal{M}_\lambda| \ge 2$ (otherwise two distinct messages $m_0 \ne m_1$ do not exist), and uniform QPT adversaries with polynomial quantum circuit size in $\lambda$.

## Sources

- [A Note on One-Shot Signatures (arXiv:2612.44298)](https://arxiv.org/abs/2612.44298)

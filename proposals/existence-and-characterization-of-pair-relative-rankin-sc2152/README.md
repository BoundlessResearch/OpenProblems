# Existence and Characterization of Pair-Relative Ranking Reversals Between RFC 10024 Concatenation and LAMPS Composite Hybrid KEM Combiners Over Standardized Component Pairs

## Question

Let $\mathcal{P}_{\mathrm{std}}$ be the finite set of standardized PQ/T component KEM pairs shared by RFC 10024 ($\Gamma_{\mathrm{cat}}$) and LAMPS composite ML-KEM ($\Gamma_{\mathrm{LAMPS}}$) with $|\mathcal{P}_{\mathrm{std}}| \ge 2$. A security or resource quantity $Q : \{\Gamma_{\mathrm{cat}}, \Gamma_{\mathrm{LAMPS}}\} \times \mathcal{P}_{\mathrm{std}} \to \mathbb{R}$ induces a **pair-relative ranking reversal** on $\mathcal{P}_{\mathrm{std}}$ if there exist distinct pairs $p, q \in \mathcal{P}_{\mathrm{std}}$ such that
$$
d_Q(p) \cdot d_Q(q) < 0,
$$
where $d_Q(p) = Q(\Gamma_{\mathrm{LAMPS}}, p) - Q(\Gamma_{\mathrm{cat}}, p)$.

Let $\mathcal{F}_{\mathrm{crypt}}$ denote the class of well-defined cryptographic security quantities (e.g., concrete IND-CCA2 / binding / multi-target security loss bounds, concrete QROM reduction tightness overhead, or key-schedule side-channel distinguishing advantage) and operational resource quantities (e.g., Keccak sponge absorption blocks, peak SRAM/stack footprint, or constant-time latency under standardized parameter sets) that are NOT invariant under arbitrary post-processing of the combiner output.

**Open Problem.**
1. **Existence of a Standardized-Pair Ranking Reversal:** Does there exist a natural cryptographic security or concrete resource quantity $Q \in \mathcal{F}_{\mathrm{crypt}}$ evaluated on the standardized pairs $\mathcal{P}_{\mathrm{std}}$ of RFC 10024 and LAMPS composite ML-KEM such that $d_Q(p) \cdot d_Q(q) < 0$ for some $p, q \in \mathcal{P}_{\mathrm{std}}$?
2. **Necessary and Sufficient Structural Condition:** Characterize the exact algebraic or information-theoretic closure class of quantities $Q$ (strictly larger than data-processing-monotone quantities and additive pair-combiner functions) for which $d_Q$ is guaranteed to be sign-consistent across every standardized PQ/T pair family $\mathcal{P}_{\mathrm{std}}$ whenever the combiner label and ciphertext-length schedules satisfy NIST SP 800-227 / RFC 10024 alignment constraints.

## Known

Post-quantum/traditional (PQ/T) hybrid Key Encapsulation Mechanisms $\Gamma[\Pi_{\mathrm{PQ}}, \Pi_{\mathrm{T}}]$ combine a post-quantum KEM $\Pi_{\mathrm{PQ}}$ and a classical KEM $\Pi_{\mathrm{T}}$ using a combiner $\Gamma$. Two major standardized combiners are the RFC 10024 concatenation combiner $\Gamma_{\mathrm{cat}}$ and the IETF LAMPS composite ML-KEM combiner $\Gamma_{\mathrm{LAMPS}}$, which share three standardized component pairs $\mathcal{P} = \{p_1, p_2, p_3\}$ (such as ML-KEM-768 with X25519 or P-256, and ML-KEM-1024 with P-384).

Khellat and Nasoori (2026) formalize when a comparison between $\Gamma_{\mathrm{cat}}$ and $\Gamma_{\mathrm{LAMPS}}$ is genuinely about the combiners rather than an artifact of the chosen component pair. For a real-valued security or cost quantity $Q$, define the combiner effect at pair $p \in \mathcal{P}$ by
$$
d_Q(p) := Q(\Gamma_{\mathrm{LAMPS}}[p]) - Q(\Gamma_{\mathrm{cat}}[p]).
$$
They prove (Theorem 3.1) that if the pair-induced variation $\Delta_Q := \max_{p, q \in \mathcal{P}} |d_Q(p) - d_Q(q)|$ satisfies $\Delta_Q < 2 \min_{p \in \mathcal{P}} |d_Q(p)|$ (with sharp constant $2$), then $d_Q$ maintains a single strict sign across all $p \in \mathcal{P}$. Moreover, because the LAMPS shared secret is a deterministic post-processing of the concatenated shared secrets and public transcript, Theorems 4.3 and 4.4 prove that every quantity satisfying data-processing monotonicity (including adversaries with quantum side information) cannot reverse the ranking across $\mathcal{P}$. For concrete efficiency metrics (emitted length, free context bits, Keccak permutation count), measurements pass without sign reversal -- though the Keccak permutation ratio sits exactly at the sharp boundary, one octet of label length from margin.

- **Post-Processing Barrier:** Any adversary advantage or min-entropy functional that is non-increasing under deterministic post-processing of $(K_1 \| K_2, \mathrm{ct}_1, \mathrm{ct}_2, \mathrm{pk}_1, \mathrm{pk}_2)$ is provably sign-consistent (Theorems 4.3-4.4), so any witness $Q$ must exploit either non-monotone concrete reduction overhead, thresholded sponge block boundaries (where Keccak rate alignment flips by one permutation block between pairs), or implementation-level resource discontinuities.
- **Degenerate Cases:** Exclude trivial constant or zero-difference pairs ($d_Q(p) = 0$) and require $|\mathcal{P}_{\mathrm{std}}| \ge 2$ with distinct standardized component pairs.

Primary source open-problem statement: "It remains open whether some quantity at a standardised pair reverses the ranking."

## Sources

- [Comparing Hybrid KEM Combiners Across Component Pairs (arXiv:2612.50957)](https://arxiv.org/abs/2612.50957)

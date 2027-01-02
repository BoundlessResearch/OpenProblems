# Protocol-Level Composability, Stripping-Resistant Hybrid Verification, and Minimum-Ledger-Growth Bounds for Post-Quantum Blockchain Transitions

## Question

Consider a blockchain state-transition protocol $\Pi$ validating blocks $B_1, \dots, B_T$ containing $N_t$ transactions per block under a legacy transaction/script size cap $S_{\text{tx}}$ and per-block verification deadline $D_{\text{blk}}$. During a quantum transition epoch, each transaction $\tau$ authenticates message $m_\tau$ using a hybrid signature combiner $\text{Hyb}(\Sigma_{\text{cl}}, \Sigma_{\text{pq}})$ pairing a classical scheme $\Sigma_{\text{cl}}$ (key/sig size $(k_1, s_1)$, verify time $v_1$) with a post-quantum scheme $\Sigma_{\text{pq}}$ (key/sig size $(k_2, s_2)$, verify time $v_2$), optionally aggregated or compressed via a block-level proof or public-key-recovery transform $\mathcal{C}$.

A hybrid blockchain protocol $\Pi_{\text{hyb}}$ must simultaneously satisfy:
1. **Strong Hybrid EUF-CMA & Stripping Resistance**: Unforgeability holds if **either** $\Sigma_{\text{cl}}$ is EUF-CMA against classical PPT adversaries **or** $\Sigma_{\text{pq}}$ is EUF-CMA against QPT adversaries, and no downgrade/stripping adversary controlling legacy script paths can cause a validating node to accept a transaction with only one valid component;
2. **Public-Key Recovery / Amortized Storage Efficiency**: Total authenticated ledger growth per transaction $\Delta_{\text{ledger}}(\tau) = |\text{pk}_{\text{stored}}(\tau)| + |\sigma(\tau)|$ is minimized subject to stateless or bounded-state full-node sync;
3. **Burst-Deadline Verification Feasibility**: Worst-case block validation time across $N_t$ transactions respects $T_{\text{ver}}(B_t) \le D_{\text{blk}}$.

**Open Problem**:
1. **Minimum Amortized Ledger-Growth Bound for Stripping-Resistant Hybrid Signatures**: In the standard model (or QROM) for lattice-based schemes (ML-DSA / Falcon) combined with ECDSA without trusted-setup SNARKs, prove tight lower bounds on the per-transaction amortized ledger footprint $\Delta_{\text{ledger}}^*$ achievable by any stripping-resistant hybrid blockchain signature protocol that supports public-key recovery (eliminating explicit $897$-byte+ per-tx public keys) while maintaining $O(1)$ per-transaction verification latency.
2. **Zero-Downgrade Script-Compatibility Characterization**: Formally characterize the minimal consensus-layer / scripting-opcode extension required to make hybrid `ECDSA + PQ` enforcement strictly non-strippable across UTXO (Bitcoin Script) and account-based (EVM) execution models during multi-year soft-fork migrations where legacy classical addresses coexist with hybrid/PQ addresses.

## Known

Migrating major public blockchains (Bitcoin, Ethereum, BNB Smart Chain, TRON, Solana) from ECDSA/EdDSA to NIST-standardized post-quantum signatures (ML-DSA, SLH-DSA, Falcon) poses severe storage, verification, and protocol-compatibility challenges. Mikhaiel and Ghadafi (2026, arXiv:2611.34229) benchmark standalone and hybrid (`ECDSA + PQ`) signature schemes across five major chains. They find that while lattice-based verification stays affordable (even Solana at `ECDSA+ML-DSA-87` averages roughly $11$ single-core hours/day), storage overhead is drastic: even `Falcon-512` would expand historical ledgers by $79\%$ (Solana) to $229\%$ (TRON) and roughly $2\times$ on Bitcoin, excluding public-key storage (whereas Ethereum/BNB/TRON currently recover ECDSA public keys from signatures without storing them explicitly, standard ML-DSA lacks public-key recovery and Falcon's $897$-byte public key exceeds its signature size). Furthermore, hybrid deployments (`ECDSA+Falcon-512` taking $64.39\text{ }\mu\text{s}$ vs. $30.06\text{ }\mu\text{s}$ for `Falcon-512` alone) must enforce dual verification at the protocol level to prevent **signature-stripping attacks** under legacy transaction and scripting limits.

Primary source open-problem statement: "Hybrid configurations introduce additional verification and storage costs, while existing transaction and scripting constraints mean that adopting post-quantum signatures would also require changes to blockchain protocols."

## Sources

- [Evaluating Post-Quantum and Hybrid Signatures for Blockchains: Performance, Storage and Ledger Growth (arXiv:2611.34229)](https://arxiv.org/abs/2611.34229)

# Scaling Laws for Physical Side-Channel Leakage Observability of Parallel ML-KEM Verification across Heterogeneous FPGA Process Nodes and Parallelism Widths

## Question

Consider a hardware FPGA implementation of ML-KEM FO-verification comparing a re-encrypted ciphertext $\tilde{c}$ against an input ciphertext $c$ across $L$ coefficient words using a parallel datapath of width $W \ge 1$ (processing $W$ words per clock cycle) on an FPGA fabric generation parameterized by $\theta = (C_{\text{sw}}, \sigma_{\text{bg}}^2, \sigma_{\text{meas}}^2, f_{\text{clk}})$, where $C_{\text{sw}} > 0$ is the effective switching capacitance per comparator/LUT, $\sigma_{\text{bg}}^2(W)$ is the uncorrelated algorithmic/fabric switching noise variance, $\sigma_{\text{meas}}^2 > 0$ is the measurement-probe thermal noise variance, and $f_{\text{clk}}$ is the clock frequency.

In each clock cycle $t \in \{1, \dots, \lceil L/W \rceil\}$, let $S_t \in \{0, 1\}^W$ be the secret-dependent comparison/mismatch indicator vector (where a single-bit or multi-bit mismatch occurs in a chosen-ciphertext side-channel query). Under a linear switching-power / EM leakage model with per-lane coupling weights $w_1, \dots, w_W > 0$, the observed leakage sample is
$$Y_t = C_{\text{sw}} \sum_{j=1}^{W} w_j \phi(S_{t, j}) + \xi_t, \qquad \xi_t \sim \mathcal{N}\bigl(0,\; \sigma_{\text{bg}}^2(W) + \sigma_{\text{meas}}^2\bigr),$$
and leakage observability is quantified by the Welch $t$-test Test Vector Leakage Assessment (TVLA) statistic $t_{\text{TVLA}}(N_{\text{tr}}; W, \theta)$ over $N_{\text{tr}}$ traces (equivalently, the minimum number of traces $N_{\text{det}}(W, \theta)$ required to exceed the standard $|t| > 4.5$ detection threshold with probability $\ge 1 - \delta$).

**Open Problem (SC2177):**
1. **Cross-Generation Leakage Observability Scaling Law**: Characterize the exact scaling of $N_{\text{det}}(W, \theta)$ and single-query SNR as a function of parallelism width $W$ and FPGA process-node parameters $\theta = (C_{\text{sw}}, \sigma_{\text{bg}}^2, \sigma_{\text{meas}}^2, f_{\text{clk}})$, identifying the exact architectural regime boundary where parallel width $W$ amplifies coherent mismatch leakage faster than uncorrelated algorithmic noise $\sigma_{\text{bg}}^2(W)$ masks it.
2. **Transferable Leakage Certification Across FPGA Generations**: Given a masking/hiding protection (e.g., $d$-th order Boolean masking plus bounded-jitter shuffling) certified to require $N_{\text{det}} \ge N_0$ traces on a reference FPGA generation $\theta_1$, establish tight necessary and sufficient hardware transfer inequalities guaranteeing $N_{\text{det}}(W_2, \theta_2) \ge N_0'$ on a newer generation $\theta_2$ without full physical re-profiling.

## Known

NIST's standardized post-quantum key encapsulation mechanism ML-KEM (Kyber) relies on Fujisaki-Okamoto (FO) re-encryption and constant-time ciphertext verification during decapsulation to achieve IND-CCA2 security. Ranney et al. (2026) evaluate hardware FPGA implementations of ML-KEM verification under physical power and electromagnetic (EM) side-channel analysis, demonstrating that wider parallelized hardware architectures exhibit *clearer* instantaneous leakage signals despite higher concurrent switching activity, and that naive countermeasures such as dummy operations or randomized delays degrade throughput without eliminating leakage.

Crucially, migrating ML-KEM hardware implementations across FPGA generations (e.g., from $28$ nm to $16$ nm FinFET to $7$ nm/Versal fabrics) simultaneously changes per-LUT switching capacitance, supply-rail parasitic filtering, background electronic noise, and achievable parallelism width $W$. Ranney et al. explicitly identify characterizing how architectural differences across FPGA generations govern physical leakage observability as open future work.

The exact verbatim quote appears in Section VI (Discussion / Future Work) of Ranney et al. (arXiv:2606.31681, 2026-06-30) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper evaluates fixed FPGA targets and explicitly leaves cross-generation architectural effects on leakage observability open.

Primary source open-problem statement: "Future work should evaluate how architectural differences across FPGA generations influence leakage observability."

## Sources

- [Exploring Side-Channel Protections in Hardware Implementations of PQC ML-KEM Verification (arXiv:2606.31681)](https://arxiv.org/abs/2606.31681)

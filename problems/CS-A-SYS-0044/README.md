# Optimal Rewrite-Stopping Policies and Monotone Bit-Clearing Capacity for In-Place Neural Weight Updates in NOR Flash

## Question

1. **Optimal Rewrite Stopping Policy**: Under stochastic task drift $\{\mathcal{D}_t\}_{t \ge 1}$, cumulative program-disturb wear $c_{\mathrm{prog}}$, block-erase wear $c_{\mathrm{erase}}$, and accuracy penalty $\lambda \Delta_t$, characterize the optimal renewal/stopping time $\tau^*$ (as a function of remaining bit-budget $\|W^{(t)}\|_1$, auxiliary ratio $a/d$, and observed excess risk $\Delta_t$) that minimizes long-run average flash wear plus accuracy loss.
2. **Monotone Update Capacity**: Given bit-width $b$, weight dimension $d$, sparsity cap $\rho$, and target excess risk $\varepsilon$, establish tight upper and lower bounds on the maximum number of sequential erase-free updates $T_{\max}(d, b, a, \varepsilon)$ achievable by monotone bit-clearing codes (generalizing Write-Once Memory codes to continuous neural loss landscapes).
3. **Crash-Safe Monotone Programming Order**: Determine a bit-clearing permutation order over $W^{(t-1)} \to W^{(t)}$ that minimizes worst-case intermediate accuracy drop $\max_{\text{prefix } k} \mathcal{L}_t(\tilde{W}_k^{(t)}, \theta^{(t)})$ under arbitrary power interruptions.

## Known

Microcontroller-deployed neural networks require periodic field updates to adapt to new users and classes, but NOR flash memory enforces an asymmetric physical write constraint: programming can only clear bits ($1 \to 0$), whereas setting a bit back to $1$ requires erasing an entire $4\text{ KB}$ block. Ahmed (2026) introduced `InPlace`, a server-assisted update method that constrains weight updates to values reachable strictly by clearing bits (modifying at most $10\%$ of weights per update) while placing a small set of retrained auxiliary parameters in blank flash. Across networks with $22{,}848$ to $277{,}920$ weights over $17$ successive updates, `InPlace` eliminated all weight-block erases and achieved mean accuracy within $-0.07$ percentage points (95% CI $[-0.21, +0.06]$) of unconstrained full updates on the largest network (and within $0.8$ to $1.1$ percentage points on smaller networks).

Because bit clearing is irreversible until a full block erase, successive in-place updates monotonically shrink the Hamming weight (number of remaining $1$-bits) of the stored weight array, gradually shrinking the reachable parameter set and exposing cells to repeated program-disturb wear and power-interruption corruption mid-update. Determining the mathematically optimal stopping rule for triggering a full block erase/rewrite -- and characterizing the maximum number of sequential updates achievable at a prescribed accuracy loss -- remains open.

Primary source open-problem statement: "Future work should determine when a full rewrite is worthwhile and how other flash chips behave after an interruption."

## Sources

- [In-Place Updating of Neural Network Weights in NOR Flash Memory Without Erase Operations (arXiv:2612.48998)](https://arxiv.org/abs/2612.48998)

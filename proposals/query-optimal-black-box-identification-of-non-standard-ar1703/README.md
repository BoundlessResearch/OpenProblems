# Query-Optimal Black-Box Identification of Non-Standard GPU Global Constant Cache Replacement Automata

## Question

For general associativity $k \ge 4$ and state bound $M$ (and specifically for the $k = 8$ GCC regime):
1. **Exact Query Complexity**: Determine tight upper and lower bounds (in terms of $k$, $|C|$, and the minimal canonical state count $n = |Q_{\min}|$) on the number of adaptive reset-and-probe accesses $T(k, n)$ required to uniquely identify an arbitrary policy $\mathcal{M} \in \mathcal{F}_{\mathrm{GCC}}(k, M)$ up to observational equivalence using only binary hit/miss probes.
2. **Distinguishing Hierarchy**: Characterize whether the class $\mathcal{F}_{\mathrm{GCC}}(k, M)$ admits a polynomial-length universal distinguishing sequence $D(k, b)$ for $b$-bit RRIP/SRRIP/DRRIP/BIP and segmented-priority policies, or whether separating mixed instruction-data priority states requires $\Omega(2^{c k})$ adaptive probes in the worst case.
3. **Minimal Canonical Representation of GCC**: Establish a provably sound and complete active learning algorithm that recovers the minimal quotient automaton $Q_{\min}$ of the NVIDIA GCC replacement policy from bounded-length SASS microbenchmarks with provable soundness guarantees (zero false merges on mixed instruction/constant streams).

## Known

Modern GPU microarchitecture simulators exhibit substantial fidelity gaps on contemporary AI and Large Language Model (LLM) workloads because undocumented cache indexing, slice routing, and replacement policies are modeled using legacy assumptions. Using fine-grained SASS-level microbenchmarking in GemAtlas, Wang et al. (2026) reverse-engineered the memory hierarchy across four NVIDIA GPU architectures (H20, H100 Hopper, A800 Ampere, and RTX 4090 Ada), reducing average simulation mean absolute percentage error (MAPE) from $31.69\%$ to $22.24\%$ overall and from $34.04\%$ to $23.98\%$ on real-world LLM operators.

A critical unresolved component discovered by GemAtlas is the Global Constant Cache (GCC), which is verified to be an $8$-way set-associative cache with $64$ sets and $256\text{ B}$ cache lines (total capacity $64 \times 8 \times 256\text{ B} = 128\text{ KiB}$). In mixed instruction and constant-data microbenchmarks, the GCC replacement policy strictly violates standard LRU, FIFO, and Tree-PLRU semantics: after eight constant lines fill a set, the ninth insertion does not evict the first-filled line, and re-accessing any resident line other than that specific victim does not alter which line is evicted next. While Wang et al. confirmed this non-standard behavior experimentally, exact structural identification of the GCC replacement automaton and the minimum query complexity required to uniquely learn such deterministic set-associative replacement policies from latency-only SASS probes remain open.

Primary source open-problem statement: "We leave a detailed characterization of the GCC replacement policy to future work."

## Sources

- [Uncovering the Memory Hierarchy of Modern NVIDIA GPUs for Accurate Simulation (arXiv:2611.13860)](https://arxiv.org/abs/2611.13860)

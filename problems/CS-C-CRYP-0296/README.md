# Information-Theoretic Memory-Time-Leakage Lower Bounds and Multi-Scale Normalization for Zero-Knowledge UNSAT Certification

## Question

Let $\phi$ be an unsatisfiable CNF formula over $v$ variables with clause polynomial degree bound $d$, and let $\Pi = ((C_1, \mathbf{h}_1), \dots, (C_n, \mathbf{h}_n))$ be a valid chained weakened-resolution refutation of $\phi$ with chain lengths $L_i = |\mathbf{h}_i| - 1 \ge 1$ and total resolution-step volume $N = \sum_{i=1}^n L_i$.

Consider any **zero-knowledge proof-of-knowledge (ZKPoK) protocol** $\mathcal{P} = (P, V)$ in the $(\mathcal{F}_{\text{ZK}}, \mathcal{F}_{\text{RAM}})$-hybrid (or VOLE-ZK) model that verifies membership of a weakened-resolution refutation $\Pi$ for $\phi$ under a **public leakage profile** $\mathcal{L}(\Pi)$ satisfying:
1. **Strict Shape Privacy**: $|\mathcal{L}(\Pi)| \le c \log(N + n)$ bits of public metadata (at most logarithmic in proof size, e.g., $(\phi, d, N, n)$ or a constant number of public bucket counts), revealing zero per-step chain-length sequence information to any static malicious verifier (formalized via identical-distribution or computationally indistinguishable simulation from $\mathcal{L}(\Pi)$ alone).
2. **Prover Resource Metrics**: Let $S_{\mathcal{P}}(\Pi)$ denote the peak authenticated prover memory (in field elements) required to maintain live clauses and oblivious RAM / wire state, and let $T_{\mathcal{P}}(\Pi)$ denote the total prover cryptographic gate complexity (number of authenticated multiplications / VOLE-ZK gates).

Under fixed-$k$ normalization (`k-Chain-ZkUnsat`), every normalized step processes $k$ resolutions in one batch, yielding:
$$T_{\text{fixed}}(\Pi, k) = \Theta\!\left(d \cdot k \sum_{i=1}^n \left\lceil \frac{L_i}{k} \right\rceil\right), \qquad S_{\text{fixed}}(\Pi, k) = \Theta\!\left(d \cdot \left(|\phi| + \sum_{i=1}^n \left\lceil \frac{L_i}{k} \right\rceil\right)\right),$$
so for heavy-tailed distributions where $n \approx N / \log N$ and $\max_i L_i = \Omega(\sqrt{N})$, no single static $k$ simultaneously achieves $T = O(d N)$ and $S = o(d N)$.

### Open Problem
1. **Memory-Time-Leakage Lower Bound**: For any statically zero-knowledge proof-of-knowledge protocol $\mathcal{P}$ for chained weakened-resolution refutations with leakage $|\mathcal{L}(\Pi)| = O(\log N)$ (zero per-step chain-length leakage), prove or refute whether there exists a family of UNSAT proofs $\{\Pi_N\}$ with total step count $N$ and chain-length empirical entropy $H(L)$ such that:
   $$S_{\mathcal{P}}(\Pi_N) \cdot T_{\mathcal{P}}(\Pi_N) = \Omega\!\left(d^2 \cdot N^{1 + \alpha}\right)$$
   for an explicit constant $\alpha > 0$ (or specifically $\Omega(d^2 N \cdot n / \text{polylog } N)$ when oblivious RAM / permutation checks are accounted for).
2. **Multi-Scale Oblivious Normalization Separation**: Determine whether a **geometric multi-scale normalization scheme** with public bucket lengths $k_j = 2^j$ ($j = 0, 1, \dots, \lfloor \log_2 k_{\max} \rfloor$), where each chain $L_i$ is padded to the nearest power of two and chains are routed via a zero-knowledge oblivious permutation / zk-ORAM to hide bucket-to-clause correspondence, achieves simultaneously:
   - Strictly $O(d \cdot N \log \log N)$ prover gate complexity (beating fixed-$k$ padding overhead $\Theta(d \cdot k n)$ by an unbounded factor as $k \to \infty$), and
   - Strictly $o(d \cdot N)$ peak prover memory, while leaking only $(\phi, d, N)$ (zero bucket-count histogram leakage, or at most $O(\log \log N)$ bits).

## Known

Zero-knowledge certification of Boolean formula unsatisfiability (ZK-UNSAT) allows a prover to convince a verifier that a CNF formula $\phi$ has no satisfying assignment without revealing the underlying SAT-solver refutation proof (which may leak proprietary circuit structures, vulnerability witnesses, or solver heuristics). Baseline `ZkUnsat` (Luo et al.) verifies unfolded binary weakened-resolution proofs in zero knowledge using polynomial clause encodings and VOLE-based ZK backends, but suffers from severe prover memory overhead because unfolding chained resolution proofs (such as LRAT/DRAT) into binary steps multiplies the number of intermediate clauses stored in authenticated prover RAM.

In *Scaling Zero Knowledge UNSAT Verification via Normalized Chaining* (Karthikeyan et al., 2026), the authors introduce `k-Chain-ZkUnsat`, which preprocesses any chained resolution refutation with per-clause chain lengths $(L_1, \dots, L_n)$ into a normalized proof where every derived clause is justified by a weakened-resolution chain of fixed public length $k$: short chains ($L_i < k$) are padded by weakly resolving a clause with itself, and long chains ($L_i > k$) are decomposed into $\lceil L_i / k \rceil$ consecutive length-$k$ chains. This normalization leaks only the public tuple $(\phi, k, |\Pi_k|, d)$ (where $|\Pi_k| = \sum_{i=1}^n \lceil L_i / k \rceil$ and $d$ is the clause polynomial degree) and cuts peak prover memory below $25\%$ of baseline `ZkUnsat` for $k = 16$, shifting the primary bottleneck from prover RAM to prover runtime.

However, fixed-length normalization pays a steep padding penalty whenever real-world SAT proofs exhibit heavy-tailed chain-length distributions (many short chains $L_i \ll k$ alongside a few long chains $L_i \gg k$): total prover work scales with $k \cdot \sum_{i=1}^n \lceil L_i / k \rceil$, which can inflate cryptographic gate count by up to a factor of $k$ on short-chain steps. Conversely, exposing per-step chain lengths (`Var-Chain`) breaks zero knowledge by leaking the chain-length histogram. This raises a fundamental open question at the intersection of proof complexity and zero-knowledge cryptography: what is the tight memory-time-leakage trade-off for zero-knowledge weakened-resolution verification, and can multi-scale oblivious normalization asymptotically beat fixed-$k$ padding?

- **Baseline & Normalized Chaining**: `ZkUnsat` (Luo et al., 2022) unfolds every chain to $k = 1$, giving $T = O(d N)$ but $S = \Theta(d N)$ live clauses. `k-Chain-ZkUnsat` (Karthikeyan et al., 2026) proves static zero knowledge (Theorem 1) for fixed public $k$, reducing memory by $> 4\times$ at $k = 16$ while leaving optimal padding/multi-scale trade-offs and lower bounds unaddressed.
- **Unresolved Beyond Background Literature**: Existing streaming and sublinear-memory ZK-SNARK/VOLE-ZK compilers (e.g., Gemini, Bootle et al.) trade prover space $S$ against time $T$ for general arithmetic circuits via recursive folding or checkpointing, but do not exploit the DAG clause-deletion structure of LRAT/resolution proofs or bound the padding-versus-leakage overhead specific to variable-length resolution chains.
- **Core Obstacle**: Hiding which clauses belong to which geometric bucket $k_j$ requires decoupling the chronological clause-derivation order from the bucket execution order. Because resolution chains have arbitrary DAG data dependencies, executing buckets in a fixed oblivious schedule either leaks the DAG dependency depth across buckets or forces $O(\log N)$-overhead oblivious memory accesses that may negate the padding savings.

## Sources

- [Scaling Zero Knowledge UNSAT Verification via Normalized Chaining (arXiv:2609.19353)](https://arxiv.org/abs/2609.19353)

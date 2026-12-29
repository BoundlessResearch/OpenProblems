# NP-Completeness of Single-Machine Unit-Job Scheduling with Constant Minimum Precedence Delays

## Question

For a fixed constant integer $\ell \ge 3$, consider the single-machine unit-processing-time scheduling problem $1 \mid \mathrm{prec}(\ell^{\min}), \ell_{i,j} = \ell, p_j = 1 \mid C_{\max} \le D$: given a precedence directed acyclic graph $G = (V, A)$ on $n$ unit-time jobs ($p_j = 1$) and a deadline $D$ (in binary), decide whether there exists a non-overlapping schedule $f : V \to \mathbb{N}$ finishing by time $D$ (i.e., $f(j) + 1 \le D$ for all $j \in V$) such that whenever $(i, j) \in A$, job $j$ starts at least $\ell$ time units after job $i$ completes ($f(i) + 1 + \ell \le f(j)$).

Is $1 \mid \mathrm{prec}(\ell^{\min}), \ell_{i,j} = \ell, p_j = 1 \mid C_{\max} \le D$ $\mathrm{NP}$-complete for every constant $\ell \ge 3$?

## Known

- Bodlaender and Mallem (*The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth*, `arXiv:2605.03727v1`, Section 5) prove that $1 \mid \mathrm{prec}(\ell^{\min}), \ell_{i,j} = \ell, p_j = 1 \mid C_{\max} \le D$ is $\mathrm{XNLP}$-complete parameterized by $\ell$ plus the width of the precedence DAG (hence $\mathrm{XNLP}$-hard parameterized by $\ell$), and write verbatim: *"As such, it is still open whether $1|prec(\ell^{min}), \ell_{i,j} = \ell, p_j=1|C_{max} \le D$ is NP-complete for constant $\ell \ge 3$."*
- The next sentence notes that this single-machine question mirrors the classical open problem of Ullman (1975) asking whether $P \mid \mathrm{prec}, p_j = 1 \mid C_{\max} \le D$ is $\mathrm{NP}$-complete for a constant number of machines $m \ge 3$.
- When non-unit processing times $p_j \in \{1, 2\}$ are permitted, $\mathrm{NP}$-completeness is already known for constant $\ell \ge 2$; Hanen, Munier-Kordon, and Mallem (*Single Machine Scheduling with Precedence Constraints and Bounded Maximum Delay Value*, J. Comb. Optim. 51(3), 2026) prove $\mathrm{XNLP}$-completeness parameterized by width for $\ell \ge 3$ and $p_j \in \{1, 2\}$, while explicitly noting that $\mathrm{NP}$-hardness for constant $\ell \ge 3$ and unit processing times $p_j = 1$ remains open.

## Sources

- **Primary source:** Hans L. Bodlaender and Maher Mallem (2026), *The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle Product and Directed Bandwidth*, `arXiv:2605.03727v1`, Sections 2, 3.2, and 5 ([arXiv:2605.03727](https://arxiv.org/abs/2605.03727)).
- **Follow-up confirmation:** Claire Hanen, Alix Munier-Kordon, and Maher Mallem (2026), *Single Machine Scheduling with Precedence Constraints and Bounded Maximum Delay Value*, Journal of Combinatorial Optimization 51(3) ([HAL:hal-05600526](https://hal.science/hal-05600526)).

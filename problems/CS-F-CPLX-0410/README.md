# Average-Case Hardness Reduction from Planted Clique to Hypergraphic Planted Clique Detection

## Question

For a fixed integer uniformity $d \ge 3$, consider the $d$-uniform **Hypergraphic Planted Clique (HPC)** detection problem on $N$ vertices with clique size $\kappa$: distinguish the null Erdős–Rényi $d$-uniform hypergraph $\mathcal{H}_d(N, 1/2)$ (where each $d$-subset is included independently with probability $1/2$) from $\mathcal{H}_d(N, 1/2, \kappa)$ (where a uniformly random $\kappa$-vertex subset $K$ is chosen and all $\binom{\kappa}{d}$ of its $d$-subsets are placed in the hypergraph, while all remaining $d$-subsets appear independently with probability $1/2$).

For every $d \ge 3$ and every $\tau' \in (0, 1/2)$, does there exist $\tau \in (0, 1/2)$, a polynomially bounded target size $N(n) \ge n$, and a randomized polynomial-time reduction mapping standard graph Planted Clique instances ($d = 2$, $k = \lfloor n^{1/2 - \tau} \rfloor$) to $d$-uniform HPC instances ($\kappa = \lfloor N(n)^{1/2 - \tau'} \rfloor$) such that the pushforward distributions are $o(1)$-close in total variation distance to $\mathcal{H}_d(N(n), 1/2)$ and $\mathcal{H}_d(N(n), 1/2, \kappa)$ respectively?

## Known

Yuetian Luo and Anru R. Zhang (*Open Problem: Average-Case Hardness of Hypergraphic Planted Clique Detection*, arXiv:2009.05870, 2020) observed that standard Planted Clique ($d = 2$) is conjecturally hard below the $\sqrt{n}$ computational barrier ($k \ll \sqrt{n}$), and likewise posed the HPC detection hypothesis for $d \ge 3$ when $\kappa \ll \sqrt{N}$. Although reductions from HPC to other hypergraph/tensor problems (such as hypergraph/tensor PCA and clustering) have been established, reducing standard PC ($d = 2$) to $d$-uniform HPC ($d \ge 3$)—or establishing their average-case computational equivalence—remains open, and was reaffirmed as an open problem in the 2026 survey *High-Dimensional Statistics: Reflections on Progress and Open Problems* (arXiv:2605.05076).

From the abstract of arXiv:2009.05870: "We ask if more evidence for the computational hardness of HPC detection can be developed."

## Lean statement

Formalized standalone in `TC1084.lean` as `DriveCurated.Batch206.TC1084.PlantedCliqueToHypergraphAverageCaseReduction` against Mathlib `v4.36.0`, with the one-tape deterministic Turing machine and `FP` definitions inlined from `MachineModel.lean`. Defines `allUEdges`, exact hypergraph distributions `nullHyperPMF` and `plantedHyperPMF`, canonical increasing-tuple encoding/decoding `allIncTuples`, `encodeUHyper`, `decodeUHyper`, pushforward distribution `pushforwardGraphToHyper` over `F(n)` uniform coin bits, total variation distance `tvDistHyper`, and four proved sanity theorems (`tvDistHyper_self`, `tvDistHyper_nonneg`, `tvDistHyper_symm`, `nullHyperPMF_nonneg`).

## Sources

- [Open Problem: Average-Case Hardness of Hypergraphic Planted Clique Detection (Luo and Zhang, 2020)](https://arxiv.org/abs/2009.05870)
- [High-Dimensional Statistics: Reflections on Progress and Open Problems (2026)](https://arxiv.org/abs/2605.05076)

# Parameterized Complexity of Dual Minimum Height Lineal Topology (Dual MinHLT) on General Graphs

## Question

A *lineal topology* (or *DFS tree*) of a graph $G$ is a rooted spanning tree $T$ of $G$ such that every edge of $G$ connects an ancestor and a descendant in $T$. Measuring height by the maximum number of vertices on a root-to-leaf path (so the root has depth $1$), the **Dual Minimum Height Lineal Topology** (**Dual MinHLT**) problem asks, given a simple graph $G$ on $n \ge 2$ vertices and an integer $1 \le k < n$, whether $G$ admits a lineal topology of height at most $n - k$.

Parameterized by $k$, is **Dual MinHLT** in $\mathrm{FPT}$? Equivalently, is there a deterministic Turing machine deciding valid instances $(n, k, G)$ in time at most $f(k) \cdot (n + 1)^c$ for some computable function $f : \mathbb{N} \to \mathbb{N}$ and constant $c \in \mathbb{N}$?

## Known

For the natural height parameter $h$, Minimum Height Lineal Topology (MinHLT, deciding whether $G$ has a DFS tree of height at most $h$, i.e., treedepth bounded via a DFS tree) is known to be fixed-parameter tractable ($\mathrm{FPT}$). In *On the Parameterized Complexity of Lineal Topologies* (`arXiv:2502.16723`, WG 2025 / *J. Comput. System Sci.* 2026), Lars Jaffke, Paloma T. de Lima, Wojciech Nadara, and Emmanuel Sam study the dual parameterization **Dual MinHLT** (testing whether a graph admits a DFS tree that saves at least $k$ levels relative to a Hamiltonian path of vertex-height $n$).

The authors resolve structural and algorithmic properties on restricted graph classes and obtain $\mathrm{XP}$ algorithms, while leaving open the parameterized complexity of Dual MinHLT on general graphs and explicitly formulating **Conjecture 2** (`arXiv:2502.16723`): that Dual MinHLT is $\mathrm{W}[1]$-hard (hence not in $\mathrm{FPT}$ unless $\mathrm{FPT} = \mathrm{W}[1]$). Notice that **Conjecture 1** of the same paper separately asks whether Dual MinHLT is polynomial-time solvable already at fixed $k = 2$. Resolving whether `DualMinHLTParameterizedComplexity` holds (i.e., proving `DualMinHLT ∈ FPT` or refuting it unconditionally / under standard assumptions) directly settles the general parameterized complexity question.

From the abstract of arXiv:2502.16723: "The fastest known algorithm, which is due to Reidl, Rossmanith, Sánchez Villaamil, and Sikdar [ICALP 2014], runs in $2^{\mathcal{O}(k^2)}\cdot n$ time and it is a big open problem whether the dependency on $k$ can be improved to $2^{o(k^2)}\cdot n^{\mathcal{O}(1)}$."

## Lean statement

Formalized in [`TC1110.lean`](../../Boundless/Problems/Curated/TC1110.lean) as [`DriveCurated.Batch213.TC1110.DualMinHLTParameterizedComplexity`](../../Boundless/Problems/Curated/TC1110.lean). The file reuses the exact `DFSTree`, `isLineal`, `heightLe`, and `hasDualMinHLT inst` definitions (`rootDepth = 1`, target vertex-depth $\le n - k$) while fixing the finite-workspace defect by using an unbounded two-way tape deterministic Turing machine (`Tape`, `Table q`, `runTM`) and requiring `f : ℕ → ℕ` itself to be Turing-computable (`IsComputableNatFun f`), with running time at most `f inst.k * (inst.n + 1) ^ c` steps on the polynomial-length prefix-free encoding `encodeDualMinHLT inst`. Sanity theorems `path3Inst_valid`, `path3Inst_hasDualMinHLT`, `k3Inst_valid`, and `k3Inst_not_hasDualMinHLT` verify the semantics on $n = 3, k = 1$ ($P_3$ is a YES-instance of height $2 = 3 - 1$, while $K_3$ is a NO-instance).

## Sources

- [On the Parameterized Complexity of Lineal Topologies (Jaffke, de Lima, Nadara, and Sam, 2025/2026)](https://arxiv.org/abs/2502.16723)

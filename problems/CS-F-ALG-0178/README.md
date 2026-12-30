# Parameterized Complexity of Dual Minimum Height Lineal Topology (Dual MinHLT) on General Graphs

## Question

A *lineal topology* (or *DFS tree*) of a graph $G$ is a rooted spanning tree $T$ of $G$ such that every edge of $G$ connects an ancestor and a descendant in $T$. Measuring height by the maximum number of vertices on a root-to-leaf path (so the root has depth $1$), the **Dual Minimum Height Lineal Topology** (**Dual MinHLT**) problem asks, given a simple graph $G$ on $n \ge 2$ vertices and an integer $1 \le k < n$, whether $G$ admits a lineal topology of height at most $n - k$.

Parameterized by $k$, is **Dual MinHLT** in $\mathrm{FPT}$? Equivalently, is there a deterministic Turing machine deciding valid instances $(n, k, G)$ in time at most $f(k) \cdot (n + 1)^c$ for some computable function $f : \mathbb{N} \to \mathbb{N}$ and constant $c \in \mathbb{N}$?

## Known

In *A Parameterized Complexity Analysis of Bounded Height Depth-first Search Trees* (`arXiv:2502.16723`, February 23, 2025), Lars Jaffke, Paloma T. de Lima, Wojciech Nadara, and Emmanuel Sam give a $2^{\mathcal{O}(k \log k)} \cdot n$ FPT algorithm for the natural parameterization Minimum Height Lineal Topology (MinHLT, height at most $k$), resolving Golovach's Dagstuhl 2023 open problem. For the dual parameterization **Dual MinHLT** (height at most $n - k$, parameterized by $k$), they prove:

- `DualMinHLT` is **FPT on chordal graphs** parameterized by $k$ (while `MinHLT` remains NP-complete on chordal graphs);
- `DualMinHLT` (along with `MinLLT` and `MaxLLT`) is **FPT parameterized by $k$ plus treewidth** (Section 6, Corollary 6.3);
- For fixed $k = 1$, `DualMinHLT` is linear-time solvable via Chartrand and Kronk's characterization of randomly traceable graphs ($K_m$, $C_m$, and $K_{m,m}$).

On general graphs, however, the authors leave the parameterized complexity of `DualMinHLT` open. From the abstract of `arXiv:2502.16723`: "The parameterized complexity of Dual MinHLT on general graphs is wide open." In Section 7 (Conclusion), they write: "One of the most interesting open problems in this area is the question of the parameterized complexity of DualMinHLT, or even the complexity of DualMinHLT for fixed $k$." They further state in Section 7: "Conjecture 1. The problem of determining whether an $n$-vertex graph has a DFS-tree of height at most $n-2$ is solvable in polynomial time." and "Conjecture 2. DualMinHLT is $W[1]$-hard." Resolving whether `DualMinHLTParameterizedComplexity` holds directly settles whether `DualMinHLT` is in $\mathrm{FPT}$ on general graphs.

## Lean statement

Formalized in [`Statement.lean`](./Statement.lean) as [`DriveCurated.Batch213.TC1110.DualMinHLTParameterizedComplexity`](./Statement.lean). The file defines `DFSTree`, `isLineal`, `heightLe`, and `hasDualMinHLT inst` (`rootDepth = 1`, target vertex-depth $\le n - k$) over an unbounded two-way tape deterministic Turing machine (`Tape`, `Table q`, `runTM`) requiring `f : ℕ → ℕ` itself to be Turing-computable (`IsComputableNatFun f`), with running time at most `f inst.k * (inst.n + 1) ^ c` steps on the prefix-free encoding `encodeDualMinHLT inst`. Sanity theorems `path3Inst_valid`, `path3Inst_hasDualMinHLT`, `k3Inst_valid`, and `k3Inst_not_hasDualMinHLT` verify the semantics on $n = 3, k = 1$ ($P_3$ is a YES-instance of height $2 = 3 - 1$, while $K_3$ is a NO-instance).

## Sources

- [A Parameterized Complexity Analysis of Bounded Height Depth-first Search Trees (Jaffke, de Lima, Nadara, and Sam, arXiv:2502.16723, Feb 2025)](https://arxiv.org/abs/2502.16723)

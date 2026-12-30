# Tight Amortized Complexity Bounds for Rank-Biased Leftist Heaps

## Question

Consider standard **rank-biased leftist heaps** (`RBHeap`), binary min-heaps where every non-empty node $\mathrm{node}(r, s, k, L, R)$ maintains heap order ($k \le k_{\text{child}}$), right-biased rank $r = \mathrm{rank}(R) + 1$ with $\mathrm{rank}(\emptyset) = 0$ and the leftist invariant $\mathrm{rank}(R) \le \mathrm{rank}(L)$, and merges (`meld`) two heaps by comparing root keys recursively along right spines and swapping children via $\mathrm{mkRBH}(k, L, U)$ whenever $\mathrm{rank}(L) \le \mathrm{rank}(U)$. Defining $\mathrm{delmin}(\mathrm{node}(\_, \_, \_, L, R)) = \mathrm{meld}(L, R)$, let $\mathrm{meldCost}(x, y)$ and $\mathrm{delminCost}(x)$ count the exact number of key comparisons performed.

Does there exist a potential function $\Phi : \mathrm{RBHeap} \to \mathbb{R}_{\ge 0}$ (with $\Phi(\emptyset) = 0$) and constants $0 < c < 2$ and $d > 0$ such that for all valid rank-biased leftist heaps $x, y$,
$$\mathrm{delminCost}(x) + \Phi(\mathrm{delmin}(x)) - \Phi(x) \le c \log_2(|x| + 1)$$
and simultaneously
$$\mathrm{meldCost}(x, y) + \Phi(\mathrm{meld}(x, y)) - \Phi(x) - \Phi(y) \le d \log_2(|x| + |y| + 1)?$$

## Known

Rank-biased leftist heaps were introduced by Berry Schoenmakers in *Amortized Analysis of Leftist Heaps* (`arXiv:2411.11051`, *Principles of Verification: Cycling the Probabilistic Landscape, Part I*, LNCS 15260, Springer 2024, pp. 73–84; DOI `10.1007/978-3-031-75783-9_3`), modifying Crane and Knuth's leftist heaps by comparing tree ranks (or biased sizes/weights) and swapping at equal rank. Using an exact potential analysis, Schoenmakers established an amortized comparison bound of $2 \log_2 n$ for `delmin` together with $O(\log n)$ amortized cost for `meld`, while leaving open in Section 5 whether the leading constant $2$ on `delmin` can be tightened strictly below $2$ without sacrificing $O(\log n)$ amortized `meld`. The problem remains explicitly listed as open in Walch, Moser, Schoenmakers, and Zuleger (*CAV 2026*, `arXiv:2605.12091`, Section 8, p. 20).

From the abstract of arXiv:2411.11051: "For rank-biased leftist heaps, we obtain the same amortized lower bounds as for skew heaps, but whether these bounds are tight is left as an open problem."

## Lean statement

Formalized in [`Statement.lean`](./Statement.lean) as [`DriveCurated.Batch215.TC1118.RankBiasedLeftistTightDelmin`](./Statement.lean). Defines inductive `RBHeap` (`empty | node (rank size key : ℕ) left right`), the rank-biased leftist and min-heap invariants `isValidRBH` (requiring `rank = right.rank + 1`, `size = left.size + right.size + 1`, `right.rank ≤ left.rank`, and heap order), the exact comparison-counting `meldWithCost` (counting node-node comparisons only, using pure structural recursion via `meldGo`), and `delminResult`/`delminCost`. The statement asserts the existence of a non-negative potential `Φ : RBHeap → ℝ` (`Φ .empty = 0`) and real constants `0 < c < 2` and `0 < d` witnessing both logarithmic amortized inequalities simultaneously for all valid heaps `x, y`. Sanity theorems verify `single3_valid`, `single5_valid`, `twoNode35_valid`, `single3_rank`, `twoNode35_rank`, `meld_single3_single5_cost`, `delmin_twoNode35_eq`, and `delmin_twoNode35_cost`.

## Sources

- [Amortized Analysis of Leftist Heaps (Schoenmakers, 2024)](https://arxiv.org/abs/2411.11051)
- [Walch, Moser, Schoenmakers, and Zuleger (CAV 2026)](https://arxiv.org/abs/2605.12091)

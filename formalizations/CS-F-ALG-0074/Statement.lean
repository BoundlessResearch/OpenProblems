import Mathlib.Data.Nat.Log

/-!
# Open Problem CS-F-ALG-0074: The 3SUM-Indexing Conjecture

## Problem Statement
In 3SUM-Indexing, a static preprocessing phase receives `n` integers
`a_0, ..., a_{n-1} in [0, n^3)` and constructs a data structure of `S` memory cells, each
storing a `w`-bit word (`w = O(log n)`). In the online query phase, given a target integer
`y in [0, 2 * n^3)`, an adaptive query algorithm makes at most `T` cell probes to the data
structure and outputs a pair `(i, j)` with `a_i + a_j = y` if one exists (or `none` if no
such pair exists).

The weak 3SUM-Indexing conjecture (Goldstein, Kopelowitz, Lewenstein, and Porat, WADS 2017;
Golovnev, Guo, Horel, Park, and Vaikuntanathan, STOC 2020, Open Question 2; Dinur and
Golovnev, arXiv:2512.04258, Conjecture 1.1) asks whether every static cell-probe data
structure for 3SUM-Indexing with word size `w = O(log n)` and polylogarithmic probe count
`T = O((log n)^d)` requires near-quadratic space `S = Omega_tilde(n^2)` (equivalently,
for every integer `k >= 1`, `S >= n^{2 - 1/k}`, i.e., `n^(2*k - 1) <= S^k`, for all
sufficiently large `n`).

## References
- Isaac Goldstein, Tsvi Kopelowitz, Moshe Lewenstein, and Ely Porat,
  *Conditional Lower Bounds for Space/Time Tradeoffs*,
  WADS 2017, LNCS 10389, pp. 421-436.
- Alexander Golovnev, Siyao Guo, Thibaut Horel, Sunoo Park, and Vinod Vaikuntanathan,
  *Data Structures Meet Cryptography: 3SUM with Preprocessing*,
  STOC 2020, arXiv:1907.08355.
- Itai Dinur and Alexander Golovnev,
  *Improved Time-Space Tradeoffs for 3SUM-Indexing*,
  arXiv:2512.04258 (December 2025, revised April 2026; Conjecture 1.1).
- Itai Dinur, Alexander Golovnev, Chao Yan, and Yiding Zhu,
  *Function Inversion Reporting*,
  arXiv:2611.13294 (November 2026).
-/

namespace Boundless.Curated.CS_F_ALG_0074

/-! ### Adaptive Cell-Probe Data Structure Model for 3SUM-Indexing -/

/-- An adaptive cell-probe decision tree querying a table of `S` cells, each holding a
`w`-bit word (`Fin (2 ^ w)`), and returning either a pair of indices `(i, j) : Fin n × Fin n`
or `none`. -/
inductive ProbeTree (n S w : ℕ) where
  | answer (res : Option (Fin n × Fin n))
  | probe (cell : Fin S) (next : Fin (2 ^ w) → ProbeTree n S w)

/-- Predicate stating that every root-to-leaf path of the probe tree makes at most `T`
cell probes. -/
def ProbeTree.depthLe {n S w : ℕ} : ℕ → ProbeTree n S w → Prop
  | _, ProbeTree.answer _ => True
  | 0, ProbeTree.probe _ _ => False
  | T + 1, ProbeTree.probe _ next =>
      ∀ val : Fin (2 ^ w), ProbeTree.depthLe T (next val)

/-- Evaluates an adaptive probe tree against a preprocessed memory table `table`. -/
def ProbeTree.eval {n S w : ℕ} (table : Fin S → Fin (2 ^ w)) :
    ProbeTree n S w → Option (Fin n × Fin n)
  | ProbeTree.answer res => res
  | ProbeTree.probe cell next => ProbeTree.eval table (next (table cell))

/-- Existence of a deterministic static cell-probe scheme for 3SUM-Indexing on `n` integers
in `[0, n^3)` using `S` memory cells of `w` bits each and at most `T` adaptive probes per
query `y ∈ [0, 2 * n^3)`. -/
def has3SUMIndexingScheme (n S T w : ℕ) : Prop :=
  ∃ (prep : (Fin n → Fin (n ^ 3)) → (Fin S → Fin (2 ^ w)))
    (query : Fin (2 * n ^ 3) → ProbeTree n S w),
    (∀ y : Fin (2 * n ^ 3), (query y).depthLe T) ∧
    (∀ (a : Fin n → Fin (n ^ 3)) (y : Fin (2 * n ^ 3)),
      match (query y).eval (prep a) with
      | some (i, j) => (a i).val + (a j).val = y.val
      | none => ∀ i j : Fin n, (a i).val + (a j).val ≠ y.val)

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-ALG-0074 (Weak 3SUM-Indexing Conjecture, Dinur–Golovnev Conj. 1.1)**:
For every word-size constant `cW`, polylogarithmic query-probe parameters `cT, dT`, and
every precision integer `k ≥ 1` (corresponding to `ε = 1 / k`), there exists a threshold
`N₀ ≥ 2` such that for all `n ≥ N₀`, every valid static cell-probe 3SUM-Indexing scheme
with `1 ≤ S` cells, word size `w ≤ cW * (Nat.log 2 n + 1)`, and at most
`T ≤ cT * (Nat.log 2 n + 1) ^ dT` adaptive probes must satisfy `n ^ (2 * k - 1) ≤ S ^ k`
(equivalently `S ≥ n ^ (2 - 1 / k)`). -/
def OpenProblem : Prop :=
  ∀ (cW cT dT k : ℕ),
    1 ≤ k →
    ∃ (N₀ : ℕ), 2 ≤ N₀ ∧
      ∀ (n S T w : ℕ),
        N₀ ≤ n →
        1 ≤ S →
        w ≤ cW * (Nat.log 2 n + 1) →
        T ≤ cT * (Nat.log 2 n + 1) ^ dT →
        has3SUMIndexingScheme n S T w →
        n ^ (2 * k - 1) ≤ S ^ k

end Boundless.Curated.CS_F_ALG_0074

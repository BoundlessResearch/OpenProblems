import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic

/-!
# TC1118: Tight Amortized Complexity Bounds for Rank-Biased Leftist Heaps

Primary source:
  Berry Schoenmakers,
  "Amortized Analysis of Leftist Heaps",
  Principles of Verification: Cycling the Probabilistic Landscape, Part I, LNCS 15260,
  Springer 2024, pp. 73–84 (DOI 10.1007/978-3-031-75783-9_3; arXiv:2411.11051 [cs.DS]), Section 5.
  URL: https://arxiv.org/abs/2411.11051
  Confirmed open in Walch, Moser, Schoenmakers, and Zuleger (CAV 2026, arXiv:2605.12091, Sec. 8).

Formalization notes:
  - `RBHeap` stores `rank`, `size`, and `key : ℕ` at each internal node, with `rank .empty = 0` and
    `node` rank equal to `right.rank + 1` (so a singleton has `rank = 1`, `size = 1`).
  - `isValidRBH` enforces exact `rank`, exact `size`, the leftist invariant `right.rank ≤ left.rank`,
    and min-heap ordering (`key ≤ child.key` at both children).
  - `mkRBH` preserves the leftist property by swapping whenever `left.rank ≤ right.rank` (i.e.,
    keeping `(l, r)` iff `r.rank < l.rank`, matching Schoenmakers Fig. 1).
  - `meldWithCost` uses pure structural recursion (`meldGo` on right child, `meldWithCost` on
    right child of first argument) and counts exact key comparisons (`+ 1` per node-node check).
  - `RankBiasedLeftistTightDelmin` asks for a potential `Φ : RBHeap → ℝ` (`Φ .empty = 0`,
    `0 ≤ Φ t` on valid heaps) giving `delmin` amortized cost `≤ c * logb 2 (size x + 1)` with
    `0 < c < 2` while simultaneously keeping `meld` amortized cost `≤ d * logb 2 (size x + size y + 1)`.
-/

namespace DriveCurated.Batch215.TC1118

/-! ### Rank-Biased Leftist Heaps and Exact Comparison Counting -/

/-- Binary min-heap node storing right-spine rank, total subtree size, and key. -/
inductive RBHeap where
  | empty
  | node (rank size key : ℕ) (left right : RBHeap)
  deriving DecidableEq, Repr

/-- Stored rank (`0` for empty, `right.rank + 1` for valid nodes). -/
def RBHeap.rank : RBHeap → ℕ
  | .empty => 0
  | .node rk _ _ _ _ => rk

/-- Stored node count (`0` for empty, `left.size + right.size + 1` for valid nodes). -/
def RBHeap.size : RBHeap → ℕ
  | .empty => 0
  | .node _ sz _ _ _ => sz

/-- Min-heap root condition `k ≤ child.key`. -/
def RBHeap.minLeRoot (k : ℕ) : RBHeap → Prop
  | .empty => True
  | .node _ _ k' _ _ => k ≤ k'

/-- Validity predicate enforcing right-spine rank, exact size, leftist rank bias, and min-heap
order. -/
def isValidRBH : RBHeap → Prop
  | .empty => True
  | .node rk sz k l r =>
      rk = r.rank + 1 ∧
      sz = l.size + r.size + 1 ∧
      r.rank ≤ l.rank ∧
      l.minLeRoot k ∧
      r.minLeRoot k ∧
      isValidRBH l ∧
      isValidRBH r

/-- Rank-biased node constructor: keeps `(l, r)` iff `r.rank < l.rank`, swapping on equality. -/
def mkRBH (k : ℕ) (l r : RBHeap) : RBHeap :=
  if r.rank < l.rank then
    .node (r.rank + 1) (l.size + r.size + 1) k l r
  else
    .node (l.rank + 1) (l.size + r.size + 1) k r l

private def meldGo (t1 : RBHeap) (k1 : ℕ) (l1 : RBHeap) (meldR1 : RBHeap → RBHeap × ℕ) :
    RBHeap → RBHeap × ℕ
  | .empty => (t1, 0)
  | .node rk2 sz2 k2 l2 r2 =>
      if k1 ≤ k2 then
        let (u, c) := meldR1 (.node rk2 sz2 k2 l2 r2)
        (mkRBH k1 l1 u, c + 1)
      else
        let (u, c) := meldGo t1 k1 l1 meldR1 r2
        (mkRBH k2 l2 u, c + 1)

/-- Functional `meld` returning `(result, comparisonCount)` by pure structural recursion. -/
def meldWithCost : RBHeap → RBHeap → RBHeap × ℕ
  | .empty, t => (t, 0)
  | t1@(.node _ _ k1 l1 r1), t2 =>
      meldGo t1 k1 l1 (fun x => meldWithCost r1 x) t2

/-- Resulting heap of `meld`. -/
def meld (x y : RBHeap) : RBHeap :=
  (meldWithCost x y).1

/-- Number of key comparisons performed by `meld x y`. -/
def meldCost (x y : RBHeap) : ℕ :=
  (meldWithCost x y).2

/-- Resulting heap after `delmin x` (`meld left right`, or `empty`). -/
def delminResult : RBHeap → RBHeap
  | .empty => .empty
  | .node _ _ _ l r => meld l r

/-- Number of key comparisons performed by `delmin x`. -/
def delminCost : RBHeap → ℕ
  | .empty => 0
  | .node _ _ _ l r => meldCost l r

/-! ### Formal Open Problem Statement -/

/-- `RankBiasedLeftistTightDelmin` holds if there exist a non-negative potential `Φ : RBHeap → ℝ`
(`Φ .empty = 0`) and real constants `0 < c < 2` and `0 < d` witnessing both the tightened
`c * log₂(|x| + 1)` amortized `delmin` bound and an `O(log₂(|x| + |y| + 1))` amortized `meld`
bound across all valid rank-biased leftist heaps `x, y`. -/
def RankBiasedLeftistTightDelmin : Prop :=
  ∃ (Φ : RBHeap → ℝ) (c d : ℝ),
    Φ .empty = 0 ∧
    (∀ t : RBHeap, isValidRBH t → 0 ≤ Φ t) ∧
    0 < c ∧ c < 2 ∧ 0 < d ∧
    ∀ x y : RBHeap, isValidRBH x → isValidRBH y →
      (delminCost x : ℝ) + Φ (delminResult x) - Φ x ≤ c * Real.logb 2 ((x.size : ℝ) + 1) ∧
      (meldCost x y : ℝ) + Φ (meld x y) - Φ x - Φ y ≤
        d * Real.logb 2 ((x.size : ℝ) + (y.size : ℝ) + 1)

/-! ### Sanity Checks -/

/-- Valid singleton rank-biased leftist heap with key `3`. -/
def single3 : RBHeap :=
  .node 1 1 3 .empty .empty

/-- Valid singleton rank-biased leftist heap with key `5`. -/
def single5 : RBHeap :=
  .node 1 1 5 .empty .empty

/-- Result of melding `single3` and `single5`. -/
def twoNode35 : RBHeap :=
  meld single3 single5

theorem single3_valid : isValidRBH single3 := by
  refine ⟨rfl, rfl, Nat.zero_le 0, trivial, trivial, trivial, trivial⟩

theorem single5_valid : isValidRBH single5 := by
  refine ⟨rfl, rfl, Nat.zero_le 0, trivial, trivial, trivial, trivial⟩

theorem single3_rank : single3.rank = 1 :=
  rfl

theorem twoNode35_eq : twoNode35 = RBHeap.node 1 2 3 single5 .empty :=
  rfl

theorem twoNode35_rank : twoNode35.rank = 1 :=
  rfl

theorem twoNode35_valid : isValidRBH twoNode35 := by
  rw [twoNode35_eq]
  refine ⟨rfl, rfl, Nat.zero_le 1, (by dsimp [RBHeap.minLeRoot, single5]; decide),
    trivial, single5_valid, trivial⟩

theorem meld_single3_single5_cost : meldCost single3 single5 = 1 :=
  rfl

theorem delmin_twoNode35_eq : delminResult twoNode35 = single5 :=
  rfl

theorem delmin_twoNode35_cost : delminCost twoNode35 = 0 :=
  rfl

end DriveCurated.Batch215.TC1118

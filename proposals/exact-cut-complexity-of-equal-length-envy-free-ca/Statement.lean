import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Set.Basic

/-!
# TC1093: Exact Cut Complexity of Equal-Length Envy-Free Cake Cutting

Primary sources:
  1. Yasushi Kawase and Mohammad Azharuddin Sanpui,
     "Exact Cut Complexity of Equal-Length Proportional Cake Cutting",
     51st International Symposium on Mathematical Foundations of Computer Science (MFCS 2026),
     LIPIcs Vol. 386, pp. 34:1–34:16 (August 21, 2026).
     URL: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.34
  2. Yasushi Kawase, Bodhayan Roy, and Mohammad Azharuddin Sanpui,
     "Exact Cut Complexity of Equal-Length Proportional Cake Cutting",
     arXiv:2610.19733v1 [cs.MA] (October 14, 2026).
     URL: https://arxiv.org/abs/2610.19733

Verbatim open quote (LIPIcs.MFCS.2026.34):
  "Using the same constrained necklace-splitting theorem, we also show that 2n-2 cuts suffice
  for equal-length envy-freeness when n is a prime power. For all n, we give an O(n^1.525)
  upper bound via a peeling argument based on the Stromquist-Woodall exact-share theorem.
  The exact all-n envy-free cut complexity remains open."

Formalization notes:
  - Continuous cake `[0, 1] ⊂ ℝ` with `n ≥ 1` agents whose valuations are atomless probability
    measures `μ i` supported on `Set.Icc (0 : ℝ) 1`.
  - `IsValidCutList cuts` requires `cuts : List ℝ` to be strictly increasing inside `(0, 1)`.
  - `cakePiece cuts j` partitions `[0, 1]` into `cuts.length + 1` intervals (`Set.Ico` for the
    first `cuts.length` pieces and `Set.Icc` for the rightmost piece), with Lebesgue lengths
    `pieceLen cuts j`.
  - `EqualLengthEnvyFreeCakeCutBound` asks whether `2 * n - 2` cuts always suffice for an
    equal-length (`agentLength = 1 / n`) envy-free allocation for every `n ≥ 1` (established for
    prime-power `n` in MFCS 2026; open for general composite `n`, starting at `n = 6`).
  - Sanity theorems `isValidCutList_nil`, `pieceLen_nil`, `cakePiece_nil_zero`, and
    `equalLengthEF_one` verify well-typedness and the `n = 1` base case.
-/

namespace DriveCurated.Batch209.TC1093

/-- A valid sequence of interior cuts in `(0, 1)` is strictly increasing and lies strictly
inside `(0, 1)`. -/
def IsValidCutList (cuts : List ℝ) : Prop :=
  cuts.IsChain (· < ·) ∧ ∀ x ∈ cuts, (0 : ℝ) < x ∧ x < 1

/-- Ordered list of partition endpoints `[0, c₁, ..., cₖ, 1]` induced by `cuts`. -/
def endpoints (cuts : List ℝ) : List ℝ :=
  (0 : ℝ) :: (cuts ++ [1])

/-- The `j`-th contiguous cake piece induced by `cuts` on `[0, 1]`: half-open `[p_j, p_{j+1})`
for `j < cuts.length`, and closed `[p_k, 1]` for the rightmost piece. -/
def cakePiece (cuts : List ℝ) (j : Fin (cuts.length + 1)) : Set ℝ :=
  if j.val < cuts.length then
    Set.Ico ((endpoints cuts).getD j.val 0) ((endpoints cuts).getD (j.val + 1) 1)
  else
    Set.Icc ((endpoints cuts).getD j.val 0) 1

/-- Geometric length of the `j`-th cake piece induced by `cuts`. -/
def pieceLen (cuts : List ℝ) (j : Fin (cuts.length + 1)) : ℝ :=
  (endpoints cuts).getD (j.val + 1) 1 - (endpoints cuts).getD j.val 0

/-- Union of cake pieces assigned to agent `i` under piece-ownership map `owner`. -/
def agentBundle {n : ℕ} (cuts : List ℝ) (owner : Fin (cuts.length + 1) → Fin n)
    (i : Fin n) : Set ℝ :=
  ⋃ j ∈ (Finset.univ.filter (fun j => owner j = i)), cakePiece cuts j

/-- Total geometric length of all cake pieces assigned to agent `i`. -/
def agentLength {n : ℕ} (cuts : List ℝ) (owner : Fin (cuts.length + 1) → Fin n)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => owner j = i), pieceLen cuts j

/--
**Kawase–Sanpui Equal-Length Envy-Free Cut Complexity Bound** (`LIPIcs.MFCS.2026.34`):
For every `n ≥ 1` and any `n` atomless probability measures `μ i` supported on `[0, 1]`,
there exist at most `2 * n - 2` interior cuts in `(0, 1)` and a piece assignment `owner` such
that every agent receives total geometric length `1 / n` and no agent strictly prefers another
agent's bundle. (Proved when `n` is a prime power; open for general `n`, smallest case `n = 6`.)
-/
def EqualLengthEnvyFreeCakeCutBound : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (μ : Fin n → MeasureTheory.Measure ℝ),
      (∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) →
      (∀ i, MeasureTheory.NoAtoms (μ i)) →
      (∀ i, μ i (Set.Icc (0 : ℝ) 1) = 1) →
      ∃ (cuts : List ℝ) (owner : Fin (cuts.length + 1) → Fin n),
        IsValidCutList cuts ∧
        cuts.length ≤ 2 * n - 2 ∧
        (∀ i : Fin n, agentLength cuts owner i = 1 / (n : ℝ)) ∧
        ∀ i j : Fin n, μ i (agentBundle cuts owner j) ≤ μ i (agentBundle cuts owner i)

/-! ### Sanity Theorems -/

/-- Sanity check 1: the empty cut list is valid. -/
theorem isValidCutList_nil : IsValidCutList [] :=
  ⟨List.IsChain.nil, fun _ h => nomatch h⟩

/-- Sanity check 2: with zero cuts, the single piece has length `1`. -/
theorem pieceLen_nil (j : Fin (([] : List ℝ).length + 1)) : pieceLen [] j = 1 := by
  have hj : j = 0 := Fin.ext (by simp)
  subst hj
  change ([0, 1] : List ℝ).getD (0 + 1) 1 - ([0, 1] : List ℝ).getD 0 0 = 1
  rw [List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_zero, sub_zero]

/-- Sanity check 3: with zero cuts, the unique cake piece is `[0, 1]`. -/
theorem cakePiece_nil_zero : cakePiece [] 0 = Set.Icc (0 : ℝ) 1 := by
  change
    (if (0 : ℕ) < 0 then
      Set.Ico ((endpoints []).getD 0 0) ((endpoints []).getD (0 + 1) 1)
    else
      Set.Icc (([0, 1] : List ℝ).getD 0 0) 1) = Set.Icc (0 : ℝ) 1
  simp

/-- Sanity check 4: the `2n - 2` equal-length envy-free cut bound holds for `n = 1` with 0 cuts. -/
theorem equalLengthEF_one (μ : Fin 1 → MeasureTheory.Measure ℝ)
    (_hprob : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i))
    (_hno : ∀ i, MeasureTheory.NoAtoms (μ i))
    (_hunit : ∀ i, μ i (Set.Icc (0 : ℝ) 1) = 1) :
    ∃ (cuts : List ℝ) (owner : Fin (cuts.length + 1) → Fin 1),
      IsValidCutList cuts ∧
      cuts.length ≤ 2 * 1 - 2 ∧
      (∀ i : Fin 1, agentLength cuts owner i = 1 / (1 : ℝ)) ∧
      ∀ i j : Fin 1, μ i (agentBundle cuts owner j) ≤ μ i (agentBundle cuts owner i) := by
  refine ⟨[], fun _ => 0, isValidCutList_nil, by simp, ?_, ?_⟩
  · intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    dsimp [agentLength]
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Fin.sum_univ_one, pieceLen_nil, div_one]
  · intro i j
    have hji : j = i := Fin.ext (by omega)
    rw [hji]

end DriveCurated.Batch209.TC1093

/-!
# DB969: Zero-Rate Threshold of Binary Linear Unique-Neighbor Codes Is Strictly Below 1/2

Primary source:
  Nati Linial (Nathan Linial) and Edan Orzech,
  "Bounds on Unique-Neighbor Codes",
  arXiv:2203.10330v3 [cs.IT] (04 Apr 2025), Abstract, Conjecture 1.7 & Problem 8.1.
  URL: https://arxiv.org/abs/2203.10330

Verbatim open quote (arXiv:2203.10330v3, Abstract):
  "It is well known that δ_L = 1/2 and we conjecture that δ_U is strictly smaller than 1/2,
  i.e., the rate of linear codes with the unique-neighbor property is more strictly bounded.
  While the conjecture remains open, we prove here several results supporting it."

Formalization notes:
  - Adapted cleanly from Batch 226 `Domain5_DatabasesDMIR.lean` (verified faithful to Conjecture 1.7
    / Problem 8.1 of arXiv:2203.10330v3) as a standalone Lean 4 module without external dependencies.
  - Represents a binary `m × n` parity-check matrix `A : Fin m → Fin n → Bool`, the unique-neighbor
    property `HasUniqueNeighborProp A d` (every nonempty column subset `S` with `|S| < d` has a row
    of weight exactly 1), and the division-free strict threshold separation `δ_U ≤ 1/2 - 1/q < 1/2`.
  - Sanity theorem proves the `2 × 2` identity matrix satisfies `HasUniqueNeighborProp A 3`.
-/

namespace DriveCurated.Batch226.DB969

/-- A binary `m × n` parity-check matrix over `GF(2)` (represented as `Bool`). -/
abbrev BinMatrix (m n : Nat) := Fin m → Fin n → Bool

/-- Weight of row `i` restricted to a column subset `S : Fin n → Bool`. -/
def rowSubWeight {m n : Nat} (A : BinMatrix m n) (S : Fin n → Bool) (i : Fin m) : Nat :=
  ((List.finRange n).filter (fun j => S j && A i j)).length

/-- Number of columns in `S`. -/
def colCount {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun j => S j)).length

/-- A binary `m × n` parity-check matrix `A` has the unique-neighbor property with parameter `d`
    if every nonempty subset `S` of fewer than `d` columns has at least one row of weight 1. -/
def HasUniqueNeighborProp {m n : Nat} (A : BinMatrix m n) (d : Nat) : Prop :=
  ∀ S : Fin n → Bool,
    1 ≤ colCount S → colCount S < d →
    ∃ i : Fin m, rowSubWeight A S i = 1

/-- **DB969 (Linial & Orzech 2022/2025, Conjecture 1.7 / Problem 8.1)**:
    The zero-rate threshold `δ_U` of binary linear unique-neighbor codes satisfies `δ_U < 1/2`,
    equivalently there exists `q ≥ 3` (`ε = 1/q > 0`) such that for every rational rate
    `R = rNum / rDen ∈ (0, 1)`, for all sufficiently large `n`, no `m × n` binary matrix with
    `m / n ≤ 1 - R` has the unique-neighbor property at distance `d ≥ (1/2 - 1/q) * n`. -/
def UniqueNeighborThresholdBelowHalf : Prop :=
  ∃ q : Nat, q ≥ 3 ∧
    ∀ (rNum rDen : Nat), rNum ≥ 1 → rDen ≥ 1 → rNum < rDen →
      ∃ N0 : Nat, ∀ (n m d : Nat),
        n ≥ N0 →
        m * rDen ≤ (rDen - rNum) * n →
        2 * q * d ≥ (q - 2) * n →
        ¬ ∃ A : BinMatrix m n, HasUniqueNeighborProp A d

/-- Sanity theorem: the `2 × 2` identity matrix has the unique-neighbor property for `d = 3`. -/
theorem sanity_identity_2x2_unique_neighbor :
    ∃ A : BinMatrix 2 2, HasUniqueNeighborProp A 3 := by
  let A : BinMatrix 2 2 := fun i j => decide (i = j)
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have hfr : List.finRange 2 = [i0, i1] := rfl
  refine ⟨A, fun S hpos _ => ?_⟩
  by_cases h0 : S i0 = true
  · refine ⟨i0, ?_⟩
    rw [rowSubWeight, hfr]
    have hA00 : A i0 i0 = true := rfl
    have hA01 : A i0 i1 = false := rfl
    simp [h0, hA00, hA01]
  · have h0f : S i0 = false := Bool.eq_false_iff.mpr h0
    by_cases h1 : S i1 = true
    · refine ⟨i1, ?_⟩
      rw [rowSubWeight, hfr]
      have hA10 : A i1 i0 = false := rfl
      have hA11 : A i1 i1 = true := rfl
      simp [h0f, h1, hA10, hA11]
    · have h1f : S i1 = false := Bool.eq_false_iff.mpr h1
      exfalso
      have hcnt : colCount S = 0 := by
        rw [colCount, hfr]
        simp [h0f, h1f]
      omega

end DriveCurated.Batch226.DB969

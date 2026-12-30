/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# FM568: Restricted Sums of Two Squares, a Power of 3, and a Power of 5

Standalone Lean 4 formalization (zero imports) of Zhi-Wei Sun's Conjecture 4.1(i)
from *Restricted sums of four squares* (`arXiv:1701.05868v10`, *Int. J. Number Theory*
15(9):1863–1893, 2019): every integer `n > 1` can be written as
`a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d` with `a, b, c, d : Nat` (where `Nat` includes `0`).

Also tracked as OEIS A303656 and verified numerically up to `2 * 10 ^ 10`.
-/

namespace DriveCurated.Batch186.FM568

/-- A natural number `n` admits a Sun squares-power-3-power-5 representation if
`n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d` for nonnegative integers `a, b, c, d : Nat`. -/
def IsSunSquaresPow3Pow5 (n : Nat) : Prop :=
  ∃ a b c d : Nat, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

/-- **Sun's Conjecture 4.1(i) (FM568)**:
Every integer `n > 1` can be written as `a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d` with
nonnegative integers `a, b, c, d : Nat` (where `0 ∈ Nat`).

The lower bound `1 < n` is sharp since `3 ^ c ≥ 1` and `5 ^ d ≥ 1` force
`a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d ≥ 2`. -/
def SunSquaresPow3Pow5Conjecture : Prop :=
  ∀ n : Nat, 1 < n → ∃ a b c d : Nat, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

/-- Equivalence between `SunSquaresPow3Pow5Conjecture` and
`∀ n, 1 < n → IsSunSquaresPow3Pow5 n`. -/
theorem sunSquaresPow3Pow5Conjecture_iff :
    SunSquaresPow3Pow5Conjecture ↔ ∀ n : Nat, 1 < n → IsSunSquaresPow3Pow5 n :=
  Iff.rfl

/-- Every integer of the form `a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d` is at least `2`. -/
theorem sunRep_ge_two {n : Nat} (h : IsSunSquaresPow3Pow5 n) : 2 ≤ n := by
  rcases h with ⟨a, b, c, d, rfl⟩
  have h3 : 0 < 3 ^ c := Nat.pow_pos (Nat.succ_pos 2)
  have h5 : 0 < 5 ^ d := Nat.pow_pos (Nat.succ_pos 4)
  omega

/-- `0` has no representation of the form `a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d`. -/
theorem not_sunRep_zero : ¬ IsSunSquaresPow3Pow5 0 := by
  intro h
  have h2 := sunRep_ge_two h
  omega

/-- `1` has no representation of the form `a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d`. -/
theorem not_sunRep_one : ¬ IsSunSquaresPow3Pow5 1 := by
  intro h
  have h2 := sunRep_ge_two h
  omega

theorem sunRep_2 : IsSunSquaresPow3Pow5 2 := ⟨0, 0, 0, 0, rfl⟩
theorem sunRep_3 : IsSunSquaresPow3Pow5 3 := ⟨1, 0, 0, 0, rfl⟩
theorem sunRep_4 : IsSunSquaresPow3Pow5 4 := ⟨0, 0, 1, 0, rfl⟩
theorem sunRep_5 : IsSunSquaresPow3Pow5 5 := ⟨1, 0, 1, 0, rfl⟩
theorem sunRep_6 : IsSunSquaresPow3Pow5 6 := ⟨0, 0, 0, 1, rfl⟩
theorem sunRep_7 : IsSunSquaresPow3Pow5 7 := ⟨1, 0, 0, 1, rfl⟩
theorem sunRep_8 : IsSunSquaresPow3Pow5 8 := ⟨0, 0, 1, 1, rfl⟩
theorem sunRep_9 : IsSunSquaresPow3Pow5 9 := ⟨1, 0, 1, 1, rfl⟩
theorem sunRep_10 : IsSunSquaresPow3Pow5 10 := ⟨2, 0, 0, 1, rfl⟩
theorem sunRep_11 : IsSunSquaresPow3Pow5 11 := ⟨2, 1, 0, 1, rfl⟩
theorem sunRep_12 : IsSunSquaresPow3Pow5 12 := ⟨2, 0, 1, 1, rfl⟩

/-- Verified explicit representations for every integer `n` with `2 ≤ n ≤ 12`. -/
theorem sunRep_le_twelve : ∀ n : Nat, 1 < n → n ≤ 12 → IsSunSquaresPow3Pow5 n := by
  intro n h1 h12
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sunRep_2
  · exact sunRep_3
  · exact sunRep_4
  · exact sunRep_5
  · exact sunRep_6
  · exact sunRep_7
  · exact sunRep_8
  · exact sunRep_9
  · exact sunRep_10
  · exact sunRep_11
  · exact sunRep_12

end DriveCurated.Batch186.FM568

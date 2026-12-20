/-
Boundless Research — shared seeded extractor model (reconstructed to match
`Boundless.Problems.Reserve.MachineModel` and Vadhan, "Pseudorandomness", Section 6.3.4).

Used by `ExplicitExtractorOptimalOutput` (CS-C-CRYP-0262) and
`ExplicitExtractorOptimalSeed` (CS-C-CRYP-0263).
-/
import Boundless.Problems.Reserve.MachineModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.SeededExtractorModel

open Boundless.Problems.Reserve.MachineModel

/-- Seed length `d(n, k)` computed by the auxiliary function `F` on `(n, k)` encoded in unary. -/
def seedLen (F : List Bool → List Bool) (n k : ℕ) : ℕ :=
  (F (encodeNat n ++ encodeNat k)).length

/-- Input encoding for the extractor `E` on parameters `(n, k)`, source string `x`, and seed `s`. -/
def encodeExtInput (n k d : ℕ) (x : Fin n → Bool) (s : Fin d → Bool) : List Bool :=
  encodeNat n ++ encodeNat k ++ (List.finRange n).map x ++ (List.finRange d).map s

/-- First `m` output bits of `E` on `(n, k, x, s)` (zero-padded if `E` returns fewer than `m` bits). -/
def extEval (E : List Bool → List Bool) (n k d m : ℕ)
    (x : Fin n → Bool) (s : Fin d → Bool) : Fin m → Bool :=
  let out := E (encodeExtInput n k d x s)
  fun i => out.getD i.val false

/-- `E` is a `(k, ε)`-seeded extractor at input length `n`, seed length `d`, and output length `m`:
on every `(n, k, x, s)` it outputs exactly `m` bits, and for every flat source
`S ⊆ {0,1}^n` of min-entropy at least `k` (i.e., `2^k ≤ |S|`) and every distinguisher
`T ⊆ {0,1}^m`, the induced output distribution is within statistical distance `ε` of uniform. -/
def IsExtractorAt (E : List Bool → List Bool) (n k d m : ℕ) (ε : ℝ) : Prop :=
  (∀ (x : Fin n → Bool) (s : Fin d → Bool),
    (E (encodeExtInput n k d x s)).length = m) ∧
  ∀ (S : Finset (Fin n → Bool)), 2 ^ k ≤ S.card →
    ∀ (T : Finset (Fin m → Bool)),
      |(((S ×ˢ (Finset.univ : Finset (Fin d → Bool))).filter
          (fun p => extEval E n k d m p.1 p.2 ∈ T)).card : ℝ) /
        ((S.card : ℝ) * (2 : ℝ) ^ d) -
        ((T.card : ℝ) / (2 : ℝ) ^ m)| ≤ ε

end Boundless.Problems.Curated.SeededExtractorModel

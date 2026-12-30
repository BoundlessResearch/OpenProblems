import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators

/-!
# CS-F-OPT-0070: Does Seymour's dyadic conjecture hold for ideal binary clutters?

A clutter `𝒞` on a finite ground set `Fin n` is an antichain of nonempty subsets. It is
binary if the symmetric difference `S₁ ∆ S₂ ∆ S₃` of any three members contains a member,
and ideal if for every nonnegative integer weight vector `w : Fin n → Nat`, the covering LP
`min { w · x : x ≥ 0, ∑_{e ∈ S} x_e ≥ 1 ∀ S ∈ 𝒞 }` attains its optimum at a `0/1` integral
vector. The dual packing LP is
`max { ∑_{S ∈ 𝒞} y_S : y ≥ 0, ∑_{S ∈ 𝒞, e ∈ S} y_S ≤ w_e ∀ e }`.
Seymour's dyadic conjecture for ideal binary clutters asks whether, for every ideal binary
clutter `𝒞` and every `w : Fin n → Nat`, the dual packing LP admits an optimal solution `y`
whose coordinates `y_S` (`S ∈ 𝒞`) are all nonnegative dyadic rationals `a / 2^k`.

References:
- P. D. Seymour, "The matroids with the max-flow min-cut property",
  J. Combin. Theory Ser. B 23(2–3):189–222, 1977 (conjectured 1975).
- A. Alghasi, B. Guenin, and L. Tunçel, "The Local Dyadic Conjecture",
  IPCO 2026 (arXiv:2610.29197, October 2026).
-/

namespace Boundless.Curated.CS_F_OPT_0070

/-- A clutter on `Fin n`: a family of nonempty subsets forming an antichain under inclusion. -/
def IsClutter {n : Nat} (C : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ C, S.Nonempty) ∧
  (∀ S ∈ C, ∀ T ∈ C, S ⊆ T → S = T)

/-- A clutter `C` is binary if the symmetric difference of any three of its members contains
a member of `C`. -/
def IsBinaryClutter {n : Nat} (C : Finset (Finset (Fin n))) : Prop :=
  ∀ S1 ∈ C, ∀ S2 ∈ C, ∀ S3 ∈ C,
    ∃ T ∈ C, T ⊆ symmDiff (symmDiff S1 S2) S3

/-- Feasibility for the fractional covering LP `x ≥ 0`, `∑_{e ∈ S} x_e ≥ 1` for all `S ∈ C`. -/
def IsCoverFeasible {n : Nat} (C : Finset (Finset (Fin n))) (x : Fin n → ℝ) : Prop :=
  (∀ e : Fin n, 0 ≤ x e) ∧
  (∀ S ∈ C, (1 : ℝ) ≤ ∑ e ∈ S, x e)

/-- A clutter `C` is ideal if for every nonnegative integer weight vector `w : Fin n → Nat`,
the covering LP attains its minimum at an integral `0/1` cover `x0 : Fin n → Bool`. -/
def IsIdealClutter {n : Nat} (C : Finset (Finset (Fin n))) : Prop :=
  ∀ w : Fin n → Nat,
    ∃ x0 : Fin n → Bool,
      (∀ S ∈ C, ∃ e ∈ S, x0 e = true) ∧
      (∀ x : Fin n → ℝ, IsCoverFeasible C x →
        (∑ e : Fin n, if x0 e then (w e : ℝ) else 0) ≤ ∑ e : Fin n, (w e : ℝ) * x e)

/-- Feasibility for the dual packing LP `y ≥ 0`, `∑_{S ∈ C, e ∈ S} y_S ≤ w_e` for all `e`. -/
def IsPackingFeasible {n : Nat} (C : Finset (Finset (Fin n)))
    (w : Fin n → Nat) (y : Finset (Fin n) → ℝ) : Prop :=
  (∀ S ∈ C, 0 ≤ y S) ∧
  (∀ e : Fin n, (∑ S ∈ C.filter (fun S => e ∈ S), y S) ≤ (w e : ℝ))

/-- `y` is an optimal solution to the dual packing LP for `(C, w)`. -/
def IsOptimalPacking {n : Nat} (C : Finset (Finset (Fin n)))
    (w : Fin n → Nat) (y : Finset (Fin n) → ℝ) : Prop :=
  IsPackingFeasible C w y ∧
  ∀ y' : Finset (Fin n) → ℝ, IsPackingFeasible C w y' →
    (∑ S ∈ C, y' S) ≤ (∑ S ∈ C, y S)

/-- A real number is a nonnegative dyadic rational `a / 2^k` (`a, k : Nat`). -/
def IsDyadic (r : ℝ) : Prop :=
  ∃ a k : Nat, r = (a : ℝ) / ((2 : ℝ) ^ k)

/-- **CS-F-OPT-0070 (Seymour's dyadic conjecture for ideal binary clutters)**: For every
ideal binary clutter `C` on `Fin n` and every nonnegative integer weight vector `w`, does
the dual packing LP have an optimal solution `y` all of whose coordinates `y S` (`S ∈ C`)
are dyadic rationals? -/
def OpenProblem : Prop :=
  ∀ (n : Nat) (C : Finset (Finset (Fin n))),
    IsClutter C →
    IsBinaryClutter C →
    IsIdealClutter C →
    ∀ w : Fin n → Nat,
      ∃ y : Finset (Fin n) → ℝ,
        IsOptimalPacking C w y ∧ ∀ S ∈ C, IsDyadic (y S)

end Boundless.Curated.CS_F_OPT_0070

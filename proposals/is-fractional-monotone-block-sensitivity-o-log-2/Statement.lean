/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148db-TC853): is the
fractional monotone block sensitivity of a Boolean function `O(log² spar(f))`?

Source: Farzan Byramji, Vatsal Jha, Chandrima Kayal and Rajat Mittal, "Relations between monotone
complexity measures based on decision tree complexity", arXiv:2406.07859v2 (COCOON 2024), Open
Question 4.1: "Can we prove that for any Boolean function f : {0,1}^n → {0,1},
fmbs(f) = O(log(spar(f))²)?" Known: `mbs(f) = O(log² spar(f))` (Knop, Lovett, McGuire and Yuan)
and `fmbs(f) = O(mbs(f)²)`, hence `fmbs(f) = O(log⁴ spar(f))`.

What `Goal` states: there is a rational `C > 0` such that for all `n`, all `f : {0,1}^n → {0,1}`,
all inputs `x` and every feasible fractional weighting `w` of monotone sensitive blocks at `x`,
`∑_B w(B) ≤ C · (⌊log₂ spar(f)⌋ + 1)²`; i.e. `fmbs(f) ≤ C (log₂ spar(f) + 1)²`.

Modelling choices:
* `fmbs(f, x)` (Definition 7 of the source) is the fractional block sensitivity of the
  restriction `f_x` at `0`: the maximum of `∑_B w(B)` over weights `w ≥ 0` on nonempty sets `B`
  of zero-coordinates of `x` with `f(x ⊕ B) ≠ f(x)`, subject to `∑_{B ∋ i} w(B) ≤ 1` for every `i`.
  `fmbs(f)` is the maximum over `x`. The LP has rational data, so rational weights suffice.
* `spar(f)`: the number of nonempty `S` whose coefficient in the unique real multilinear
  polynomial of `f` is nonzero (as in the source; the constant term is not counted). The
  coefficients are computed by Möbius inversion.
* The `+ 1` in the bound is needed: `AND_n` has sparsity 1 and `fmbs = 1`, and constant
  functions have sparsity 0 and `fmbs = 0`. For `spar(f) ≥ 2` it changes only the constant.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.FractionalMonotoneBlockSensitivitySparsity

open Finset

/-- A Boolean function on `n` variables. -/
abbrev BoolFn (n : Nat) := (Fin n → Bool) → Bool

/-- Indicator vector of `T`. -/
def ind {n : Nat} (T : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ T)

/-- Coefficient of `∏_{i ∈ S} x_i` in the multilinear polynomial of `f` (Möbius inversion). -/
def coeff {n : Nat} (f : BoolFn n) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (if f (ind T) then 1 else 0)

/-- `spar(f)`: number of nonempty monomials with nonzero coefficient. -/
def spar {n : Nat} (f : BoolFn n) : Nat :=
  ((univ : Finset (Fin n)).powerset.filter (fun S => S.Nonempty ∧ coeff f S ≠ 0)).card

/-- `B` is a monotone sensitive block of `f` at `x`. -/
def MonoSensitive {n : Nat} (f : BoolFn n) (x : Fin n → Bool) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ (∀ i ∈ B, x i = false) ∧ f (fun i => x i || decide (i ∈ B)) ≠ f x

/-- A feasible solution of the fractional monotone block sensitivity LP at `x`. -/
def Feasible {n : Nat} (f : BoolFn n) (x : Fin n → Bool) (w : Finset (Fin n) → ℚ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ (∀ B, 0 < w B → MonoSensitive f x B) ∧
    ∀ i : Fin n, ∑ B ∈ (univ : Finset (Fin n)).powerset.filter (fun B => i ∈ B), w B ≤ 1

/-- Open Question 4.1: `fmbs(f) = O(log² spar(f))`. -/
def Goal : Prop :=
  ∃ C : ℚ, 0 < C ∧ ∀ (n : Nat) (f : BoolFn n) (x : Fin n → Bool) (w : Finset (Fin n) → ℚ),
    Feasible f x w →
      ∑ B ∈ (univ : Finset (Fin n)).powerset, w B ≤ C * ((Nat.log2 (spar f) + 1) ^ 2 : Nat)

end Boundless.Problems.Curated.FractionalMonotoneBlockSensitivitySparsity

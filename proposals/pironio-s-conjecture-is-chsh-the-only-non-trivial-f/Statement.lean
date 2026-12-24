/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B160fm-CG516): is the CHSH
inequality the only non-trivial facet of every bipartite Bell polytope with two measurements per
party in which at least one measurement is dichotomic?

Source: S. Pironio, "All CHSH polytopes", J. Phys. A 47, 424020 (2014), arXiv:1402.6914,
Conjecture 2: "All non-trivial facet inequalities of L[(2 v2), (w1 w2)] for any v2, w1, w2 >= 2 are
CHSH inequalities." The case v2 = 2 is the paper's Theorem 1; the author checked the conjecture with
polytope software for all 2 <= v2, w1, w2 <= 5.

What `Goal` states: for all `v₂ w₁ w₂ ≥ 2`, in the scenario where Alice's measurement 0 has 2 outcomes
and her measurement 1 has `v₂` outcomes, and Bob's measurements have `w₁` and `w₂` outcomes, every
no-signalling behaviour `P(a b | x y)` that satisfies every CHSH inequality lies in the local polytope
(the convex hull of the deterministic behaviours).

Modelling choices:
* "Every non-trivial facet is a CHSH inequality" is stated in the equivalent H-description form
  `NS ∩ {all CHSH inequalities} ⊆ L`. The local polytope `L` is full-dimensional inside the affine
  space cut out by normalisation and no-signalling, its trivial facets are the positivity
  inequalities, and every CHSH inequality is valid on `L`; so `L` equals this intersection exactly
  when all of its non-trivial facets are CHSH inequalities. The reverse inclusion `L ⊆ NS ∩ CHSH`
  is the easy, known direction and is not part of `Goal`.
* With two settings per party, the CHSH inequalities of the scenario (all relabelings and liftings
  of CHSH to more outcomes, Pironio Sec. 1) are obtained by grouping the outcomes of each
  measurement into two classes (`g x : outcome → Bool`, `h y : outcome → Bool`), forming the
  resulting ±1 correlators `E(x,y)`, and requiring `∑_{x,y} s(x,y) E(x,y) ≤ 2` where the sign
  pattern `s` has exactly one `-1` (at any of the four setting pairs). Groupings that put all
  outcomes in one class give inequalities implied by no-signalling, so allowing them is harmless.
* Behaviours are real vectors indexed by settings and outcomes; the local polytope is Mathlib's
  `convexHull ℝ` of the deterministic behaviours `P(a b | x y) = [a = α x] [b = β y]`.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.CHSHUniqueFacetTwoSettings

open Finset

/-- Number of outcomes of Alice's measurement `x`: measurement `0` is dichotomic, measurement `1`
has `v₂` outcomes. -/
def aliceOutcomes (v₂ : ℕ) (x : Fin 2) : ℕ := if x = 0 then 2 else v₂

/-- Number of outcomes of Bob's measurement `y`. -/
def bobOutcomes (w₁ w₂ : ℕ) (y : Fin 2) : ℕ := if y = 0 then w₁ else w₂

/-- A behaviour of the scenario `[(2 v₂), (w₁ w₂)]`: a real number `P x y a b` for every pair of
settings `x, y` and outcomes `a, b`, read as the probability `P(a b | x y)`. -/
abbrev Behaviour (v₂ w₁ w₂ : ℕ) : Type :=
  (x : Fin 2) → (y : Fin 2) → Fin (aliceOutcomes v₂ x) → Fin (bobOutcomes w₁ w₂ y) → ℝ

/-- The deterministic behaviour in which Alice answers `α x` to setting `x` and Bob answers `β y`
to setting `y`. -/
noncomputable def deterministic {v₂ w₁ w₂ : ℕ} (α : (x : Fin 2) → Fin (aliceOutcomes v₂ x))
    (β : (y : Fin 2) → Fin (bobOutcomes w₁ w₂ y)) : Behaviour v₂ w₁ w₂ :=
  fun x y a b => if a = α x ∧ b = β y then 1 else 0

/-- The local (Bell) polytope `L[(2 v₂), (w₁ w₂)]`: the convex hull of the deterministic
behaviours. -/
noncomputable def localPolytope (v₂ w₁ w₂ : ℕ) : Set (Behaviour v₂ w₁ w₂) :=
  convexHull ℝ (Set.range fun p : ((x : Fin 2) → Fin (aliceOutcomes v₂ x)) ×
      ((y : Fin 2) → Fin (bobOutcomes w₁ w₂ y)) => deterministic p.1 p.2)

/-- No-signalling behaviours: non-negative, normalised for each pair of settings, and with
marginals of each party independent of the other party's setting. -/
def IsNoSignalling {v₂ w₁ w₂ : ℕ} (P : Behaviour v₂ w₁ w₂) : Prop :=
  (∀ x y a b, 0 ≤ P x y a b) ∧
  (∀ x y, ∑ a, ∑ b, P x y a b = 1) ∧
  (∀ x a, ∑ b, P x 0 a b = ∑ b, P x 1 a b) ∧
  (∀ y b, ∑ a, P 0 y a b = ∑ a, P 1 y a b)

/-- `±1` value of a two-class grouping. -/
def sgn (c : Bool) : ℝ := if c then -1 else 1

/-- The correlator `E(x, y)` of `P` after grouping Alice's outcomes by `g x` and Bob's by `h y`
into two classes valued `±1`. -/
def correlator {v₂ w₁ w₂ : ℕ} (g : (x : Fin 2) → Fin (aliceOutcomes v₂ x) → Bool)
    (h : (y : Fin 2) → Fin (bobOutcomes w₁ w₂ y) → Bool) (P : Behaviour v₂ w₁ w₂)
    (x y : Fin 2) : ℝ :=
  ∑ a, ∑ b, sgn (g x a) * sgn (h y b) * P x y a b

/-- `P` satisfies every CHSH inequality of the scenario: for every outcome grouping and every
placement `(x₀, y₀)` of the minus sign, `∑_{x,y} s(x,y) E(x,y) ≤ 2`. -/
def SatisfiesAllCHSH {v₂ w₁ w₂ : ℕ} (P : Behaviour v₂ w₁ w₂) : Prop :=
  ∀ (g : (x : Fin 2) → Fin (aliceOutcomes v₂ x) → Bool)
    (h : (y : Fin 2) → Fin (bobOutcomes w₁ w₂ y) → Bool) (x₀ y₀ : Fin 2),
    ∑ x, ∑ y, (if x = x₀ ∧ y = y₀ then (-1 : ℝ) else 1) * correlator g h P x y ≤ 2

/-- Pironio's Conjecture 2: in every scenario `[(2 v₂), (w₁ w₂)]` with `v₂, w₁, w₂ ≥ 2`, the
positivity and CHSH inequalities (together with normalisation and no-signalling) cut out the local
polytope, i.e. CHSH is the unique non-trivial facet. -/
def Goal : Prop :=
  ∀ v₂ w₁ w₂ : ℕ, 2 ≤ v₂ → 2 ≤ w₁ → 2 ≤ w₂ →
    ∀ P : Behaviour v₂ w₁ w₂, IsNoSignalling P → SatisfiesAllCHSH P →
      P ∈ localPolytope v₂ w₁ w₂

end Boundless.Problems.Curated.CHSHUniqueFacetTwoSettings

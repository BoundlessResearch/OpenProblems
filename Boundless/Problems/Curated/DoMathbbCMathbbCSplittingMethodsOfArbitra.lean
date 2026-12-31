/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B153ai-AS1257): do
`(ℂ⁺, ℂ⁺)` splitting methods of arbitrary order exist?

Question (K. Beauchard, A. Busnot Laurent and F. Marbach, "Control theory and splitting methods",
arXiv:2407.02127v2, Section 1.4, Open problem 1): "Do there exist `(ℂ⁺, ℂ⁺)` splitting methods of
arbitrary order?" Here a splitting method approximates `e^{T(f₀+f₁)}` by
`e^{α₁Tf₀} e^{β₁Tf₁} ⋯ e^{α_kTf₀} e^{β_kTf₁}` and `ℂ⁺ = {z : Re z > 0}`. The paper proves
existence of `(ℝ⁺, ℂ)` methods of every order; `(ℂ⁺, ℂ⁺)` methods are known up to order 44
(Blanes, Casas, Chartier and Murua).

What `Goal` states: for every `N ≥ 1` there is a nonempty list of stages `(αⱼ, βⱼ)`, all with
positive real parts, such that `∏ⱼ exp_N(αⱼX₀) exp_N(βⱼX₁) = exp_N(X₀ + X₁)` in the free
associative algebra on `X₀, X₁` truncated at word length `N`.

Formalisation choices:
* The order-`N` condition of Definition 1.5 is replaced by the equivalent algebraic condition in
  the truncated free algebra (Chen–Fliess expansion, Section 4 of the paper). Elements are
  coefficient maps `List Bool → ℂ` (`false` = `X₀`, `true` = `X₁`) and the product is truncated
  concatenation. Coefficients `cᵏ/k!` and `1/|w|!` are exact (factorials are positive).
* The order of factors in the product is immaterial: reversing words and swapping `X₀ ↔ X₁` maps
  solutions to solutions, since both coefficient families range over `ℂ⁺`.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace Boundless.Problems.Curated.PositiveComplexSplittingArbitraryOrder

/-- `f 0 + ⋯ + f (n-1)` in `ℂ`. -/
def sumRange : ℕ → (ℕ → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- The unit of the truncated free algebra. -/
def truncOne (w : List Bool) : ℂ :=
  if w = [] then 1 else 0

/-- Product in the free algebra truncated at word length `N`. -/
def truncMul (N : ℕ) (a b : List Bool → ℂ) (w : List Bool) : ℂ :=
  if w.length ≤ N then sumRange (w.length + 1) (fun i => a (w.take i) * b (w.drop i)) else 0

/-- `exp_N(c · X_letter)`. -/
noncomputable def truncExpGen (N : ℕ) (letter : Bool) (c : ℂ) (w : List Bool) : ℂ :=
  if w.length ≤ N ∧ ∀ x ∈ w, x = letter then c ^ w.length / (w.length.factorial : ℂ) else 0

/-- `exp_N(X₀ + X₁)`: every word `w` of length `≤ N` has coefficient `1/|w|!`. -/
noncomputable def truncExpSum (N : ℕ) (w : List Bool) : ℂ :=
  if w.length ≤ N then (1 : ℂ) / (w.length.factorial : ℂ) else 0

/-- `∏ⱼ exp_N(αⱼX₀) exp_N(βⱼX₁)`. -/
noncomputable def splittingProd (N : ℕ) : List (ℂ × ℂ) → (List Bool → ℂ)
  | [] => truncOne
  | (a, b) :: rest =>
      truncMul N (truncMul N (truncExpGen N false a) (truncExpGen N true b))
        (splittingProd N rest)

/-- A `(ℂ⁺, ℂ⁺)` splitting method of order at least `N`. -/
def IsPosReSplittingOfOrder (N : ℕ) (stages : List (ℂ × ℂ)) : Prop :=
  stages ≠ [] ∧
  (∀ p ∈ stages, 0 < p.1.re ∧ 0 < p.2.re) ∧
  ∀ w : List Bool, w.length ≤ N → splittingProd N stages w = truncExpSum N w

/-- `(ℂ⁺, ℂ⁺)` splitting methods exist of every order. -/
def Goal : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ stages : List (ℂ × ℂ), IsPosReSplittingOfOrder N stages

end Boundless.Problems.Curated.PositiveComplexSplittingArbitraryOrder

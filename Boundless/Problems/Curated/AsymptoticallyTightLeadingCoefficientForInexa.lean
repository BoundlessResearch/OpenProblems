import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DB995: Asymptotically Tight Leading Coefficient for Inexactly Smooth Convex Minimization

Primary source:
  Aaron Zoll and Benjamin Grimmer,
  "Inexactly Smooth Performance Estimation and New Optimized Gradient Methods",
  arXiv:2606.01505v2 [math.OC] (June 17, 2026),
  Section 2 (Definition 2.1), Section 4 (`alg-design.tex`, Theorem 4.3 and Conjecture 4.4).
  URL: https://arxiv.org/abs/2606.01505

Verbatim open quote (arXiv:2606.01505v2, Section 4):
  "This method is big-O optimal and we conjecture that it possesses the optimal
   leading coefficient."
Conjecture 4.4 (arXiv:2606.01505v2, Section 4.2):
  "For any κ, D > 0, q ∈ [0, 1], N, d ∈ ℕ with d ≥ N + 2, and any starting point x₀ ∈ ℝᵈ,
   there exists a convex, L(δ) = κ/δ^q-inexactly smooth f : ℝᵈ → ℝ with ‖x₀ - x⋆‖ ≤ D and
   subgradient oracle such that for any subgradient span method,
   f(x_N) - f(x⋆) ≥ ((q + 1)^((q - 1)/(q + 1)) / q^(q/(q + 1)) + o(1)) *
                    κ^(1/(q + 1)) D^(2/(q + 1)) / (N + 1)^((2 - q)/(q + 1))."

Formalization notes:
  - Re-formalized faithfully over `ℝ` (`Mathlib.Basic.Real.Basic` and
    `Mathlib.Analysis.SpecialFunctions.Pow.Real`), fixing two defects in Batch 235
    `Domain5_DatabasesDMIR.lean`:
    1. Models the asymptotic `+ o(1)` term properly inside the leading coefficient
       `(leadingCoeff q - ε) * rate(κ, D, q, N)` rather than adding fixed `ε > 0`
       directly to `gap = f(x_N) - f(x⋆)` (which made `gap + ε` diverge relative to
       `1 / (N + 1)^((2 - q)/(q + 1))` even when `gap = 0`).
    2. Uses the exact leading coefficient `(q + 1)^((q - 1)/(q + 1)) / q^(q/(q + 1))`
       and rate exponent `(2 - q)/(q + 1)` directly across `q ∈ [0, 1]` (matching
       Mathlib's convention `0 ^ 0 = 1` at `q = 0`), correcting the wrong rational
       powers in the supplied file (`2` instead of `4/3` at `q = 1/2`).
  - Sanity checks verify that the constant-zero function is an `L(δ) = κ / δ^q`-inexactly
    smooth instance for all `κ > 0, D ≥ 0, q : ℝ`, and that any subgradient span method
    queried against the zero oracle remains at its starting point `x₀`.
-/

namespace DriveCurated.Batch235.DB995

/-- Standard Euclidean inner product on `ℝᵈ`. -/
def vecDot {d : Nat} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Componentwise difference `y - x` in `ℝᵈ`. -/
def vecSub {d : Nat} (y x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => y i - x i

/-- Squared Euclidean norm `‖v‖₂²` in `ℝᵈ`. -/
def sqNorm {d : Nat} (v : Fin d → ℝ) : ℝ :=
  vecDot v v

/--
A convex instance `(f, g, x₀, xStar)` on `ℝᵈ` that is `L(δ) = κ / δ^q`-inexactly
smooth (`arXiv:2606.01505v2`, Eq. (2) / Definition 2.1) with global minimizer `xStar`
satisfying `‖x₀ - xStar‖₂ ≤ D` and subgradient oracle `g(x) ∈ ∂f(x)` for all `x ∈ ℝᵈ`.
(Note that existence of a global subgradient at every point implies convexity of `f`,
and under `1/0 = ∞`, the inexact-smoothness inequality at `δ = 0` holds when `q > 0`
and follows by letting `δ → 0⁺` when `q = 0`.)
-/
structure InexactlySmoothInstance (d : Nat) (κ D q : ℝ) where
  f : (Fin d → ℝ) → ℝ
  g : (Fin d → ℝ) → (Fin d → ℝ)
  x₀ : Fin d → ℝ
  xStar : Fin d → ℝ
  isMin : ∀ x : Fin d → ℝ, f xStar ≤ f x
  distBound : sqNorm (vecSub x₀ xStar) ≤ D * D
  subgrad : ∀ x y : Fin d → ℝ, f x + vecDot (g x) (vecSub y x) ≤ f y
  inexactSmooth : ∀ (x y : Fin d → ℝ) (δ : ℝ),
    0 < δ →
    f y ≤ f x + vecDot (g x) (vecSub y x) + ((κ / (δ ^ q)) / 2) * sqNorm (vecSub y x) + δ

/--
An `N`-step subgradient span method starting from `x₀`: each iterate `x_{k+1}` lies in
`x₀ + span{g(x₀), ..., g(x_k)}` (`arXiv:2606.01505v2`, Section 4, `Algclass{span}`).
-/
def IsSubgradientSpanOutput {d : Nat} (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (N : Nat) (xN : Fin d → ℝ) : Prop :=
  ∃ traj : Fin (N + 1) → (Fin d → ℝ),
    traj ⟨0, Nat.zero_lt_succ N⟩ = x₀ ∧
    traj ⟨N, Nat.lt_succ_self N⟩ = xN ∧
    ∀ k : Fin N,
      ∃ coeffs : Fin (k.val + 1) → ℝ,
        ∀ i : Fin d,
          traj ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ i =
            x₀ i + ∑ j : Fin (k.val + 1),
              coeffs j * g (traj ⟨j.val, Nat.lt_trans j.isLt (Nat.succ_lt_succ k.isLt)⟩) i

/-- Conjectured optimal leading coefficient `(q + 1)^((q - 1)/(q + 1)) / q^(q/(q + 1))`
    (with `0 ^ 0 = 1` at `q = 0` matching the limiting value `1`). -/
noncomputable def leadingCoeff (q : ℝ) : ℝ :=
  (q + 1) ^ ((q - 1) / (q + 1)) / (q ^ (q / (q + 1)))

/-- Worst-case asymptotic gap scale `κ^(1/(q + 1)) * D^(2/(q + 1)) / (N + 1)^((2 - q)/(q + 1))`. -/
noncomputable def minimaxRateScale (κ D q : ℝ) (N : Nat) : ℝ :=
  (κ ^ ((1 : ℝ) / (q + 1)) * D ^ ((2 : ℝ) / (q + 1))) /
    (((N : ℝ) + 1) ^ (((2 : ℝ) - q) / (q + 1)))

/--
**Zoll–Grimmer Conjecture 4.4 (`arXiv:2606.01505v2`, Section 4.2)**:
For every `κ, D > 0` and `q ∈ [0, 1]`, the worst-case final optimality gap of any
`N`-step subgradient span method in dimension `d ≥ N + 2` satisfies the matching
lower bound `(leadingCoeff q + o(1)) * minimaxRateScale κ D q N` as `N → ∞`, i.e.,
for every `ε > 0`, for all sufficiently large `N` and all `d ≥ N + 2` and `x₀ ∈ ℝᵈ`,
there exists a valid `L(δ) = κ / δ^q`-inexactly smooth instance at `x₀` forcing
`f(x_N) - f(x⋆) ≥ (leadingCoeff q - ε) * minimaxRateScale κ D q N` for every span output `x_N`.
-/
noncomputable def InexactlySmoothLeadingCoeffConjecture : Prop :=
  ∀ κ D q : ℝ, 0 < κ → 0 < D → 0 ≤ q → q ≤ 1 →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : Nat, ∀ N d : Nat, N₀ ≤ N → N + 2 ≤ d →
        ∀ x₀ : Fin d → ℝ,
          ∃ inst : InexactlySmoothInstance d κ D q,
            inst.x₀ = x₀ ∧
            ∀ xN : Fin d → ℝ,
              IsSubgradientSpanOutput inst.g x₀ N xN →
              (leadingCoeff q - ε) * minimaxRateScale κ D q N ≤ inst.f xN - inst.f inst.xStar

/-- Sanity check 1: in `ℝ¹`, the constant zero function is `L(δ) = κ / δ^q`-inexactly
    smooth for all `κ > 0`, `D ≥ 0`, and `q : ℝ`. -/
noncomputable def zeroInstance1D (κ D q : ℝ) (hκ : 0 < κ) (hD : 0 ≤ D) :
    InexactlySmoothInstance 1 κ D q where
  f _ := 0
  g _ _ := 0
  x₀ _ := 0
  xStar _ := 0
  isMin _ := le_refl 0
  distBound := by
    simp only [sqNorm, vecDot, vecSub, Fin.sum_univ_one, sub_self, mul_zero]
    exact mul_nonneg hD hD
  subgrad _ _ := by
    simp only [vecDot, Fin.sum_univ_one, zero_mul, add_zero, le_refl]
  inexactSmooth x y δ hδ := by
    simp only [sqNorm, vecDot, vecSub, Fin.sum_univ_one]
    have hL : 0 ≤ (κ / (δ ^ q)) / 2 :=
      div_nonneg (div_nonneg hκ.le (Real.rpow_nonneg hδ.le q)) (by norm_num)
    have hsq : 0 ≤ (y 0 - x 0) * (y 0 - x 0) := mul_self_nonneg (y 0 - x 0)
    have hterm : 0 ≤ ((κ / (δ ^ q)) / 2) * ((y 0 - x 0) * (y 0 - x 0)) := mul_nonneg hL hsq
    linarith

/-- Sanity check 2: any `N`-step subgradient span method interacting with the identically
    zero subgradient oracle outputs the initial point `x₀`. -/
theorem db995_sanity_zero_oracle_fixed {d N : Nat} (x₀ xN : Fin d → ℝ)
    (h : IsSubgradientSpanOutput (fun _ _ => 0) x₀ N xN) : xN = x₀ := by
  obtain ⟨traj, hstart, hend, hstep⟩ := h
  cases N with
  | zero =>
      exact hend.symm.trans hstart
  | succ m =>
      obtain ⟨coeffs, hc⟩ := hstep ⟨m, Nat.lt_succ_self m⟩
      funext i
      rw [← hend, hc i]
      simp

end DriveCurated.Batch235.DB995

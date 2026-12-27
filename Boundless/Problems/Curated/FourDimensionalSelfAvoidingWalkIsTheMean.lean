/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B172ai-AS1450): logarithmic
correction for the four-dimensional self-avoiding walk. Is `E_n|ω(n)|² ~ A n (log n)^{1/4}` for
the uniform `n`-step self-avoiding walk on `ℤ⁴`?

Source: T. Hutchcroft, "Dimension dependence of critical phenomena in long-range percolation",
arXiv:2510.03951v1, §1: in `d = 4` it is conjectured that SAW converges to Brownian motion once the
scaling factor `C n^{-1/2}` is replaced by `C n^{-1/2} (log n)^{-1/8}`; "For SAW this conjecture
remains open despite significant progress on related problems for the four-dimensional continuous
time weakly self-avoiding walk via rigorous RG methods [9, 10, 12]."

What `Goal` states: there is `A > 0` with
`E_n|ω(n)|² / (n (log n)^{1/4}) → A` as `n → ∞`, where `E_n` is the uniform average over the
`n`-step strictly self-avoiding walks on `ℤ⁴` from the origin.

Modelling choices and caveats:
* `Goal` is the mean-square displacement form of the prediction. It is weaker than the source's
  scaling-limit statement (convergence of the whole rescaled walk to Brownian motion with the
  `(log n)^{-1/8}` correction): it only concerns the second moment of the endpoint.
* A walk is encoded by its step sequence `Fin n → Fin 8`, step `s` being `+e_{s/2}` if `s` is
  even and `−e_{s/2}` if odd; self-avoidance is injectivity of `k ↦ ω(k)` on `0, …, n`. The set
  of `n`-step SAWs is nonempty (the straight walk), so the average is a genuine average.
* For `n ≤ 1` the denominator `n (log n)^{1/4}` is `0` and Lean's division gives `0`; this does
  not affect the limit.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Boundless.Problems.Curated.SelfAvoidingWalkFourDimLog

open Filter Topology

/-- Coordinate `i` of the unit step `s ∈ Fin 8` (`±e₀, …, ±e₃`). -/
def stepVec (s : Fin 8) (i : Fin 4) : ℤ :=
  if s.val / 2 = i.val then (if s.val % 2 = 0 then 1 else -1) else 0

/-- Coordinate `i` of the position after the first `k` steps of the walk `w`. -/
def walkPos {n : ℕ} (w : Fin n → Fin 8) (k : ℕ) (i : Fin 4) : ℤ :=
  ∑ t : Fin n, if t.val < k then stepVec (w t) i else 0

/-- `w` is a (strictly) self-avoiding walk: the positions `ω(0), …, ω(n)` are distinct. -/
def IsSAW {n : ℕ} (w : Fin n → Fin 8) : Prop :=
  ∀ k₁ k₂ : Fin (n + 1), walkPos w k₁.val = walkPos w k₂.val → k₁ = k₂

/-- Squared Euclidean end-to-end distance `|ω(n)|²`. -/
def endDistSq {n : ℕ} (w : Fin n → Fin 8) : ℝ :=
  ∑ i : Fin 4, ((walkPos w n i : ℝ) ^ 2)

open Classical in
/-- The set of `n`-step self-avoiding walks on `ℤ⁴`. -/
noncomputable def saws (n : ℕ) : Finset (Fin n → Fin 8) :=
  Finset.univ.filter fun w => IsSAW w

/-- Mean-square end-to-end displacement `E_n|ω(n)|²` of the uniform `n`-step SAW on `ℤ⁴`. -/
noncomputable def meanSqDisp (n : ℕ) : ℝ :=
  (∑ w ∈ saws n, endDistSq w) / ((saws n).card : ℝ)

/-- `E_n|ω(n)|² ~ A n (log n)^{1/4}` for some `A > 0`. -/
def Goal : Prop :=
  ∃ A : ℝ, 0 < A ∧
    Tendsto (fun n : ℕ => meanSqDisp n / ((n : ℝ) * Real.log (n : ℝ) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 A)

end Boundless.Problems.Curated.SelfAvoidingWalkFourDimLog

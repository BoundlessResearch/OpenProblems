import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# DB981: Exactness of Convex Relaxation for Smooth Minimum-Time Speed Planning under Jerk Constraints

Source: Luca Consolini and Marco Locatelli,
"Is time-optimal speed planning under jerk constraints a convex problem?",
`arXiv:2310.07583v1` [math.OC] (11 Oct 2023), Problems (10) and (13) (Section 2),
Lemma 4.1 (Section 4), and Conjecture 4.1 (Section 4.1).

Given `n ≥ 3` discretization steps of length `h > 0`, constant acceleration bound `A > 0`,
constant jerk bound `J > 0`, and positive squared-speed upper bounds `wmax i > 0` on
interior grid points (`0 < i < n - 1`), the discretized speed-planning problem (10)
minimizes `∑_{i=2}^{n-1} h / √w_i` subject to `w_1 = w_n = 0`, `|w_{i+1} - w_i| ≤ A h`,
`0 < w_i ≤ w_i^{max}`, and the nonconvex jerk constraint `|Δw_i| ≤ h / √w_i` where
`Δw_i = (w_{i-1} - 2 w_i + w_{i+1}) / (h J)`. Epigraph reformulation with auxiliary
variables `t_i` and replacing `t_i = h / √w_i` by `t_i ≥ h / √w_i` yields the convex
relaxation (13). Conjecture 4.1 asserts that every optimal solution `(w⋆, t⋆)` of (13)
satisfies jerk feasibility for (10) and attains the exact optimal value of (10).
-/

namespace DriveCurated.Batch230.DB981

open BigOperators

/-- Interior discretization indices `1 ≤ i.1 ≤ n - 2` (1-indexed `2, ..., n - 1` in the paper). -/
def interiorIndices (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < i.1 ∧ i.1 + 1 < n)

/-- Feasible squared-velocity profiles `w : Fin n → ℝ` for the original nonconvex problem (10)
    (with `0 < w i` on interior points so `h / √(w i)` is finite and well-defined). -/
def IsOrigFeasible (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ) (wmax : Fin n → ℝ)
    (w : Fin n → ℝ) : Prop :=
  (∀ i ∈ interiorIndices n, 0 < w i ∧ w i ≤ wmax i) ∧
  w ⟨0, by omega⟩ = 0 ∧
  w ⟨n - 1, by omega⟩ = 0 ∧
  (∀ (i : Fin n) (hsucc : i.1 + 1 < n), |w ⟨i.1 + 1, hsucc⟩ - w i| ≤ A * h) ∧
  (∀ i (hi : i ∈ interiorIndices n),
    have hgt : 0 < i.1 := (Finset.mem_filter.mp hi).2.1
    have hlt : i.1 + 1 < n := (Finset.mem_filter.mp hi).2.2
    have hprev : i.1 - 1 < n := by omega
    |w ⟨i.1 - 1, hprev⟩ - 2 * w i + w ⟨i.1 + 1, hlt⟩| / (h * J) ≤ h / Real.sqrt (w i))

/-- Feasible pairs `(w, t)` for the convex epigraph relaxation (13) of problem (10). -/
def IsRelaxFeasible (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ) (wmax : Fin n → ℝ)
    (w t : Fin n → ℝ) : Prop :=
  (∀ i ∈ interiorIndices n, 0 < w i ∧ w i ≤ wmax i) ∧
  w ⟨0, by omega⟩ = 0 ∧
  w ⟨n - 1, by omega⟩ = 0 ∧
  (∀ (i : Fin n) (hsucc : i.1 + 1 < n), |w ⟨i.1 + 1, hsucc⟩ - w i| ≤ A * h) ∧
  (∀ i ∈ interiorIndices n, h / Real.sqrt (w i) ≤ t i) ∧
  (∀ i (hi : i ∈ interiorIndices n),
    have hgt : 0 < i.1 := (Finset.mem_filter.mp hi).2.1
    have hlt : i.1 + 1 < n := (Finset.mem_filter.mp hi).2.2
    have hprev : i.1 - 1 < n := by omega
    |w ⟨i.1 - 1, hprev⟩ - 2 * w i + w ⟨i.1 + 1, hlt⟩| / (h * J) ≤ t i)

/-- Original traversal-time objective `f(w) = ∑_{i ∈ interior} h / √(w i)` of problem (10). -/
noncomputable def origObj (n : ℕ) (h : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i ∈ interiorIndices n, h / Real.sqrt (w i)

/-- Relaxed epigraph objective `g(t) = ∑_{i ∈ interior} t i` of problem (13). -/
def relaxObj (n : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ i ∈ interiorIndices n, t i

/-- `w` is globally optimal for the nonconvex speed-planning problem (10). -/
def IsOrigOptimal (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ) (wmax : Fin n → ℝ)
    (w : Fin n → ℝ) : Prop :=
  IsOrigFeasible n hn h A J wmax w ∧
  ∀ w', IsOrigFeasible n hn h A J wmax w' → origObj n h w ≤ origObj n h w'

/-- `(w, t)` is globally optimal for the convex relaxation (13). -/
def IsRelaxOptimal (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ) (wmax : Fin n → ℝ)
    (w t : Fin n → ℝ) : Prop :=
  IsRelaxFeasible n hn h A J wmax w t ∧
  ∀ w' t', IsRelaxFeasible n hn h A J wmax w' t' → relaxObj n t ≤ relaxObj n t'

/-- **Open Problem DB981** (Consolini and Locatelli `arXiv:2310.07583v1`, Conjecture 4.1):
    For every valid speed-planning instance `(n ≥ 3, h > 0, A > 0, J > 0, wmax > 0)` of
    problem (10), every optimal solution `(w⋆, t⋆)` of the convex relaxation (13) has
    `w⋆` feasible and globally optimal for (10), with `f(w⋆) = g(t⋆)`. -/
def SpeedPlanningConvexRelaxationExactness : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ),
    0 < h → 0 < A → 0 < J →
      ∀ wmax : Fin n → ℝ, (∀ i ∈ interiorIndices n, 0 < wmax i) →
        ∀ wOpt tOpt : Fin n → ℝ,
          IsRelaxOptimal n hn h A J wmax wOpt tOpt →
            IsOrigOptimal n hn h A J wmax wOpt ∧ origObj n h wOpt = relaxObj n tOpt

/-- Sanity check (Lemma 4.1 of `arXiv:2310.07583v1`): every feasible profile `w` of (10)
    lifts to a feasible pair `(w, t)` of relaxation (13) with `t i = h / √(w i)` and
    identical objective value. -/
theorem sanity_lemma_4_1 (n : ℕ) (hn : 3 ≤ n) (h A J : ℝ) (wmax w : Fin n → ℝ)
    (hw : IsOrigFeasible n hn h A J wmax w) :
    IsRelaxFeasible n hn h A J wmax w (fun i => h / Real.sqrt (w i)) ∧
      origObj n h w = relaxObj n (fun i => h / Real.sqrt (w i)) := by
  rcases hw with ⟨hbnd, hw0, hwn, hacc, hjerk⟩
  refine ⟨⟨hbnd, hw0, hwn, hacc, fun _ _ => le_rfl, hjerk⟩, rfl⟩

end DriveCurated.Batch230.DB981

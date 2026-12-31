import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-!
# TC1165: Worst-Case Omega((1/eps) log(1/eps)) Strong Epsilon-Nets for 3D Euclidean Balls

Primary source:
  Xu Cao, Wenxuan Xiao, and Wenrui Zhao,
  "Superlinear Strong Epsilon-Nets for Three-Dimensional Euclidean Balls and Axis-Parallel Ellipses",
  arXiv:2612.15139v1 [cs.CG] (09 Dec 2026), Abstract & Section 7 (Open Problem 7.1),
  citing N. H. Mustafa and K. R. Varadarajan, Handbook of Discrete and Computational Geometry,
  3rd ed., Ch. 47 (2017), Open Problem 5.
  URL: https://arxiv.org/abs/2612.15139

Verbatim open quote (arXiv:2612.15139v1, Abstract & Open Problem 7.1):
  "Whether the net size can grow on the order of (1/epsilon) log(1/epsilon) in the worst case
  remains open."
  "Can one attain the lower bound Omega(epsilon^{-1} log(1/epsilon)) for F_{B_3} asked for in
  [31, Open Problem 5]?"

Formalization notes:
  - Formalizes directly over finite point sets `P : Finset (Fin 3 → ℝ)` and bounded open
    Euclidean balls `{p : Fin 3 → ℝ | sqDist3D p center < radius ^ 2}` (`0 < radius`), matching
    the paper's exact range space `B_3` in `ℝ^3` without integer-grid discretization.
  - Because `F_{B_3}(ε)` is a bounded supremum of natural numbers (`≤ (4 + o(1)) ε⁻¹ ln(1/ε)` by
    Haussler–Welzl), `F_{B_3}(ε) ≥ B` is attained by some finite nonempty `P : Finset Point3D`.
  - Sanity theorem proves `τ({0}, 1) = 1`: `{0}` is a strong `1`-net for `{0}`, while `∅` is not.
-/

namespace DriveCurated.Batch227.TC1165

open Classical

/-- A point in three-dimensional Euclidean space `ℝ^3`. -/
abbrev Point3D := Fin 3 → ℝ

/-- Squared Euclidean distance between two points in `ℝ^3`. -/
noncomputable def sqDist3D (p q : Point3D) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2

/-- Membership of `p` in the bounded open Euclidean ball with center `c` and radius `r > 0`. -/
def inOpenBall3D (c : Point3D) (r : ℝ) (p : Point3D) : Prop :=
  sqDist3D p c < r ^ 2

/-- `N` is a strong `ε`-net for `(P, B_3)` if `N ⊆ P` and every bounded open Euclidean ball in
    `ℝ^3` containing at least `ε * |P|` points of `P` intersects `N`. -/
noncomputable def IsStrongEpsNet3DBalls (P : Finset Point3D) (ε : ℝ) (N : Finset Point3D) : Prop :=
  N ⊆ P ∧
  ∀ (c : Point3D) (r : ℝ), 0 < r →
    ε * (P.card : ℝ) ≤ ((P.filter (fun p => inOpenBall3D c r p)).card : ℝ) →
    ∃ p ∈ N, inOpenBall3D c r p

/-- TC1165 Open Problem (Mustafa–Varadarajan 2017 Open Problem 5; Cao–Xiao–Zhao 2026 Open Problem 7.1):
    Does the worst-case minimum strong `ε`-net size `F_{B_3}(ε)` for bounded open Euclidean balls
    in `ℝ^3` grow as `Ω((1/ε) log(1/ε))` as `ε → 0⁺`? -/
def StrongEpsNetBalls3DLogGrowth : Prop :=
  ∃ (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (P : Finset Point3D), P.Nonempty ∧
        ∀ N : Finset Point3D, IsStrongEpsNet3DBalls P ε N →
          c * (1 / ε) * Real.log (1 / ε) ≤ (N.card : ℝ)

/-- Sanity witness for TC1165: for the singleton point set `P = {0}` and `ε = 1`, `{0}` is a
    strong `1`-net whereas `∅` is not. -/
theorem sanity_singleton_one_net :
    let origin : Point3D := fun _ => 0
    let P : Finset Point3D := {origin}
    IsStrongEpsNet3DBalls P 1 P ∧ ¬ IsStrongEpsNet3DBalls P 1 ∅ := by
  intro origin P
  constructor
  · refine ⟨Finset.Subset.rfl, ?_⟩
    intro c r _ hheavy
    have hcard : (P.filter (fun p => inOpenBall3D c r p)).card ≥ 1 := by
      have h1 : (1 : ℝ) ≤ ((P.filter (fun p => inOpenBall3D c r p)).card : ℝ) := by
        simpa [P] using hheavy
      exact_mod_cast h1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (fun p => inOpenBall3D c r p)).card)
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  · intro h
    have hin : inOpenBall3D origin 1 origin := by
      simp [inOpenBall3D, sqDist3D, origin]
    have hfilt : P.filter (fun p => inOpenBall3D origin 1 p) = P := by
      apply Finset.filter_true_of_mem
      intro p hp
      have hp0 : p = origin := Finset.mem_singleton.mp hp
      simpa [hp0] using hin
    have hheavy : (1 : ℝ) * (P.card : ℝ) ≤ ((P.filter (fun p => inOpenBall3D origin 1 p)).card : ℝ) := by
      simp [hfilt]
    obtain ⟨p, hp, _⟩ := h.2 origin 1 (by norm_num) hheavy
    exact Finset.notMem_empty p hp

end DriveCurated.Batch227.TC1165

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SE1002: Monotone Polyhedral Recurrent Sets for Non-Terminating Rational SLC Loops

Primary source:
  Amir M. Ben-Amram, Samir Genaim, Joel Ouaknine, and James Worrell,
  "Termination Analysis of Linear-Constraint Programs",
  Foundations and Trends in Programming Languages 10(1-2):1-145 (2026) /
  arXiv:2509.06752v3 [cs.LO] (July 2026), Section 6.4 ("Monotone Recurrent Sets of
  Transitions"), Definition `def:mrset` and Open Problem 12.
  URL: https://arxiv.org/abs/2509.06752

Verbatim open quote (arXiv:2509.06752v3, `survey.tex` L10421-10424):
  "Does every non-terminating rational SLC loop has a monotone (polyhedral) recurrent set?"
Immediately following sentence (`survey.tex` L10425-10430):
  "The algorithm of Ben-Amram et al. (2019) will always find a MLRF if one exists, i.e.,
   it reaches F^i(Q) = empty in a finite number of steps, but it is not known if it will
   find a monotone polyhedral recurrent set of transitions if one exists."

Formalization notes:
  - Self-contained formalization over Mathlib rationals `ℚ` (no local batch imports).
  - Re-formalized faithfully against `survey.tex` Definition `def:mrset` (L10349-10358),
    fixing the defects in Batch 237 `Domain4_SoftwarePL.lean`:
    1. A monotone polyhedral recurrent set of transitions `G ⊆ ℚ^{2d}` is a nonempty
       polyhedral transition subset `G ⊆ Q` satisfying `proj_{x'}(G) ⊆ proj_x(G)` (every
       transition `(x, x') ∈ G` can be followed by `(x', x'') ∈ G`) rather than a state-space
       polyhedron `G ⊆ ℚ^d`.
    2. Monotonicity (`Definition def:mrset`) requires `a · x + b ≤ a · x' + b` on every
       `(x, x') ∈ G` for every `(a, b) ∈ proj_x(Q)^#` (every rational linear inequality
       `a · x + b ≥ 0` implied by the guard `proj_x(Q)`), rather than checking only the
       defining inequalities of `G`.
-/

namespace DriveCurated.Batch237.SE1002

/-- Inner product `∑_{i=0}^{d-1} a_i * x_i` over `ℚ^d`. -/
def vecDot : {d : Nat} → (Fin d → ℚ) → (Fin d → ℚ) → ℚ
  | 0, _, _ => 0
  | _d + 1, a, x => a 0 * x 0 + vecDot (fun i => a i.succ) (fun i => x i.succ)

private lemma vecDot_one (a x : Fin 1 → ℚ) : vecDot a x = a 0 * x 0 := by
  change a 0 * x 0 + 0 = a 0 * x 0
  ring

/-- A rational linear transition constraint `a · x + a' · x' + c ≥ 0` on `ℚ^d × ℚ^d`. -/
structure TransConstraint (d : Nat) where
  coeffCurr : Fin d → ℚ
  coeffNext : Fin d → ℚ
  const : ℚ

/-- Evaluation of a linear transition constraint at `(x, x') ∈ ℚ^d × ℚ^d`. -/
def TransConstraint.sat {d : Nat} (tc : TransConstraint d) (x x' : Fin d → ℚ) : Prop :=
  0 ≤ vecDot tc.coeffCurr x + vecDot tc.coeffNext x' + tc.const

/-- A rational polyhedron in `ℚ^{2d}` given as a finite conjunction of linear inequalities. -/
abbrev RationalPolyhedron2d (d : Nat) := List (TransConstraint d)

/-- Membership `(x, x') ∈ P` in a transition polyhedron `P ⊆ ℚ^{2d}`. -/
def RationalPolyhedron2d.sat {d : Nat} (P : RationalPolyhedron2d d) (x x' : Fin d → ℚ) : Prop :=
  ∀ tc ∈ P, tc.sat x x'

/-- A rational Single-Path Linear-Constraint (SLC) loop `Q ⊆ ℚ^d × ℚ^d`. -/
abbrev SLCLoop (d : Nat) := RationalPolyhedron2d d

/-- Non-termination over `ℚ^d`: existence of an infinite valid execution trace. -/
def SLCLoop.NonTerminating {d : Nat} (Q : SLCLoop d) : Prop :=
  ∃ trace : Nat → (Fin d → ℚ), ∀ t : Nat, Q.sat (trace t) (trace (t + 1))

/-- Projection `proj_x(Q) = { x ∈ ℚ^d | ∃ x' ∈ ℚ^d, (x, x') ∈ Q }` (loop guard). -/
def InProjX {d : Nat} (Q : SLCLoop d) (x : Fin d → ℚ) : Prop :=
  ∃ x' : Fin d → ℚ, Q.sat x x'

/-- Dual cone `proj_x(Q)^# = { (a, b) ∈ ℚ^{d+1} | ∀ x ∈ proj_x(Q), a · x + b ≥ 0 }`
(Ben-Amram et al., `arXiv:2509.06752v3`, Section 6.4). -/
def InDualConeProjX {d : Nat} (Q : SLCLoop d) (a : Fin d → ℚ) (b : ℚ) : Prop :=
  ∀ x : Fin d → ℚ, InProjX Q x → 0 ≤ vecDot a x + b

/-- A polyhedral recurrent set of transitions `G ⊆ Q ⊆ ℚ^{2d}`:
`G` is nonempty, contained in `Q`, and satisfies `proj_{x'}(G) ⊆ proj_x(G)`. -/
def IsRecurrentTransSet {d : Nat} (Q G : SLCLoop d) : Prop :=
  (∃ x x' : Fin d → ℚ, G.sat x x') ∧
  (∀ x x' : Fin d → ℚ, G.sat x x' → Q.sat x x') ∧
  (∀ x x' : Fin d → ℚ, G.sat x x' → ∃ x'' : Fin d → ℚ, G.sat x' x'')

/-- A monotone polyhedral recurrent set of transitions for `Q`
(Definition `def:mrset`, `arXiv:2509.06752v3` Section 6.4):
`G` is a polyhedral recurrent set of transitions for `Q` such that for all `(x, x') ∈ G`
and every `(a, b) ∈ proj_x(Q)^#`, `a · x + b ≤ a · x' + b`. -/
def IsMonotoneRecurrentTransSet {d : Nat} (Q G : SLCLoop d) : Prop :=
  IsRecurrentTransSet Q G ∧
  ∀ (x x' a : Fin d → ℚ) (b : ℚ),
    G.sat x x' → InDualConeProjX Q a b → vecDot a x + b ≤ vecDot a x' + b

/-- SE1002 Open Problem 12 (Ben-Amram, Genaim, Ouaknine, Worrell, `arXiv:2509.06752v3`):
Does every non-terminating rational SLC loop have a monotone polyhedral recurrent set
of transitions? -/
def MonotonePolyhedralRecurrentSet : Prop :=
  ∀ (d : Nat), d ≥ 1 → ∀ Q : SLCLoop d,
    Q.NonTerminating → ∃ G : SLCLoop d, IsMonotoneRecurrentTransSet Q G

/-- Sanity witness for SE1002: the 1D SLC loop `Q = {x ≥ 0 ∧ x' ≥ x}` is non-terminating
and admits the proper monotone polyhedral recurrent subset `G = {x ≥ 0 ∧ x' = x}`. -/
theorem se1002_sanity_witness :
    ∃ (Q G : SLCLoop 1),
      Q.NonTerminating ∧ IsMonotoneRecurrentTransSet Q G := by
  let hGuard : TransConstraint 1 := ⟨fun _ => 1, fun _ => 0, 0⟩
  let hStep : TransConstraint 1 := ⟨fun _ => -1, fun _ => 1, 0⟩
  let hLe : TransConstraint 1 := ⟨fun _ => 1, fun _ => -1, 0⟩
  let Q : SLCLoop 1 := [hGuard, hStep]
  let G : SLCLoop 1 := [hGuard, hStep, hLe]
  refine ⟨Q, G, ?_, ?_⟩
  · refine ⟨fun _ _ => 0, fun _ tc hmem => ?_⟩
    simp only [Q, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hnil
    · simp [hGuard, TransConstraint.sat, vecDot_one]
    · simp [hStep, TransConstraint.sat, vecDot_one]
    · cases hnil
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · refine ⟨fun _ => 0, fun _ => 0, fun tc hmem => ?_⟩
      simp only [G, List.mem_cons] at hmem
      rcases hmem with rfl | rfl | rfl | hnil
      · simp [hGuard, TransConstraint.sat, vecDot_one]
      · simp [hStep, TransConstraint.sat, vecDot_one]
      · simp [hLe, TransConstraint.sat, vecDot_one]
      · cases hnil
    · intro x x' hx tc hmem
      simp only [Q, List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hnil
      · exact hx hGuard (by simp [G])
      · exact hx hStep (by simp [G])
      · cases hnil
    · intro x x' hx
      have h1 := hx hGuard (by simp [G])
      have h2 := hx hStep (by simp [G])
      simp only [hGuard, hStep, TransConstraint.sat, vecDot_one] at h1 h2
      refine ⟨x', fun tc hmem => ?_⟩
      simp only [G, List.mem_cons] at hmem
      rcases hmem with rfl | rfl | rfl | hnil
      · simp only [hGuard, TransConstraint.sat, vecDot_one]; linarith
      · simp only [hStep, TransConstraint.sat, vecDot_one]; linarith
      · simp only [hLe, TransConstraint.sat, vecDot_one]; linarith
      · cases hnil
    · intro x x' a b hx _
      have h2 := hx hStep (by simp [G])
      have h3 := hx hLe (by simp [G])
      simp only [hStep, hLe, TransConstraint.sat, vecDot_one] at h2 h3
      have hxeq : x' 0 = x 0 := by linarith
      simp only [vecDot_one, hxeq, le_refl]

end DriveCurated.Batch237.SE1002

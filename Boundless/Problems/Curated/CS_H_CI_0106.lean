import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin

/-! CS-H-CI-0106 (F2). Conditional Rosenbaum bounds with profile-specific
interaction endpoints. Bin Huang (@benny108), assisted by OpenAI Codex.
-/
namespace Boundless.Curated.CS_H_CI_0106
variable {I : Type} [DecidableEq I] [Fintype I]
def corner (l u : I → ℝ) (b : I → Bool) (i : I) := if b i then u i else l i
-- a and b are endpoint odds at each observed profile. Interpolation is on
-- the odds scale, so any intermediate value between endpoints is allowed.
def odds (a b h : I → ℝ) (i : I) := (1-h i)*a i + h i*b i

def admissible (h : I → ℝ) := ∀ i, 0 ≤ h i ∧ h i ≤ 1

noncomputable def assignment (w : I → ℝ) (s : Finset I) :=
  ∏ i, if i ∈ s then w i / (1+w i) else 1 - w i / (1+w i)

noncomputable def conditional (A : Finset (Finset I)) (f : Finset I → ℝ) (w : I → ℝ) :=
  (∑ s ∈ A, f s * assignment w s) / ∑ s ∈ A, assignment w s

def pairs : Finset (Finset Bool) := {{true},{false}}
def hit (s : Finset Bool) : ℝ := if true ∈ s then 1 else 0

/-- A may impose any fixed treated count in each matched set.
The statistic can in particular indicate a randomization tail event. -/
def Envelope : Prop :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (A : Finset (Finset I)), A.Nonempty →
    ∀ (f : Finset I → ℝ) (a b : I → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ h, admissible h → 0 < ∑ s ∈ A, assignment (odds a b h) s) ∧
      ∃ lo hi : I → Bool,
        let values := {r | ∃ h, admissible h ∧ conditional A f (odds a b h) = r}
        IsLeast values (conditional A f (corner a b lo)) ∧
        IsGreatest values (conditional A f (corner a b hi))

/-- Exact focal-unit bound and strict comparison with a common odds ratio cap. -/
def PairCorrection : Prop :=
  ∀ (a b : Bool → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    let U := max (a true) (b true)
    let L := min (a false) (b false)
    IsGreatest {r | ∃ h, admissible h ∧ conditional pairs hit (odds a b h) = r}
      (U / (U + L)) ∧
    ∀ G : ℝ, 1 ≤ G → (U / (U + L) < G / (G+1) ↔ U < G*L)

def OpenProblem : Prop := Envelope ∧ PairCorrection
end Boundless.Curated.CS_H_CI_0106

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_H_CI_0076
variable {I : Type} [Fintype I]
def feasible (p : I → ℝ) (t : ℝ) : Set (I → ℝ) :=
  {w | w ∈ Set.Icc 0 p ∧ ∑ i, w i = t}
noncomputable def cost (x w : I → ℝ) (t : ℝ) := (∑ i, w i * x i) / t
noncomputable def risk (p : I → ℝ) (t : ℝ) (x : I → ℝ) :=
  sInf ((fun w => cost x w t) '' feasible p t)
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1

structure Support (I : Type) where
  S : I → Set ℝ
  l : I → ℝ
  u : I → ℝ
  low : ∀ i, IsLeast (S i) (l i)
  high : ∀ i, IsGreatest (S i) (u i)

def widths (A B : Support I) (F : (I → ℝ) → (I → ℝ) → ℝ) :=
  {d | ∃ x y, (∀ i, x i ∈ A.S i) ∧ (∀ i, y i ∈ B.S i) ∧ d = F x y}

noncomputable def effect (P : Law I) (t : ℝ) (joint : Bool) (x y : I → ℝ) :=
  if joint then risk P.p t (fun i => x i - y i) else risk P.p t x - risk P.p t y

noncomputable def width (P : Law I) (t : ℝ) (joint : Bool) (d e x y : I → ℝ) :=
  effect P t joint (x+d) y - effect P t joint x (y+e)


/-- F8. Shortest covering intervals, exact width extrema over translations,
a weighted stability bound and its two-atom sharpness example. -/
def OpenProblem : Prop :=
  (∀ {I : Type} [Fintype I] (P : Law I) (t : ℝ) (_ht : 0 < t) (_hu : t ≤ 1) (joint : Bool)
    (A B : Support I),
    let F := effect P t joint
    IsLeast (widths A B F) (F A.l B.u) ∧ IsGreatest (widths A B F) (F A.u B.l) ∧
    ∀ a b, (∀ d ∈ widths A B F, a ≤ d ∧ d ≤ b) → F A.u B.l - F A.l B.u ≤ b-a) ∧
  (∀ {I : Type} [Fintype I] (P : Law I) (t : ℝ) (_ht : 0 < t) (_hu : t ≤ 1)
    (joint : Bool) (d e : I → ℝ),
    let R := fun z => risk P.p t z
    let S := {r | ∃ x y, r = width P t joint d e x y}
    IsLeast S (if joint then R (d+e) else R d + R e) ∧
    IsGreatest S (if joint then -R (-(d+e)) else -R (-d) + -R (-e))) ∧
  (∀ {I : Type} [Fintype I] (P : Law I) (t : ℝ) (_ht : 0 < t) (_hu : t ≤ 1)
    (x y : I → ℝ) (_h : ∀ i, x i ≤ y i) (D : ℝ) (_hd : ∀ i, y i - x i ≤ D),
    risk P.p t y - risk P.p t x ≤
      min D ((∑ i, P.p i * (y i - x i)) / t)) ∧
  (∀ (P : Law Bool) (t : ℝ) (_ht : 0 < t) (_hu : t ≤ 1)
    (D : ℝ) (_hd : 0 ≤ D),
    let d := (fun i : Bool => if i then D else 0);
    -risk P.p t (-d) = min D (P.p true * D / t))
end Boundless.Curated.CS_H_CI_0076

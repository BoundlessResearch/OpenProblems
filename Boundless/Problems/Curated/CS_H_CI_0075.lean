import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin

/-! CS-H-CI-0075 (F7). Uniform cost of replacing a natural direct
effect by its conditional randomized interventional analogue.
Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
-/
namespace Boundless.Curated.CS_H_CI_0075
variable {I : Type} [Fintype I]
def dot (u v : I → ℝ) := ∑ i, u i * v i

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
/-- Baseline stratum, control mediator and binary potential outcome table. -/
abbrev Atom (X M : Type) := X × M × (Bool → M → Bool)
def contrast (d : Atom X M) (m : M) : ℝ :=
  (if d.2.2 true m then 1 else 0) - (if d.2.2 false m then 1 else 0)
def natural (d : Atom X M) := contrast d d.2.1
def randomDraw (q : X → M → ℝ) (d : Atom X M) :=
  ∑ m, q d.1 m * contrast d m
def discrepancy (q : X → M → ℝ) (d : Atom X M) :=
  natural d - randomDraw q d

abbrev Moment (X M : Type) := Unit ⊕ (X × M) ⊕ (X × Bool × M)
structure Data (X M : Type) [Fintype X] [Fintype M] where
  weight : X → ℝ
  q : X → M → ℝ
  y : X → Bool → M → ℝ
  positive : ∀ x, 0 < weight x
  total : ∑ x, weight x = 1
  prob : ∀ x m, 0 ≤ q x m
  norm : ∀ x, ∑ m, q x m = 1
  unit : ∀ x a m, 0 ≤ y x a m ∧ y x a m ≤ 1

def feature (i : Moment X M) (d : Atom X M) : ℝ :=
  match i with
  | .inl _ => 1
  | .inr (.inl (x,m)) => if d.1 = x ∧ d.2.1 = m then 1 else 0
  | .inr (.inr (x,a,m)) => if d.1 = x ∧ d.2.2 a m = true then 1 else 0

def datum (z : Data X M) (i : Moment X M) : ℝ :=
  match i with
  | .inl _ => 1
  | .inr (.inl (x,m)) => z.weight x * z.q x m
  | .inr (.inr (x,a,m)) => z.weight x * z.y x a m

def rows (i : Bool × Moment X M) (d : Atom X M) :=
  if i.1 then feature i.2 d else -feature i.2 d
def levels (z : Data X M) (i : Bool × Moment X M) :=
  if i.1 then datum z i.2 else -datum z i.2

def consistent (z : Data X M) (p : Atom X M → ℝ) :=
  (∀ d, 0 ≤ p d) ∧ ∀ i, dot p (feature i) = datum z i

def gap (z : Data X M) (p : Atom X M → ℝ) :=
  |dot p natural - dot p (randomDraw z.q)|

def edge (up : Bool) (q y : ℝ) := if up then min q y else max 0 (q+y-1)
def target (z : Data X M) (s : Bool) (x : X) (a : Bool) (m : M) :=
  edge (decide (s = a)) (z.q x m) (z.y x a m)

def endpoint (z : Data X M) (s : Bool) :=
  ∑ x, ∑ m, (z.weight x * target z s x true m - z.weight x * target z s x false m)

def substitute (z : Data X M) :=
  ∑ x, ∑ m, z.q x m * (z.weight x * z.y x true m - z.weight x * z.y x false m)
def price (z : Data X M) :=
  max (substitute z - endpoint z false) (endpoint z true - substitute z)


/-- The same observable inputs must identify the substitute, yield
attainable endpoints, and certify uniform accuracy in both directions. -/
def OpenProblem : Prop :=
  ∀ (X M : Type) [Fintype X] [Fintype M] [DecidableEq M] [DecidableEq X]
    (z : Data X M),
    (∀ p, consistent z p → dot p (randomDraw z.q) = substitute z) ∧
    ((∀ p, consistent z p → endpoint z false ≤ dot p natural ∧ dot p natural ≤ endpoint z true) ∧
      ∀ s, ∃ p, consistent z p ∧ dot p natural = endpoint z s) ∧
    IsGreatest {r | ∃ p, consistent z p ∧ gap z p = r} (price z) ∧
    ∀ ε : ℝ, 0 ≤ ε →
      ((∀ p, consistent z p → gap z p ≤ ε) ↔
       ∀ s : Bool, ∃ v : Bool × Moment X M → ℝ, (∀ i, 0 ≤ v i) ∧
         (∀ d, (if s then discrepancy z.q d else -discrepancy z.q d) ≤ ∑ i, rows i d * v i) ∧
         dot v (levels z) ≤ ε)
end Boundless.Curated.CS_H_CI_0075

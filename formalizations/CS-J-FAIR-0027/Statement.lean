import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Fair OP-C8. Sharp two-group transfer bounds for fixed structured
and sequential decision rules under total variation shift.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0027
open Finset
variable {X : Type} [Fintype X]
def UnitScore (f : X → ℝ) := ∀ x, f x ∈ Set.Icc (0:ℝ) 1
def Law (p : X → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def tv (p q : X → ℝ) := 1 - ∑ i, min (p i) (q i)
def Close (P Q : X → X → ℝ) (d : ℝ) :=
  ∀ x, Law (P x) ∧ Law (Q x) ∧ tv (P x) (Q x) ≤ d
def V (P : X → X → ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0, x => f x
  | n+1, x => ∑ y, P x y * V P f n y
def radius (n : ℕ) (d : ℝ) := 1 - (1-d)^n

def regression (r : X → ℝ) : Set (X → ℝ) :=
  {f | ∃ t : ℝ, f = fun i => if t < r i then 1 else 0}

def exposure {m : ℕ} (π : X → Equiv.Perm (Fin m)) (i : X → Fin m)
    (v : Fin m → ℝ) : Set (X → ℝ) :=
  {fun x => v (π x (i x))}

def clustering {m : ℕ} (c : X → Fin m) : Set (X → ℝ) :=
  {f | ∃ s : Finset (Fin m), f = fun i => if c i ∈ s then 1 else 0}

def residual {m l : ℕ} (z : X → Fin m → ℝ)
    (C : (Fin m → ℝ) → Fin l → ℝ) (D : (Fin l → ℝ) → Fin m → ℝ) (x : X) :=
  ∑ i, (z x i - D (C (z x)) i)^2

inductive Task (X : Type) : Set (X → ℝ) → Prop where
  | reg (r : X → ℝ) : Task X (regression r)
  | rank {m : ℕ} (π : X → Equiv.Perm (Fin m)) (i : X → Fin m) (v : Fin m → ℝ)
      (hv : UnitScore v) : Task X (exposure π i v)
  | cluster {m : ℕ} (c : X → Fin m) : Task X (clustering c)
  | reduce {m l : ℕ} (z : X → Fin m → ℝ)
      (C : (Fin m → ℝ) → Fin l → ℝ) (D : (Fin l → ℝ) → Fin m → ℝ)
      (hl : l < m) (hb : ∀ x, residual z C D x ≤ 1) : Task X {residual z C D}

def scores (A : Set (X → ℝ)) (p r : X → ℝ) : Set ℝ :=
  insert 0 ((fun f => |(∑ i, p i * f i) - (∑ i, r i * f i)|) '' A)
def gap (A : Set (X → ℝ)) (p r : X → ℝ) := sSup (scores A p r)

def Tight (A : Set (Bool → ℝ)) (d e : ℝ) :=
  Task Bool A ∧ ∃ p q s : Bool → ℝ, Law p ∧ Law q ∧ Law s ∧ tv p q ≤ d ∧ tv p s ≤ e ∧
    gap A p p = 0 ∧ gap A q s = min 1 (d+e)

def AllTight (d e : ℝ) :=
  (∃ r, Tight (regression r) d e) ∧
  (∃ (π : Bool → Equiv.Perm (Fin 2)) (i : Bool → Fin 2) (v : Fin 2 → ℝ),
    UnitScore v ∧ Tight (exposure π i v) d e) ∧
  (∃ c : Bool → Fin 2, Tight (clustering c) d e) ∧
  (∃ (z : Bool → Fin 2 → ℝ) (C : (Fin 2 → ℝ) → Fin 1 → ℝ)
     (D : (Fin 1 → ℝ) → Fin 2 → ℝ), (∀ x, residual z C D x ≤ 1) ∧
       Tight {residual z C D} d e)

/-- Group laws p,r before the shift and q,s after it. The family
of tests is fixed across both groups and environments. -/
def Structured : Prop :=
  ∀ (X : Type) [Fintype X] (A : Set (X → ℝ)) (p q r s : X → ℝ) (d e : ℝ),
    Task X A → Law p → Law q → Law r → Law s →
    d ∈ Set.Icc (0:ℝ) 1 → e ∈ Set.Icc (0:ℝ) 1 → tv p q ≤ d → tv r s ≤ e →
    |gap A q s - gap A p r| ≤ min 1 (d+e)

/-- P,R are source kernels and Q,S are target kernels. -/
def Sequential : Prop :=
  ∀ (X : Type) [Fintype X] (P Q R S : X → X → ℝ) (f g : X → ℝ) (d e : ℝ),
    Close P Q d → Close R S e → d ∈ Set.Icc (0:ℝ) 1 → e ∈ Set.Icc (0:ℝ) 1 →
    UnitScore f → UnitScore g → ∀ (n : ℕ) (x y : X),
    abs (|V Q f n x - V S g n y| - |V P f n x - V R g n y|) ≤
      min 1 (radius n d + radius n e)

def ExactSequential (d e : ℝ) (n : ℕ) : Prop :=
  ∃ (P Q R S : Option Bool → Option Bool → ℝ) (f g : Option Bool → ℝ),
    Close P Q d ∧ Close R S e ∧ UnitScore f ∧ UnitScore g ∧
    V P f n none = V R g n none ∧
    |V Q f n none - V S g n none| = min 1 (radius n d + radius n e)

def OpenProblem : Prop :=
  Structured ∧ Sequential ∧
  ∀ d e : ℝ, d ∈ Set.Icc (0:ℝ) 1 → e ∈ Set.Icc (0:ℝ) 1 →
    AllTight d e ∧ ∀ n : ℕ, ExactSequential d e n

end Boundless.Curated.CS_J_FAIR_0027

import Init

/-!
CS-H-CI-0089, C11. Joint rates for paired text interventions with two validation designs.
Bin Huang (@benny108), assisted by OpenAI Codex. Source and conventions in README.md.
-/
namespace Boundless.Curated.CS_H_CI_0089

def unitRange (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1
def dist (x y : Rat) : Rat := if x ≤ y then y-x else x-y
def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum

/-- Two text interventions per context. g estimates the manipulated feature,
h estimates the common background. The annotator scores both rendered arms. -/
structure Panel (n : Nat) where
  text : Fin n → Bool → String
  g : String → Rat
  h : String → Rat
  label : Fin n → Bool → Rat

structure World (n : Nat) extends Panel n where
  feature : String → Rat
  background : String → Rat
  response : Fin n → Rat → Rat → Rat

variable {n : Nat}
def gold (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.feature (w.text i t)) (w.background (w.text i false))

def rendered (w : World n) (i : Fin n) (t : Bool) :=
  w.response i (w.g (w.text i t)) (w.h (w.text i false))

def effect (w : World n) :=
  total (fun i => gold w i true - gold w i false) / (n : Rat)

/-- Budgets are total absolute errors per arm. No independence of the
representation and annotation errors is imposed. -/
def admissible (w : World n) (G H A : Nat) : Prop :=
  (∀ i x y, unitRange x → unitRange y → unitRange (w.response i x y)) ∧
  (∀ i x y u v, unitRange x → unitRange y → unitRange u → unitRange v →
    dist (w.response i x y) (w.response i u v) ≤ dist x u + dist y v) ∧
  (∀ i, w.text i false ≠ w.text i true ∧
    w.background (w.text i false) = w.background (w.text i true) ∧
    w.h (w.text i false) = w.h (w.text i true)) ∧
  (∀ i t, unitRange (w.feature (w.text i t)) ∧ unitRange (w.g (w.text i t)) ∧
    unitRange (w.background (w.text i t)) ∧ unitRange (w.h (w.text i t)) ∧
    unitRange (w.label i t)) ∧
  (∀ t, total (fun i => dist (w.feature (w.text i t)) (w.g (w.text i t))) ≤ (G : Rat)) ∧
  total (fun i => dist (w.background (w.text i false)) (w.h (w.text i false))) ≤ (H : Rat) ∧
  (∀ t, total (fun i => dist (rendered w i t) (w.label i t)) ≤ (A : Rat))

inductive Design where
  | annotation
  | joint

structure Reply where
  checked : Bool → Rat
  validation : Option ((Bool → Rat) × Rat × (Bool → Rat))

def answer (w : World n) (d : Design) (i : Fin n) : Reply :=
  ⟨rendered w i, match d with
    | .annotation => none
    | .joint => some (fun t => w.feature (w.text i t), w.background (w.text i false), gold w i)⟩

/-- A policy may stop early or choose another context after seeing the reply. -/
inductive Plan (n : Nat) : Nat → Type where
  | stop {m : Nat} : Rat → Plan n m
  | ask {m : Nat} : Fin n → (Reply → Plan n m) → Plan n (m+1)

def run (w : World n) (d : Design) : {m : Nat} → Plan n m → Rat
  | _, .stop y => y
  | _, .ask i next => run w d (next (answer w d i))

/-- A uniform finite seed with arbitrary positive support, independent of the world. -/
structure Estimator (n m : Nat) where
  seeds : Nat
  positive : 0 < seeds
  choose : Panel n → Fin seeds → Plan n m

def risk {m : Nat} (d : Design) (e : Estimator n m) (w : World n) :=
  total (fun j => (run w d (e.choose w.toPanel j) - effect w)^2) / (e.seeds : Rat)

def auditRate (n m b : Nat) : Rat :=
  ((b : Rat)/n)^2 * (1 - (m : Rat)/n) / (1 + (m : Rat)*b/n)

def matchesRate (n m G H A : Nat) (d : Design) (r c C : Rat) : Prop :=
  (∃ e : Estimator n m, ∀ w : World n, admissible w G H A → risk d e w ≤ C*r) ∧
  (∀ e : Estimator n m, ∃ w : World n, admissible w G H A ∧ c*r ≤ risk d e w)

/-- Uniform constants for both validation designs, including zero error,
no validation and complete validation. -/
def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ n m G H A : Nat, 2 ≤ n → m ≤ n → G+H+A ≤ n →
    matchesRate n m G H A .joint (auditRate n m (G+H+A)) c C ∧
    matchesRate n m G H A .annotation
      ((((G : Rat)+H)/n)^2 + auditRate n m A) c C

end Boundless.Curated.CS_H_CI_0089

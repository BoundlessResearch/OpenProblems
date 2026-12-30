import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.LocallyConvex.Separation
/-! Fair OP-B2. Exact finite-sample joint error under demographic parity.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0019
open Set Finset
variable {U K : Type} [Fintype K]

def lin (a x : K → ℝ) := ∑ k, a k*x k

def test (a : U → K → ℝ) (b : U → ℝ) :=
  ∀ J : Finset U, J.card ≤ Fintype.card K + 1 → ∀ z : J → ℝ, (∀ i, 0 ≤ z i) →
    (∑ k, min 0 (∑ i : J, z i*a i.val k)) ≤ ∑ i : J, z i*b i.val

abbrev Pop (K : Type) := Bool → K → Bool → ℝ
def valid (P : Pop K) := (∀ a k y, 0 ≤ P a k y) ∧
  ∀ a, ∑ k, (P a k false + P a k true) = 1
def rate (P : Pop K) (a : Bool) := ∑ k, P a k true
def marginal (P : Pop K) (a : Bool) (k : K) := P a k false + P a k true
def joint (P : Pop K) (x : K → ℝ) :=
  ∑ a, ∑ k, (P a k false * x k + P a k true * (1-x k))
def gap (P : Pop K) (x : K → ℝ) :=
  lin (marginal P true) x - lin (marginal P false) x

variable {S : Type} [Fintype S]
abbrev Data (S : Type) (n : ℕ) := Fin n → S
def iid (n : ℕ) (p : S → ℝ) (s : Data S n) := ∏ i, p (s i)
def fair {T : Type} (P : Pop K) (q : T → ℝ) (e : ℝ) (x : T × K → ℝ) :=
  ∀ s, q s * |gap P (fun k => x (s,k))| ≤ q s * e
def risk {T : Type} [Fintype T] (P : Pop K) (q : T → ℝ) (x : T × K → ℝ) :=
  ∑ s, q s * joint P (fun k => x (s,k))

namespace Model
variable (P : U → Pop K) (D : U → S → ℝ) (n : ℕ) (e R : U → ℝ)

def possible := ∃ x ∈ Icc (0 : Data S n × K → ℝ) 1,
  ∀ u, fair (P u) (iid n (D u)) (e u) x ∧ risk (P u) (iid n (D u)) x ≤ R u

def base (p : Pop K) := rate p false + rate p true
def slope (p : Pop K) (k : K) :=
  (p false k false - p false k true) + (p true k false - p true k true)
abbrev Row (U S : Type) (n : ℕ) := U ⊕ (U × Data S n × Bool)

open scoped Classical in
def coeff : Row U S n → Data S n × K → ℝ
  | .inl u, j => iid n (D u) j.1 * slope (P u) j.2
  | .inr (u,s,b), j => if j.1 = s then
      (if b then 1 else -1) * iid n (D u) s *
        (marginal (P u) true j.2 - marginal (P u) false j.2) else 0

def rhs : Row U S n → ℝ
  | .inl u => R u - base (P u)
  | .inr (u,s,_) => iid n (D u) s * e u

end Model

namespace Signal
abbrev Cell := Bool × Option Bool
def pop (d : ℝ) (u : Bool) : Pop Cell := fun a k y =>
  if k.1 = a then
    match k.2 with
    | none => if y = a then d else 0
    | some i => if y = (i == u) then (1-d)/2 else 0
  else 0

def train (d : ℝ) (u : Bool) (j : Option Bool) :=
  match j with
  | none => d
  | some v => if v = u then 1-d else 0

def value (d : ℝ) (n : ℕ) := d + (1-2*d)*d^n

def report (k : Cell) (y : Bool) := k.2.map (fun i => if y then i else !i)

end Signal

/-- Exact joint-error budgets for n independent observations under
population demographic parity on every sample of positive mass.
The final clause gives an attained finite-n correction to the base-rate
gap in a supervised family with a shared uninformative cell. -/
def OpenProblem : Prop :=
  (∀ (U K S : Type) [Fintype K] [Fintype S] (P : U → Pop K) (D : U → S → ℝ)
    (n : ℕ) (e R : U → ℝ), (∀ u, valid (P u)) →
    (∀ u, (∀ i, 0 ≤ D u i) ∧ ∑ i, D u i = 1) →
    (Model.possible P D n e R ↔ test (Model.coeff P D n) (Model.rhs P D n e R)) ∧
    (Model.possible P D n e R →
      ∀ u, |rate (P u) true - rate (P u) false| - e u ≤ R u)) ∧
  (∀ d : ℝ, 0 ≤ d → d ≤ 1/2 →
    (∀ u, valid (Signal.pop d u) ∧ (∀ i, 0 ≤ Signal.train d u i) ∧
      (∑ i, Signal.train d u i) = 1 ∧
      rate (Signal.pop d u) true - rate (Signal.pop d u) false = d) ∧
    (∀ u a j, (∑ k, ∑ y, if Signal.report k y = j then Signal.pop d u a k y else 0)
        = Signal.train d u j) ∧
    ∀ n : ℕ, ∀ r : ℝ,
      Model.possible (Signal.pop d) (Signal.train d) n (fun _ => 0) (fun _ => r) ↔
        Signal.value d n ≤ r)

end Boundless.Curated.CS_J_FAIR_0019

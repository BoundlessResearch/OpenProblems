import Init

/-!
CS-H-CI-0086 (A28). Two independent samples linked by a text dictionary.
Bin Huang (@benny108), with OpenAI Codex assistance. See README.md for provenance.
-/
namespace Boundless.Curated.CS_H_CI_0086

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def gap (x y : Rat) := if x ≤ y then y-x else x-y
def mean {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum / (n : Rat)
def arm (b : Bool) : Rat := if b then 1 else 0

/-- A public pair per context, with a latent text-to-treatment dictionary.
The coordinate maps describe what was actually rendered. -/
structure World (n : Nat) where
  text : Fin n → Bool → String
  label : String → Bool
  g : String → Rat
  h : String → Rat
  context : Fin n → Rat
  response : Fin n → Rat → Rat → Rat

def valid {n : Nat} (w : World n) (G H : Rat) : Prop :=
  (∀ i, w.label (w.text i false) ≠ w.label (w.text i true)) ∧
  (∀ i, unit (w.context i)) ∧
  (∀ i b, unit (w.g (w.text i b)) ∧ unit (w.h (w.text i b))) ∧
  (∀ i x y, unit x → unit y → unit (w.response i x y)) ∧
  (∀ i x y u v, unit x → unit y → unit u → unit v →
    gap (w.response i x y) (w.response i u v) ≤ gap x u + gap y v) ∧
  (∀ b, mean (fun i => gap (w.g (w.text i b)) (arm (w.label (w.text i b)))) ≤ G) ∧
  (∀ b, mean (fun i => gap (w.h (w.text i b)) (w.context i)) ≤ H)

def effect {n : Nat} (w : World n) :=
  mean fun i => w.response i 1 (w.context i) - w.response i 0 (w.context i)

structure Data (n : Nat) where
  text : Fin n → Bool → String
  training : Fin n → Option (Bool → Bool)
  outcomes : Fin n → Option (Bool → Rat)

abbrev Mask (n : Nat) := Fin n → Bool

def observe {n : Nat} (w : World n) (a b : Mask n) : Data n where
  text := w.text
  training i := if a i then some (fun j => w.label (w.text i j)) else none
  outcomes i := if b i then some (fun j =>
    let s := w.text i j
    w.response i (w.g s) (w.h s)) else none

def integrate {n : Nat} (p : Rat) (f : Mask n → Rat) :
    List (Fin n) → Mask n → Rat
  | [], a => f a
  | i::is, a =>
    p * integrate p f is (fun j => if j=i then true else a j) +
    (1-p) * integrate p f is (fun j => if j=i then false else a j)

def expect {n : Nat} (p : Rat) (f : Mask n → Rat) :=
  integrate p f (List.finRange n) (fun _ => false)

def risk {n : Nat} (p q : Rat) (e : Data n → Rat) (w : World n) :=
  expect p fun a => expect q fun b => (e (observe w a b) - effect w)^2

def rate (n : Nat) (p q G H : Rat) :=
  (G+H)^2 + (1-p*q)/(1+(n:Rat)*p*q)

/-- Uniform two-sided minimax MSE, including full coverage and no overlap. -/
def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
  ∀ (n : Nat) (p q G H : Rat), 0 < n → unit p → unit q → unit G → unit H →
    (∃ e : Data n → Rat, ∀ w, valid w G H → risk p q e w ≤ C * rate n p q G H) ∧
    (∀ e : Data n → Rat, ∃ w, valid w G H ∧ c * rate n p q G H ≤ risk p q e w)

end Boundless.Curated.CS_H_CI_0086

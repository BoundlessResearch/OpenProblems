import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0019
open Real
namespace StreamDR
noncomputable section
def blend (q u v : ℝ) := (1-q)*u+q*v
def score (q u v a y t : ℝ) := (a-q)*(y-blend q u v)-q*(1-q)*t
def unit (z : ℝ) := 0 ≤ z ∧ z ≤ 1
structure Adaptive (S B : Type) [Fintype B] where
  next : S → B → S
  prob : S → B → ℝ
  nn : ∀ x i, 0 ≤ prob x i
  norm : ∀ x, ∑ i, prob x i = 1
  a : S → B → ℝ
  y : S → B → ℝ
  q : S → ℝ
  u : S → ℝ
  v : S → ℝ
  p : S → ℝ
  b : S → ℝ
  c : S → ℝ
  s : S → ℝ
  act : ∀ x i, unit (a x i)
  outcome : ∀ x i, unit (y x i)
  propensity : ∀ x, unit (q x)
  treated : ∀ x, unit (u x)
  control : ∀ x, unit (v x)
  bet : ∀ x, -1 ≤ 2*s x ∧ 2*s x ≤ 1
  either : ∀ x, p x=q x ∨ (u x=b x ∧ v x=c x)
  treatment : ∀ x, ∑ i, prob x i * a x i = p x
  first : ∀ x, ∑ i, prob x i * (a x i*y x i) = p x*b x
  second : ∀ x, ∑ i, prob x i * y x i = p x*b x+(1-p x)*c x
variable {S B C : Type} [Fintype B] [Fintype C]
structure Population (S B C : Type) [Fintype B] [Fintype C] where
  arm : C → Adaptive S B
  mass : S → C → ℝ
  nn : ∀ x j, 0 ≤ mass x j
  norm : ∀ x, ∑ j, mass x j = 1
  rate : S → ℝ
  equalized : ∀ x j, (arm j).s x * ((arm j).q x*(1-(arm j).q x)) = rate x
def mean (P : Population S B C) (x : S) :=
  ∑ j, P.mass x j * ((P.arm j).b x - (P.arm j).c x)

def inc (P : Population S B C) (t : ℝ) (x : S) (i : C × B) :=
  let A := P.arm i.1
  A.s x * score (A.q x) (A.u x) (A.v x) (A.a x i.2) (A.y x i.2) t
def cross (P : Population S B C) (t : ℝ) : ℕ → S → ℝ → ℝ → ℝ
  | 0, _, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else 0
  | n+1, x, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else
      ∑ i : C × B, P.mass x i.1 * (P.arm i.1).prob x i.2 *
        cross P t n ((P.arm i.1).next x i.2) (w*(1+inc P t x i)) (v*(1-inc P t x i))
inductive Run : ℝ → ℝ → ℝ → Prop
| start : Run 0 0 0
| step {H R V : ℝ} (prev : Run H R V) (h D a : ℝ)
    (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) (small : D ≤ 2*√(1+(H+h^2)))
    (cost : (|a|+h^2/D)^2 ≤ 4*h^2/D^2) :
    Run (H+h^2) (R+h^2/D) (V+(|a|+h^2/D)^2)
end
end StreamDR
open StreamDR
def OpenProblem : Prop :=
  (∀ {S B C : Type} [Fintype B] [Fintype C] (P : Population S B C)
    (t : ℝ), -1 ≤ t ∧ t ≤ 1 → (∀ x, mean P x = t) → ∀ x,
    (∑ i : C × B, P.mass x i.1 * (P.arm i.1).prob x i.2 * inc P t x i) = 0 ∧
    (∀ i, -1 ≤ inc P t x i ∧ inc P t x i ≤ 1) ∧
    ∀ n, cross P t n x 1 1 ≤ 1/20) ∧
  (∀ {I : Type} [Fintype I] (a r v : I → ℝ) (t : ℝ) (_p : 0 < ∑ i, r i)
    (_l : ∀ i, -(1/2:ℝ) ≤ a i-r i*t) (_u : ∀ i, a i-r i*t ≤ 1/2)
    (_b : ∀ i, (a i-r i*t)^2 ≤ v i)
    (_hp : ∏ i, (1+(a i-r i*t)) < 40) (_hm : ∏ i, (1+ -(a i-r i*t)) < 40),
    ((∑ i, a i)-(4+2*∑ i, v i))/(∑ i, r i) ≤ t ∧
    t ≤ ((∑ i, a i)+(4+2*∑ i, v i))/(∑ i, r i)) ∧
  (∀ {H R V : ℝ} (_run : Run H R V) (h D q u v a y : ℝ)
    (_ph : 0 < h) (_low : h ≤ q*(1-q)) (_hq : unit q) (_hu : unit u)
    (_hv : unit v) (_ha : unit a) (_hy : unit y)
    (_one : 1 ≤ D) (_fits : H+h^2 ≤ D^2) (_least : D = 1 ∨ (D/2)^2 < H+h^2),
    let r := h^2/D
    let s := r/(q*(1-q))
    let z := s*((a-q)*(y-blend q u v))
    0 < s ∧ s ≤ 1/4 ∧ s*(q*(1-q)) = r ∧ |z|+r ≤ 1/2 ∧
      Run (H+h^2) (R+r) (V+(|z|+r)^2)) ∧
  (∀ {H R V : ℝ} (_run : Run H R V) (_large : 1 ≤ H)
    (eps : ℝ) (_pe : 0 < eps) (_info : (272/eps)^4 ≤ 1+H),
    0 < R ∧ (4+2*V)/R ≤ eps)
end Boundless.Curated.CS_H_CI_0019

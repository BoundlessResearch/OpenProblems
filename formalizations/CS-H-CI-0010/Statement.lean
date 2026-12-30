import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Boundless.Curated.CS_H_CI_0010
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
def rate (n : ℕ) (t : ℝ) := min 1 (1/((n:ℝ)*t))
variable {Ω : Type} [Fintype Ω]
variable {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
def freq (B : Ω → ℝ) (x : Fin n → Ω) := (∑ i, B (x i)) / n
end
end Clip
namespace Survival
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def adaptiveMean (r : ℝ) (Z : Ω → ℝ) (x : Fin n → Ω) :=
  if (n:ℝ)*r ≤ 1 then 0 else freq Z x
end
end Survival
namespace Survival
open Clip
noncomputable section
inductive Endpoint | rmst | surv | cif
abbrev Path := Bool × ℝ × Bool
abbrev Record := Bool × ℝ × Option Bool
def duration (z : Path) := min z.2.1 1
def visible (z : Path) : Record :=
  (z.1,duration z,if z.2.1 ≤ 1 then some z.2.2 else none)
def observe (z : Path) (c : ℝ) : Record :=
  if duration z ≤ c then visible z else (z.1,c,none)
def value (e : Endpoint) (o : Record) : ℝ :=
  match e with
  | .rmst => o.2.1
  | .surv => if o.2.2 = none then 1 else 0
  | .cif => if o.2.2 = some true then 1 else 0
def signed (e : Endpoint) (o : Record) :=
  (if o.1 then (2:ℝ) else -2)*value e o
def weighted (e : Endpoint) (G : Bool → ℝ → ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else signed e o / G o.1 o.2.1
variable {Ω : Type} [Fintype Ω]
structure Model (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  path : Ω → Path
  censor : Ω → ℝ
  nn : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1
  time : ∀ i, 0 ≤ (path i).2.1
  nonneg : ∀ i, 0 ≤ censor i
  fair : ∑ i, p i * (if (path i).1 then 1 else 0) = 1/2
def calibrated (M : Model Ω) (G : Bool → ℝ → ℝ) (r : ℝ) :=
  (∀ i, r ≤ G (M.path i).1 (duration (M.path i))) ∧
  ∀ f : Path → ℝ, (∑ i, M.p i * (if duration (M.path i) ≤ M.censor i then f (M.path i) else 0)) =
    ∑ i, M.p i * (G (M.path i).1 (duration (M.path i)) * f (M.path i))
def target (M : Model Ω) (e : Endpoint) := ∑ i, M.p i * signed e (visible (M.path i))
def data (M : Model Ω) (i : Ω) := observe (M.path i) (M.censor i)
def risk (M : Model Ω) (e : Endpoint) (n : ℕ) (g : (Fin n → Record) → ℝ) :=
  err (draws n M.p) (fun x => g (data M ∘ x)) (target M e)
abbrev Atom := Bool × Bool × Bool
def weight (r : ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else 1/r
def ipcw (G : Bool → ℝ → ℝ) (o : Record) :=
  if o.2.1 < 1 ∧ o.2.2 = none then 0 else 1/G o.1 o.2.1
end
end Survival
open Clip Survival
/-- A21. Finite-support censoring with known observation probabilities. -/
def OpenProblem : Prop :=
  (∀ {Ω : Type} [Fintype Ω] (M : Model Ω) (e : Endpoint) (n : ℕ) (_hn : 0 < n)
    (G : Bool → ℝ → ℝ) (r : ℝ) (_hr : 0 < r) (_h : calibrated M G r),
    risk M e n (adaptiveMean r (weighted e G)) ≤ 4*rate n r) ∧
  (∀ (e : Endpoint) (n : ℕ) (_hn : 0 < n) (r : ℝ) (_hr : 0 < r) (_hu : r ≤ 1)
    (g : (Fin n → Record) → ℝ),
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧ rate n r/512 ≤ risk M e n g) ∧
  (∀ (r : ℝ) (_hr : 0 < r) (_hu : r ≤ 1),
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧
    (∑ i, M.p i * weight r (data M i)) = 1 ∧
    (∑ i, M.p i * (weight r (data M i)-1)^2) = 1/r-1) ∧
  (∀ {Ω : Type} [Fintype Ω] (M : Model Ω) (G : Bool → ℝ → ℝ) (r : ℝ) (_hr : 0 < r)
    (_h : calibrated M G r),
    (∑ i, M.p i * ipcw G (data M i)) = 1 ∧
    (∑ i, M.p i * (ipcw G (data M i)-1)^2) =
      (∑ i, M.p i * (1/G (M.path i).1 (duration (M.path i)))) - 1 ∧
    (∑ i, M.p i * (ipcw G (data M i)-1)^2) ≤ 1/r-1)
end Boundless.Curated.CS_H_CI_0010

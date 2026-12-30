import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.LocallyConvex.Separation

/-! Causal A2. Outcome bridge estimation and estimation of its standardized
treatment contrast. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0108
open Set Finset
variable {U S K : Type} [Fintype S] [Fintype K]

def risk (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ)
    (x : S × K → ℝ) (u : U) :=
  ∑ j : S × K, L u j.1 * w j.2 * (x j - t u j.2)^2

def feasible (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (r : ℝ) : Prop :=
  ∃ x, ∀ u, risk L w t x u ≤ r

def post (L : U → S → ℝ) (t : U → K → ℝ) (J : Finset U) (a : J → ℝ)
    (j : S × K) :=
  (∑ i : J, a i * L i.val j.1 * t i.val j.2) / ∑ i : J, a i * L i.val j.1

def profile (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (r : ℝ) : Prop :=
  ∀ J : Finset U, J.card ≤ Fintype.card S * Fintype.card K + 1 →
    ∀ a : J → ℝ, (∀ i, 0 ≤ a i) →
      (∑ i : J, a i * risk L w t (post L t J a) i.val) ≤ ∑ i : J, a i * r

abbrev Row (Z W Y : Type) := Bool × Z × W × Y

structure Model (U Z W Y : Type) [Fintype Z] [Fintype W] [Fintype Y] where
  p : U → Row Z W Y → ℝ
  y : Y → ℝ
  h : U → Bool × W → ℝ
  nonneg : ∀ u x, 0 ≤ p u x
  total : ∀ u, ∑ x, p u x = 1
  bound : ℝ
  b0 : 0 ≤ bound
  bh : ∀ u k, |h u k| ≤ bound
  moment : ∀ u a z, ∑ i : W × Y, p u (a,z,i) * (y i.2 - h u (a,i.1)) = 0
  unique : ∀ u (f : Bool × W → ℝ),
    (∀ a z, ∑ i : W × Y, p u (a,z,i) * (y i.2 - f (a,i.1)) = 0) → f = h u

namespace Model
variable {Z W Y : Type} [Fintype Z] [Fintype W] [Fintype Y] (M : Model U Z W Y)
def sample (n : ℕ) (u : U) (s : Fin n → Row Z W Y) := ∏ i, M.p u (s i)
def ate (u : U) (_ : Unit) :=
  ∑ x, M.p u x * (M.h u (true,x.2.2.1) - M.h u (false,x.2.2.1))

def comparison (n : ℕ) (w : Bool × W → ℝ) (c : ℝ) : Prop :=
  ∀ r, feasible (M.sample n) w M.h r → feasible (M.sample n) (fun _ => 1) M.ate (c*r)

def test (n : ℕ) (w : Bool × W → ℝ) (c : ℝ) : Prop :=
  ∀ r, profile (M.sample n) w M.h r → profile (M.sample n) (fun _ => 1) M.ate (c*r)

def rates (n : ℕ) (w : Bool × W → ℝ) : Prop :=
  (∀ r, feasible (M.sample n) w M.h r ↔ profile (M.sample n) w M.h r) ∧
  (∀ r, feasible (M.sample n) (fun _ => 1) M.ate r ↔
    profile (M.sample n) (fun _ => 1) M.ate r) ∧
  (∀ c, M.comparison n w c ↔ M.test n w c)

end Model

namespace Reveal

def sign (b : Bool) : ℝ := if b then 1 else -1
abbrev Report := Option Bool × Option Bool

def loss (w d v : K → ℝ) (x : Report → K → ℝ) (s t : Bool) (z : Report) :=
  ∑ k, w k * (x z k - (d k * sign s + v k * sign t))^2

def err (w d v : K → ℝ) (a b : ℝ) (x : Report → K → ℝ) (s t : Bool) :=
  a * loss w d v x s t (none,some t) + b * loss w d v x s t (some s,none) +
    (1-a-b) * loss w d v x s t (some s,some t)

def value (w d v : K → ℝ) (a b : ℝ) :=
  a*(∑ k, w k*(d k)^2) + b*(∑ k, w k*(v k)^2)

def optimum (w d v : K → ℝ) (a b R : ℝ) : Prop :=
  (∃ x, ∀ s t, err w d v a b x s t ≤ R) ∧
  (∀ x, ∃ s t, R ≤ err w d v a b x s t)

def level (p : ℝ) (i : Bool × Bool) := sign i.1 * (1-p)/2
def slope (i : Bool × Bool) := sign i.1 * sign i.2

def paired (p m : ℝ) (n : ℕ) : Prop :=
  optimum (fun _ => 1) (level p) slope
    (p^n) ((1-p)^n) ((1-p)^2*p^n + 4*(1-p)^n) ∧
  optimum (fun _ : Unit => (1:ℝ)) (fun _ => 1-p) (fun _ => 2*p*m)
    (p^n) ((1-p)^n) ((1-p)^2*p^n + 4*p^2*m^2*(1-p)^n)

def coin (m : ℝ) (i : Bool) := (1 + sign i * m)/2
def kernel (p : ℝ) (z : Bool) := coin (p * sign z)
def h (p : ℝ) (s t : Bool) (i : Bool × Bool) := level p i * sign s + slope i * sign t
def response (p : ℝ) (s t a z : Bool) :=
  (1-p)*(sign a * sign s/2) + p*(sign a * sign z * sign t)

def solves (p : ℝ) (s t : Bool) (f : Bool × Bool → ℝ) :=
  ∀ a z, ∑ w, kernel p z w * f (a,w) = response p s t a z

def binary (p m : ℝ) : Prop :=
  (∀ w, ∑ z, coin m z * kernel p z w = coin (p*m) w) ∧
  ∀ s t, (∀ f, solves p s t f ↔ f = h p s t) ∧
    (∑ w, coin (p*m) w * (h p s t (true,w) - h p s t (false,w))) =
      (1-p)*sign s + (2*p*m)*sign t

open Filter Topology
def ratio (p m : ℝ) (n : ℕ) :=
  ((1-p)^2*p^n + 4*p^2*m^2*(1-p)^n) / ((1-p)^2*p^n + 4*(1-p)^n)

def limit (p m : ℝ) :=
  if p < 1/2 then p^2*m^2 else
    if 1/2 < p then 1 else ((1-p)^2+4*p^2*m^2)/((1-p)^2+4)

end Reveal

/-- Exact finite-sample comparison for every bounded, identified table model.
The second clause records an explicit binary family and its reduced experiment. -/
def OpenProblem : Prop :=
  (∀ (U Z W Y : Type) [Fintype Z] [Fintype W] [Fintype Y] (M : Model U Z W Y)
    (n : ℕ) (w : Bool × W → ℝ), (∀ k, 0 < w k) → M.rates n w) ∧
  (∀ p m : ℝ, p ∈ Ioo (0:ℝ) 1 → m ∈ Ioo (-1:ℝ) 1 →
    Reveal.binary p m ∧ (∀ n : ℕ, 1 ≤ n → Reveal.paired p m n) ∧
    Filter.Tendsto (Reveal.ratio p m) Filter.atTop (nhds (Reveal.limit p m)))

end Boundless.Curated.CS_H_CI_0108

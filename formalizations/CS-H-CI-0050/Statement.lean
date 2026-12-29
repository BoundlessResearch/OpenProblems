import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.LocallyConvex.Separation

/-! Causal B4. Finite-sample Hausdorff risk for identified intervals.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0050
open Set Finset
variable {U S K : Type} [Fintype S] [Fintype K]

def risk (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ)
    (x : S × K → ℝ) (u : U) :=
  ∑ j : S × K, L u j.1 * w j.2 * |x j - t u j.2|

def feasible (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (r : ℝ) : Prop :=
  ∃ x, ∀ u, risk L w t x u ≤ r

/-- Finite-prior test. Each sample and each coordinate can choose its own
support point. The prior is shared by all cells. -/
def profile (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (r : ℝ) : Prop :=
  ∀ J : Finset U, J.Nonempty → J.card ≤ Fintype.card S * Fintype.card K + 1 →
    ∀ a : J → ℝ, (∀ i, 0 ≤ a i) → ∃ pick : S × K → J,
      (∑ i : J, a i * risk L w t (fun j => t (pick j).val j.2) i.val) ≤ ∑ i : J, a i * r


def band (c d : ℝ) := Set.Icc (c-d) (c+d)
def covers (A B : Set ℝ) (e : ℝ) := ∀ x ∈ A, ∃ y ∈ B, |x-y| ≤ e
def near (A B : Set ℝ) (e : ℝ) := covers A B e ∧ covers B A e

def fat (A : Set ℝ) (r : ℝ) : Set ℝ := {x | ∃ y ∈ A, |x-y| ≤ r}
def common (T : U → Set ℝ) (b : U → S → ℝ) (s : S) := ⋂ u, fat (T u) (b u s)

def budget (L : U → S → ℝ) (r : ℝ) (b : U → S → ℝ) : Prop :=
  (∀ u s, 0 ≤ b u s) ∧ (∀ u, ∑ s, L u s * b u s ≤ r)

/-- Each b u s bounds both directed distances between truth and report. -/
def possible (L : U → S → ℝ) (T : U → Set ℝ) (r : ℝ) : Prop :=
  ∃ (A : S → Set ℝ) (b : U → S → ℝ), budget L r b ∧
    (∀ s, (A s).Nonempty ∧ IsCompact (A s)) ∧ ∀ u s, near (T u) (A s) (b u s)

def geometric (L : U → S → ℝ) (T : U → Set ℝ) (r : ℝ) : Prop :=
  ∃ b, budget L r b ∧ ∀ u s, T u ⊆ fat (common T b s) (b u s)


def target (c d : U → ℝ) (u : U) (i : Bool) := if i then d u else c u
def intervals (c d : U → ℝ) (u : U) := band (c u) (d u)


namespace Example
abbrev State := Bool × Bool
def sign (i : Bool) : ℝ := if i then 1 else -1
def center (corners : Bool) (a : ℝ) (i : State) :=
  if corners || i.1 then a * sign i.2 else 0
def radius (corners : Bool) (a : ℝ) (i : State) :=
  a + (if corners then a * sign i.1 else if i.1 then 0 else a * sign i.2)
def law (q : ℝ) (i : State) (j : Option State) :=
  match j with
  | none => q
  | some k => if k=i then 1-q else 0
def worst (corners : Bool) (a : ℝ) (w : Bool → ℝ) :=
  a * (if corners then w false + w true else max (w false) (w true))

def bound (corners : Bool) (a q : ℝ) : Prop :=
  (∀ u, 0 ≤ radius corners a u) ∧
  (∀ w : Bool → ℝ, (∀ k, 0 ≤ w k) → ∀ r,
    feasible (law q) w (target (center corners a) (radius corners a)) r ↔
    q * worst corners a w ≤ r) ∧
  (∀ r, possible (law q) (intervals (center corners a) (radius corners a)) r ↔
    q * (if corners then 2*a else a) ≤ r)

end Example

/-- S is the entire finite observation space at a given sample size.
The compact-set test includes disconnected targets. The finite-prior
comparison and matching examples concern bounded intervals. -/
def OpenProblem : Prop :=
  (∀ (U S : Type) [Nonempty U] [Fintype S] (L : U → S → ℝ),
    (∀ u s, 0 ≤ L u s) → (∀ u, ∑ s, L u s = 1) →
    (∀ T : U → Set ℝ, (∀ u, (T u).Nonempty ∧ IsCompact (T u)) →
      ∀ r, possible L T r ↔ geometric L T r) ∧
    (∀ (c d : U → ℝ) (B : ℝ), 0 ≤ B → (∀ u, |c u| ≤ B) →
      (∀ u, 0 ≤ d u) → (∀ u, d u ≤ B) →
      (∀ r, possible L (intervals c d) r ↔ profile L (fun _ => 1) (target c d) r) ∧
      (∀ w : Bool → ℝ, (∀ k, 0 ≤ w k) → ∀ r,
        feasible L w (target c d) r ↔ profile L w (target c d) r))) ∧
  (∀ c d x y e : ℝ, 0 ≤ d → 0 ≤ y → 0 ≤ e →
     (near (band c d) (band x y) e ↔ |c-x| + |d-y| ≤ e)) ∧
  (∀ (b : Bool) (a q : ℝ), 0 ≤ a → 0 ≤ q → q ≤ 1 → Example.bound b a q)

end Boundless.Curated.CS_H_CI_0050

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0030. Principal effects without principal ignorability.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0030
open Finset

structure Arm where
  yes : ℝ
  no : ℝ

def size (a : Arm) := a.yes + a.no
def valid (a : Arm) := 0 ≤ a.yes ∧ 0 ≤ a.no ∧ 0 < size a ∧ size a ≤ 1

def gap (a b : Arm) := size a + size b - 1

/-- A cell records selected success, selected failure, or nonselection.
The control outcome is complemented so the effect is the sum of two
conditional success probabilities minus one. -/
abbrev Cell := Option Bool

def prob (a : Arm) : Cell → ℝ
  | some true => a.yes
  | some false => a.no
  | none => 1-size a

abbrev Table := Cell → Cell → ℝ

def compatible (a b : Arm) (T : Table) :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j, T i j = prob a i) ∧ (∀ j, ∑ i, T i j = prob b j)

def block (T : Table) := ∑ i : Bool, ∑ j : Bool, T (some i) (some j)
def effect (T : Table) := ((∑ j : Bool, T (some true) (some j)) +
    (∑ i : Bool, T (some i) (some true))) / block T - 1

def identified (a b : Arm) := {v : ℝ | ∃ T, compatible a b T ∧ 0 < block T ∧ effect T = v}

def cap (x m : ℝ) := if m ≤ 0 then (if 0 < x then 1 else 0) else min 1 (x/m)

def high (a b : Arm) := cap a.yes (gap a b) + cap b.yes (gap a b) - 1
def low (a b : Arm) := 1 - cap a.no (gap a b) - cap b.no (gap a b)

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

abbrev Obs := Bool × Cell

def row (a b : Arm) (o : Obs) := prob (if o.1 then b else a) o.2 / 2

def endpoint (a b : Arm) (k : Bool) := if k then high a b else low a b

def risk (n : ℕ) (a b : Arm) (E : (Fin n → Obs) → Bool → ℝ) (k : Bool) :=
  ∑ x, iid n (row a b) x * (E x k - endpoint a b k)^2

def guarantee (n : ℕ) (κ B : ℝ) := ∃ E, ∀ a b, valid a → valid b → κ ≤ gap a b →
  ∀ k, risk n a b E k ≤ B

def rate (n : ℕ) (κ : ℝ) := min 1 (1/((n:ℝ)*κ^2))

/-- Sharp bounds for a binary principal effect under random assignment
without principal ignorability or monotonicity. The designated stratum
has positive mass. The rate is for squared endpoint error, uniformly over
observed margins with a guaranteed overlap of at least κ. -/
def OpenProblem : Prop :=
  (∀ a b, valid a → valid b →
    (identified a b).Nonempty ∧ identified a b = Set.Icc (low a b) (high a b)) ∧
  ∀ n : ℕ, 0 < n →
    (∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      guarantee n κ (64 * rate n κ) ∧
      ∀ B, guarantee n κ B → rate n κ / 8192 ≤ B) ∧
    ∀ B, guarantee n 0 B → 1/8192 ≤ B

end Boundless.Curated.CS_H_CI_0030

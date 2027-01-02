import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0044
namespace Crash
open Finset
variable {I : Type} [DecidableEq I]

-- s contains the pending bit positions. Loss includes unchanged bits
-- and a fixed auxiliary image through the supplied function.
def score (loss : Finset I → ℚ) : ℕ → Finset I → ℚ
  | 0,s => loss s
  | n+1,s => if h : s.Nonempty then
      max (loss s) (s.inf' h fun i => score loss n (s.erase i)) else loss s

def peak (loss : Finset I → ℚ) (s : Finset I) : List I → ℚ
  | [] => loss s
  | i::xs => max (loss s) (peak loss (s.erase i) xs)

def route (s : Finset I) (xs : List I) := xs.Nodup ∧ xs.toFinset = s


def decisionGoal : Prop := ∀ {I : Type} [DecidableEq I] (loss : Finset I → ℚ) (n : ℕ) (s : Finset I) (_len : s.card ≤ n)
    (b : ℚ),
    score loss n s ≤ b ↔ ∃ xs, route s xs ∧ peak loss s xs ≤ b

def optimumGoal : Prop := ∀ {I : Type} [DecidableEq I] (loss : Finset I → ℚ) (s : Finset I),
    ∃ xs, route s xs ∧ peak loss s xs = score loss s.card s ∧
      ∀ ys, route s ys → peak loss s xs ≤ peak loss s ys

def cutGoal : Prop := ∀ {I : Type} [DecidableEq I] (loss : Finset I → ℚ) (s : Finset I) (b : ℚ)
    (inside : Finset I → Prop) (_start : loss s < b → inside s)
    (_stop : ¬ inside ∅)
    (_closed : ∀ x, inside x → ∀ i ∈ x, loss (x.erase i) < b → inside (x.erase i)),
    b ≤ score loss s.card s
end Crash
namespace Capacity
open Finset
variable {I T : Type}

structure Menu (I T : Type) where
  tasks : Finset T
  live : tasks.Nonempty
  next : Finset I → T → Finset (Finset I)
  clears : ∀ s t u, u ∈ next s t → u ⊂ s

def wins (m : Menu I T) : ℕ → Finset I → Prop
  | 0,_ => True
  | n+1,s => ∀ t ∈ m.tasks, ∃ u ∈ m.next s t, wins m n u

def value (m : Menu I T) : ℕ → Finset I → ℕ
  | 0,_ => 0
  | n+1,s => m.tasks.inf' m.live fun t =>
      (m.next s t).sup fun u => value m n u + 1


def optimalGoal : Prop := ∀ {I T : Type} (m : Menu I T) (s : Finset I) (k : ℕ),
    wins m k s ↔ k ≤ value m s.card s

def tightGoal : Prop := ∀ {I T : Type} (m : Menu I T) (_full : ∀ s : Finset I, s.Nonempty →
    ∀ t ∈ m.tasks, ∃ u ∈ m.next s t, u.card+1=s.card) (s : Finset I),
    value m s.card s = s.card
end Capacity
namespace Renewal
open Finset
variable {P : Type}

-- p is a contingent plan for one bounded regenerative cycle.
def residual (s : Finset P) (live : s.Nonempty) (c t : P → ℚ) (g : ℚ) :=
  s.inf' live fun p => c p - g*t p


def rootGoal : Prop := ∀ {P : Type} (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (_pos : ∀ p ∈ s, 0 < t p) (g : ℚ),
    residual s live c t g = 0 ↔
      (∃ p ∈ s, c p/t p = g) ∧ ∀ p ∈ s, g ≤ c p/t p

def existsRateGoal : Prop := ∀ {P : Type} (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (_pos : ∀ p ∈ s, 0 < t p),
    ∃! g, residual s live c t g = 0

def mixtureGoal : Prop := ∀ {P : Type} (s : Finset P) (live : s.Nonempty) (c t : P → ℚ)
    (_pos : ∀ p ∈ s, 0 < t p) (g : ℚ) (_zero : residual s live c t g = 0)
    (w : P → ℚ) (_prob : ∀ p ∈ s, 0 ≤ w p),
    g * (∑ p ∈ s, w p*t p) ≤ ∑ p ∈ s, w p*c p
end Renewal

def OpenProblem : Prop :=
  Crash.decisionGoal ∧
  Crash.optimumGoal ∧
  Crash.cutGoal ∧
  Capacity.optimalGoal ∧
  Capacity.tightGoal ∧
  Renewal.rootGoal ∧
  Renewal.existsRateGoal ∧
  Renewal.mixtureGoal
end Boundless.Curated.CS_A_SYS_0044

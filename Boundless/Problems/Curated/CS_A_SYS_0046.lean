import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0046
namespace Switch

-- One full-prefix copy costs m positive ticks. Each observed step reveals
-- the additional remote ticks that could be avoided with a local copy.
def online (m paid : ℕ) : List ℕ → ℕ
  | [] => paid
  | x :: xs => if paid+x < m then online m (paid+x) xs else paid+m


def competitiveGoal : Prop := ∀ (m : ℕ) (xs : List ℕ) (_hm : 0 < m),
    m * online m 0 xs ≤ (2*m-1) * min m xs.sum

def obstructionGoal : Prop := ∀ (m j : ℕ) (_hm : 0 < m),
    (2*m-1) * min m (j+1) ≤ m * (j+m)

def neverBuyGoal : Prop := ∀ (m : ℕ) (_hm : 0 < m),
    (2*m-1) * min m (2*m-1) = m*(2*m-1)
end Switch
namespace Tail

def misses (d : ℕ) (xs : List ℕ) := (xs.filter (fun t => decide (d < t))).length

def summary (w d : ℕ) (xs : List ℕ) := min w (misses d xs)


def pruneGoal : Prop := ∀ (w : ℕ) (xs ys zs : List ℕ)
    (_dom : ∀ d, summary w d xs ≤ summary w d ys),
    ∀ d, summary w d (xs ++ zs) ≤ summary w d (ys ++ zs)

def deadlineGoal : Prop := ∀ (k d : ℕ) (xs : List ℕ) (_hk : k ≤ xs.length),
    summary (xs.length-k+1) d xs < xs.length-k+1 ↔
    k ≤ (xs.filter (fun t => decide (t ≤ d))).length

def keepGoal : Prop := ∀ (w d : ℕ) (xs : List ℕ)
    (_ordered : ∀ x ∈ xs.take w, ∀ y ∈ xs.drop w, y ≤ x),
    misses d (xs.take w) = summary w d xs
end Tail
namespace Dispatch
open Finset
structure Model (S A : Type) where
  legal : S → Finset A
  live : ∀ s, (legal s).Nonempty
  obs : S → A → Finset S
  possible : ∀ s a, (obs s a).Nonempty
  ratio : S → ℚ

variable {S A : Type}

def value (m : Model S A) : ℕ → S → ℚ
  | 0, s => m.ratio s
  | n+1, s => (m.legal s).inf' (m.live s) fun a =>
      (m.obs s a).sup' (m.possible s a) (value m n)

def valid (m : Model S A) (π : ℕ → S → A) :=
  ∀ n s, π n s ∈ m.legal s

def risk (m : Model S A) (π : ℕ → S → A) : ℕ → S → ℚ
  | 0, s => m.ratio s
  | n+1, s => (m.obs s (π n s)).sup' (m.possible s _) (risk m π n)


def optimumGoal : Prop := ∀ {S A : Type} (m : Model S A),
    ∃ π, valid m π ∧ (∀ n s, risk m π n s = value m n s) ∧
      ∀ σ, valid m σ → ∀ n s, value m n s ≤ risk m σ n s
end Dispatch
namespace Pool

abbrev Point := ℚ × ℚ × ℚ

def covers (x y : Point) : Prop :=
  x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2

def front (s : Finset Point) := {x | x ∈ s ∧ ∀ y ∈ s, covers y x → y = x}

def score (x : Point) := x.1+x.2.1+x.2.2


def envelopeGoal : Prop := ∀ (s : Finset Point) (cap : Point),
    (∃ x ∈ s, covers x cap) ↔ ∃ y ∈ front s, covers y cap

def mergeGoal : Prop := ∀ (s t : Finset Point) (x : Point),
    x ∈ front (s ∪ t) ↔ (x ∈ front s ∨ x ∈ front t) ∧
      ∀ y ∈ front s ∪ front t, covers y x → y = x

def crossoverGoal : Prop := ∀ (q B b setup bulk rho hbm : ℚ) (_hr : 0 < rho) (_hh : 0 < hbm),
    b*setup + q*B/(rho*hbm) < b*bulk ↔
      q*B < b*(bulk-setup)*(rho*hbm)
def eligible (first gap : ℕ) (budget : ℕ) (xs : List ℕ) :=
  xs.headD 0 ≤ first ∧ Tail.misses gap xs.tail ≤ budget


def cohortGoal : Prop := ∀ (c x m f g k : ℕ) (xs : List ℕ),
    (eligible f g k ((c+x)::xs.map (c+·)) ∧
      (((c+x)::xs.map (c+·)).sum < ((c+m)::xs.map (fun _ => c)).sum ∨
       ¬ eligible f g k ((c+m)::xs.map (fun _ => c)))) ↔
    c+x ≤ f ∧ Tail.misses g (xs.map (c+·)) ≤ k ∧ (x+xs.sum < m ∨ f < c+m)
end Pool

def OpenProblem : Prop :=
  Switch.competitiveGoal ∧
  Switch.obstructionGoal ∧
  Switch.neverBuyGoal ∧
  Tail.pruneGoal ∧
  Tail.deadlineGoal ∧
  Tail.keepGoal ∧
  Dispatch.optimumGoal ∧
  Pool.envelopeGoal ∧
  Pool.mergeGoal ∧
  Pool.crossoverGoal ∧
  Pool.cohortGoal
end Boundless.Curated.CS_A_SYS_0046

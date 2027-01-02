import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0042
namespace Churn
variable {S A : Type}

-- The controller minimizes true score plus a bounded independent error.
-- A tie may be broken in favor of any minimizer.
def possible (cost : A → ℚ) (a : A) (d : ℚ) :=
  ∃ e : A → ℚ, (∀ i, -d ≤ e i ∧ e i ≤ d) ∧
    ∀ i, cost a + e a ≤ cost i + e i


def gapGoal : Prop := ∀ {A : Type} (cost : A → ℚ) (a : A) (d : ℚ) (_hd : 0 ≤ d),
    possible cost a d ↔ ∀ i, cost a - cost i ≤ 2*d
structure Edge (S : Type) where
  src : S
  dst : S
  price : ℚ
  churn : Bool

def path (d : ℚ) : S → List (Edge S) → S → Prop
  | x, [], y => x=y
  | x, e::es, y => x=e.src ∧ e.price ≤ d ∧ path d e.dst es y

def peak : List (Edge S) → ℚ
  | [] => 0
  | e::es => max e.price (peak es)

structure Loop (S : Type) where
  entry : List (Edge S)
  marked : Edge S
  back : List (Edge S)

def viable (x : S) (p : Loop S) (d : ℚ) :=
  p.marked.churn = true ∧ path d x p.entry p.marked.src ∧
    p.marked.price ≤ d ∧ path d p.marked.dst p.back p.marked.src

def need (p : Loop S) := max (peak p.entry) (max p.marked.price (peak p.back))


def thresholdGoal : Prop := ∀ {S : Type} (x : S) (p : Loop S) (d : ℚ) (_hd : 0 ≤ d),
    viable x p d ↔ viable x p (need p) ∧ need p ≤ d

def minimumGoal : Prop := ∀ {S : Type} (x : S) (ps : Finset (Loop S))
    (_live : ∃ p ∈ ps, viable x p (need p)),
    ∃ p ∈ ps, viable x p (need p) ∧ ∀ d : ℚ, 0 ≤ d →
      ((∃ q ∈ ps, viable x q d) ↔ need p ≤ d)
end Churn
namespace Region
open Finset
variable {S A : Type} [Fintype S] [Fintype A]

structure Model (S A : Type) where
  legal : S → A → Prop
  next : S → A → S → ℚ
  duration : S → A → ℚ
  requests : S → A → ℚ
  jointMiss : S → A → ℚ

def reward (x w : S → A → ℚ) := ∑ s, ∑ a, x s a * w s a

def feasible (m : Model S A) (eps rate : ℚ) (x : S → A → ℚ) :=
  (∀ s a, 0 ≤ x s a) ∧
  (∀ s a, ¬ m.legal s a → x s a = 0) ∧
  (∀ t, ∑ a, x t a = reward x (fun s a => m.next s a t)) ∧
  reward x m.duration = 1 ∧ reward x m.requests = rate ∧
  reward x m.jointMiss ≤ eps*rate

def stationary (m : Model S A) (eps rate : ℚ) (μ : S → ℚ) (π : S → A → ℚ) :=
  (∀ s, 0 ≤ μ s) ∧
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a, π s a = 1) ∧
  (∀ s a, ¬ m.legal s a → π s a = 0) ∧
  (∀ t, μ t = reward (fun s a => μ s * π s a) (fun s a => m.next s a t)) ∧
  reward (fun s a => μ s * π s a) m.duration = 1 ∧
  reward (fun s a => μ s * π s a) m.requests = rate ∧
  reward (fun s a => μ s * π s a) m.jointMiss ≤ eps*rate


def realizeGoal : Prop := ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (eps rate : ℚ) (fallback : S → A)
    (_live : ∀ s, m.legal s (fallback s)),
    (∃ x, feasible m eps rate x) ↔ ∃ μ π, stationary m eps rate μ π
end Region
namespace Prefix
open Finset
variable {I J : Type}

-- Hidden uniform next prefix. Each tape can place at most k hits.

def hitGoal : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] (p : J → ℚ) (k : ℚ) (h : J → I → ℚ)
    (_prob : ∀ j, 0 ≤ p j) (_mass : ∑ j, p j = 1)
    (_capacity : ∀ j, ∑ i, h j i ≤ k),
    ∑ i, (∑ j, p j*h j i) ≤ k

def worstGoal : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (p : J → ℚ) (k : ℚ) (h : J → I → ℚ)
    (_prob : ∀ j, 0 ≤ p j) (_mass : ∑ j, p j = 1)
    (_capacity : ∀ j, ∑ i, h j i ≤ k),
    ∃ i, (Fintype.card I : ℚ)*(∑ j, p j*h j i) ≤ k

def uniformGoal : Prop := ∀ {I J : Type} [Fintype J] (h : J → I → ℚ) (k : ℚ)
    (_regular : ∀ i, ∑ j, h j i = k),
    ∀ i, (∑ j, (1/(Fintype.card J : ℚ))*h j i) = k / Fintype.card J

def linkGoal : Prop := ∀ (fetch hand f g : ℚ) (_order : f ≤ g),
    (∃ split : ℚ, fetch ≤ split ∧ split ≤ f ∧ hand ≤ g-split) ↔
      fetch ≤ f ∧ fetch+hand ≤ g

def marginGoal : Prop := ∀ (fetch hand f g d : ℚ) (_pos : 0 ≤ d),
    (∀ x y : ℚ, -d ≤ x → x ≤ d → -d ≤ y → y ≤ d →
       fetch+x ≤ f ∧ fetch+x+(hand+y) ≤ g) ↔
      fetch+d ≤ f ∧ fetch+hand+2*d ≤ g
end Prefix

def OpenProblem : Prop :=
  Churn.gapGoal ∧
  Churn.thresholdGoal ∧
  Churn.minimumGoal ∧
  Region.realizeGoal ∧
  Prefix.hitGoal ∧
  Prefix.worstGoal ∧
  Prefix.uniformGoal ∧
  Prefix.linkGoal ∧
  Prefix.marginGoal
end Boundless.Curated.CS_A_SYS_0042

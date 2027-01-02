import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0045
namespace Lease

-- Maximum final length is u+1. Positive integer appends imply unfinished
-- prefixes lie in [1,u]. A completed prefix is immediately released.
def unfinished (u : ℕ) (xs : List ℕ) := ∀ x ∈ xs, 0 < x ∧ x ≤ u

def safe (B u n : ℕ) :=
  ∀ xs : List ℕ, xs.length = n → unfinished u xs →
    ∀ y : ℕ, y ≤ u+1 → xs.sum + y ≤ B

def slack (u : ℕ) (xs : List ℕ) := xs.length*u+1-xs.sum


def headroomGoal : Prop := ∀ (B u : ℕ) (xs : List ℕ) (_v : unfinished u xs)
    (_live : xs ≠ []) (_hu : 0 < u),
    safe B u (xs.length-1) ↔ xs.sum + slack u xs ≤ B

def slotsGoal : Prop := ∀ (B u n : ℕ) (_hu : 0 < u) (_hb : 0 < B),
    safe B u n ↔ n+1 ≤ (B-1)/u

def peakGapGoal : Prop := ∀ (n u : ℕ),
    (n+1)*(u+1) = (n+1)*u+1+n
def canStart (B M : ℕ) (ys : List ℕ) :=
  ∃ y ∈ ys, ys.sum + M ≤ B + y


def focusGoal : Prop := ∀ (B M x : ℕ) (xs : List ℕ) (_largest : ∀ y ∈ xs, y ≤ x),
    canStart B M (x::xs) ↔ xs.sum + M ≤ B

def invariantGoal : Prop := ∀ (B M : ℕ) (xs : List ℕ) (_h : xs.sum+M ≤ B),
    (∀ y ≤ M, xs.sum+y ≤ B) ∧
    (∀ ys : List ℕ, ys.sum ≤ xs.sum → ys.sum+M ≤ B)
end Lease
namespace Expiry

-- z is residual think time. Wait on ties. d is the waiting job's work,
-- c the returning job's last turn and r the cost of restoring its prefix.
def finish (d c r t z : ℕ) :=
  if z ≤ t then z+c+d else max z (t+d)+r+c

def rank (p : ℚ) (F : ℕ → ℚ) (q : ℕ) :=
  ∀ z, p ≤ F z ↔ q ≤ z


def quantileGoal : Prop := ∀ (d c r t q : ℕ) (F : ℕ → ℚ) (p : ℚ) (_hq : rank p F q)
    (deadline : ℕ),
    (∃ z, p ≤ F z ∧ finish d c r t z ≤ deadline) ↔
    finish d c r t q ≤ deadline
def choice (d r a q : ℕ) :=
  if a < q ∧ max q (a+d)+r < q+d then a else max a q


def optimalGoal : Prop := ∀ (d c r a q : ℕ),
    a ≤ choice d r a q ∧
    finish d c r (choice d r a q) q = min (q+c+d) (max q (a+d)+r+c) ∧
    ∀ t, a ≤ t → finish d c r (choice d r a q) q ≤ finish d c r t q
end Expiry
namespace Mixture
open Finset
variable {I : Type}

def tests (s : Finset I) (r g : I → ℚ) (e u : ℚ) :=
  (∀ i ∈ s, r i ≤ e → g i ≤ u) ∧
  (∀ i ∈ s, ∀ j ∈ s, r i < e → e < r j →
    (r j-e)*(g i-u)+(e-r i)*(g j-u) ≤ 0)


def upperGoal : Prop := ∀ {I : Type} (s : Finset I) (r g : I → ℚ) (e u : ℚ)
    (_ok : tests s r g e u) (w : I → ℚ) (_pos : ∀ i ∈ s, 0 ≤ w i)
    (_mass : ∑ i ∈ s, w i = 1) (_budget : ∑ i ∈ s, w i*r i ≤ e),
    ∑ i ∈ s, w i*g i ≤ u
end Mixture
namespace Flow

-- Charge each restoration to its distinct remaining distance to the
-- final prefix. Here xs itself records reverse chronological spilled lengths.
def valid (L : ℕ) (xs : List ℕ) :=
  xs.Pairwise (· > ·) ∧ ∀ x ∈ xs, 0 < x ∧ x < L

def work (c₀ c₁ L : ℕ) (xs : List ℕ) :=
  c₁*L+c₀*xs.length+c₁*xs.sum


def chargeGoal : Prop := ∀ (c₀ c₁ L M : ℕ) (xs : List ℕ) (_ok : valid L xs)
    (_bound : L ≤ M),
    2*M*work c₀ c₁ L xs ≤ (M*(M+1)*c₁+2*(M-1)*c₀)*L

def serialGoal : Prop := ∀ (durations : List ℕ) (opt : ℕ)
    (_lower : ∀ x ∈ durations, x ≤ opt),
    durations.sum ≤ durations.length*opt

def sharpGoal : Prop := ∀ (N : ℕ) (r : ℚ) (_hr : r < N),
    ∃ D : ℕ, r*((D : ℚ)+4*N) < N*(D : ℚ)
end Flow
namespace Policy
inductive Tree where
  | terminal (ratio : ℚ)
  | decide (a b : Tree)
  | observe (a b : Tree)

def value : Tree → ℚ
  | .terminal r => r
  | .decide a b => min (value a) (value b)
  | .observe a b => max (value a) (value b)

-- All possible deterministic policy costs, allowing a separate continuation
-- per observation but a single shared action at each decision.
def costs : Tree → ℚ → Prop
  | .terminal r, x => x = r
  | .decide a b, x => costs a x ∨ costs b x
  | .observe a b, x => ∃ y z, costs a y ∧ costs b z ∧ x = max y z


def exactValueGoal : Prop := ∀ (t : Tree),
    costs t (value t) ∧ ∀ x, costs t x → value t ≤ x
end Policy

def OpenProblem : Prop :=
  Lease.headroomGoal ∧
  Lease.slotsGoal ∧
  Lease.peakGapGoal ∧
  Lease.focusGoal ∧
  Lease.invariantGoal ∧
  Expiry.quantileGoal ∧
  Expiry.optimalGoal ∧
  Mixture.upperGoal ∧
  Flow.chargeGoal ∧
  Flow.serialGoal ∧
  Flow.sharpGoal ∧
  Policy.exactValueGoal
end Boundless.Curated.CS_A_SYS_0045

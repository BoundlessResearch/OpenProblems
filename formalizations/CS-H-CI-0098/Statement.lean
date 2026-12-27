import Init

/-!
CS-H-CI-0098. Matched confounder judgments with a shared expert key.
Bin Huang (@benny108), assisted by OpenAI Codex. See README for the design.
-/
namespace Boundless.Curated.CS_H_CI_0098

structure Setting where
  assisted : Bool
  paraphrase : Bool
  factSupplied : Bool
  pathChecklist : Bool
  familiarNames : Bool

-- One candidate confounder. The expert label is withheld in every setting.
structure Item where
  proxy : Bool
  model : Setting → Bool
  reviewer : Setting → Bool → Bool

def decision (x : Item) (c : Setting) : Bool :=
  if c.assisted then x.reviewer c (x.model c) else x.model c

def correct (answer key : Bool) : Int := if answer = key then 1 else 0

abbrev V := Setting → Int
def zero : V := fun _ => 0
def add (x y : V) : V := fun i => x i + y i

-- Conditional change in each correct count if the shared proxy label flips.
def shift (x : Item) : V := fun c =>
  correct (decision x c) (!x.proxy) - correct (decision x c) x.proxy

-- All placements of k disagreements among the remaining items.
inductive Feasible : List V → Nat → V → Prop
| nil : Feasible [] 0 zero
| skip {xs k s} (x) : Feasible xs k s → Feasible (x::xs) k s
| take {xs k s} (x) : Feasible xs k s → Feasible (x::xs) (k+1) (add x s)

def settled (xs : List V) (P : Nat → Prop) :=
  ∀ n m s u, P n → P m → Feasible xs n s → Feasible xs m u → s = u

-- Both possible replies must permit exact recovery. An empty branch is settled.
def audit : Nat → List V → (Nat → Prop) → Prop
  | 0,xs,P => settled xs P
  | t+1,xs,P => settled xs P ∨ ∃ (l r : List V) (x : V), xs = l++x::r ∧
    audit t (l++r) P ∧ audit t (l++r) (fun n => P (n+1))

noncomputable def cost (xs : List V) (v : V) := by
  classical exact xs.countP (fun x => decide (x ≠ v))

def spaced (P : Nat → Prop) (d : Nat) :=
  ∀ i j, P i → P j → i < j → i+d ≤ j

/-- Exact adaptive audit budget for the expert-versus-proxy effects at
all 32 settings. Every admissible disagreement placement must be covered. -/
def OpenProblem : Prop :=
  ∀ (items : List Item) (P : Nat → Prop) (t : Nat),
    (∀ k, P k → k ≤ items.length) →
    (∃ j, P j ∧ 0 < j ∧ j < items.length) →
    (audit t (items.map shift) P ↔
      (∃ v, cost (items.map shift) v ≤ t) ∧
      ∀ i j, P i → P j → i < j → items.length + i < j + t)

end Boundless.Curated.CS_H_CI_0098

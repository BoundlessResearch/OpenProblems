import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0045.
namespace Boundless.Curated.CS_A_ARCH_0045
namespace Escape
variable {E : Type} [DecidableEq E]
def advance (x : E) : List E → List E
  | [] => []
  | y::ys => if x = y then ys else y::ys

def serves (G : List (List (List E))) (w : List E) :=
  ∀ g ∈ G, ∃ r ∈ g, List.Sublist r w

abbrev Groups (E : Type) := List (List (List E))
def finished (G : Groups E) := G.all fun g => g.contains []
def search : ℕ → Groups E → List E → Bool
  | 0, G, _ => finished G
  | n+1, G, cap => finished G || cap.any fun x =>
      search n (G.map (List.map (advance x))) (cap.erase x)

def accepts (G : Groups E) (cap : ℕ → List E) (k : ℕ) :=
  search (cap k).length G (cap k) = true


def minimumGoal : Prop := ∀ {E : Type} [DecidableEq E] (G : Groups E) (cap : ℕ → List E)
    (_growth : ∀ i j, i ≤ j → ∀ x, (cap i).count x ≤ (cap j).count x)
    (_possible : ∃ k, accepts G cap k),
    ∃ k, ∀ j, accepts G cap j ↔ k ≤ j

def missingGoal : Prop := ∀ {E : Type} [DecidableEq E] (G : Groups E) (cap : List E) (_h : [] ∈ G),
    search cap.length G cap = false
def assigned (G : Groups E) (cap : List E) :=
  ∃ slots : List (E × ℕ), (slots.map Prod.fst).Subperm cap ∧
    (slots.map Prod.snd).Pairwise (· < ·) ∧
    ∀ g ∈ G, ∃ path : List (E × ℕ), path.Sublist slots ∧
      path.map Prod.fst ∈ g ∧ (path.map Prod.snd).Pairwise (· < ·)


def hardwareGoal : Prop := ∀ {E : Type} [DecidableEq E] (G : Groups E) (cap : List E),
    search cap.length G cap = true ↔ assigned G cap
end Escape
namespace Hub
variable {V : Type}
def rank (d : V → ℕ) (a b : V) : ℤ :=
  if d b < d a then -(d a : ℤ) else (d b : ℤ)
def radial (d : V → ℕ) (a b c : V) :=
  (d a = d b + 1 ∨ d b = d a + 1) ∧
  (d b = d c + 1 ∨ d c = d b + 1) ∧
  (d a = d b + 1 ∨ d c = d b + 1)

inductive Reach {H : Type} (d : H → V → ℕ) : H × V × V → H × V × V → Prop
| one {h a b c} (step : radial (d h) a b c) : Reach d (h,a,b) (h,b,c)
| more {u v w} (p : Reach d u v) (q : Reach d v w) : Reach d u w


def acyclicGoal : Prop := ∀ {V : Type} {H : Type} (d : H → V → ℕ) (u : H × V × V),
    ¬ Reach d u u
def gridRank (n x y dy : ℤ) :=
  (n+1)*x + (if dy = 0 then n else if 0 < dy then y else n-1-y)


def gridTurnGoal : Prop := ∀ (n x y a b : ℤ) (_lo : 0 ≤ y) (_hi : y < n)
    (_lo' : 0 ≤ y+a) (_hi' : y+a < n)
    (_first : a = -1 ∨ a = 0 ∨ a = 1)
    (_second : b = -1 ∨ b = 0 ∨ b = 1)
    (_ok : a = 0 ∨ b = 0 ∨ a = b),
    gridRank n x y a < gridRank n (if a = 0 then x+1 else x) (y+a) b
end Hub
namespace Remap
open Finset
variable {P D E : Type} [Fintype D]
def congestion (load : D → E → ℚ) (t : ℚ) :=
  ∀ e, (∑ i, load i e) ≤ t


def selectGoal : Prop := ∀ {P D E : Type} [Fintype D] [Fintype E] [Nonempty E] [Nonempty D] {R : Type}
    (places : Finset P) (_hp : places.Nonempty)
    (paths : P → D → Finset R) (_live : ∀ p ∈ places, ∀ i, (paths p i).Nonempty)
    (load : P → D → R → E → ℚ) (_pos : ∀ p i r e, 0 ≤ load p i r e),
    ∃ p ∈ places, ∃ route : D → R, (∀ i, route i ∈ paths p i) ∧
      ∀ q ∈ places, ∀ alt : D → R, (∀ i, alt i ∈ paths q i) →
        ∀ t, congestion (fun i => load q i (alt i)) t →
          congestion (fun i => load p i (route i)) ((Fintype.card D : ℚ)*t)
end Remap
namespace Panel
open Finset
variable {E : Type} [Fintype E]
def rate (b h : ℚ) := min (b/1024) h


def meshGoal : Prop := ∀ (b h : ℚ) (_hb : 0 ≤ b) (_hh : 0 ≤ h) (_ub : b ≤ 1),
    (0 ≤ rate b h ∧ rate b h ≤ h ∧ 1024*rate b h ≤ b ∧ 1024*rate b h ≤ 1) ∧
    ∀ (load : Fin 16 → ℚ) (r : ℚ), 0 ≤ r → r ≤ h →
      16384 ≤ ∑ i, load i → (∀ i, load i*r ≤ b) → r ≤ rate b h

def reductionGoal : Prop := ∀ (b h r : ℚ) (_ub : 16*b ≤ 1),
    (r ≤ h ∧ r/16 ≤ b ∧ r ≤ 1) ↔ r ≤ min (16*b) h

def lossGoal : Prop := ∀ (e : ℚ) (_he : 0 < e),
    ∃ b : ℚ, 0 < b ∧ b ≤ 1 ∧ 1024*rate b 1 < e ∧ 16*b < e
end Panel
namespace Design
variable {E : Type} [DecidableEq E]
structure Plan (E : Type) where
  paths : List (List E)
  copies : ℕ → List E
  links : List (E × ℚ)
  heat : List (ℚ × ℚ)
  bridges : ℕ

def constraints (p : Plan E) (T : ℚ) :=
  p.heat.map (fun h => (h.2,T-h.1)) ++
    p.links.map (fun e => ((p.paths.flatten.count e.1 : ℚ),e.2))

def limits (xs : List (ℚ × ℚ)) (r : ℚ) := ∀ x ∈ xs, x.1*r ≤ x.2
def fits (p : Plan E) (T r : ℚ) (H k : ℕ) :=
  p.bridges ≤ H ∧ Escape.assigned (p.paths.map fun a => [a]) (p.copies k) ∧
    limits (constraints p T) r

def clip (xs : List (ℚ × ℚ)) (r : ℚ) : Bool :=
  xs.all fun x => decide (if x.1 = 0 then 0 ≤ x.2 else r ≤ x.2/x.1)
def check (p : Plan E) (T r : ℚ) (H k : ℕ) :=
  decide (p.bridges ≤ H) &&
    Escape.search (p.copies k).length (p.paths.map fun a => [a]) (p.copies k) &&
    clip (constraints p T) r


def robustGoal : Prop := ∀ {E : Type} [DecidableEq E] (scenarios : List (List (Plan E))) (T r : ℚ) (H k : ℕ)
    (_ok : ∀ ps ∈ scenarios, ∀ p ∈ ps, ∀ h ∈ p.heat, 0 ≤ h.2),
    (scenarios.all fun ps => ps.any fun p => check p T r H k) = true ↔
      ∀ ps ∈ scenarios, ∃ p ∈ ps, fits p T r H k
end Design

def OpenProblem : Prop :=
  Escape.minimumGoal ∧
  Escape.missingGoal ∧
  Escape.hardwareGoal ∧
  Hub.acyclicGoal ∧
  Hub.gridTurnGoal ∧
  Remap.selectGoal ∧
  Panel.meshGoal ∧
  Panel.reductionGoal ∧
  Panel.lossGoal ∧
  Design.robustGoal
end Boundless.Curated.CS_A_ARCH_0045

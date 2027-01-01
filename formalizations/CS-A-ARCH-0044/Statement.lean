import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
/- CS-A-ARCH-0044, OP-AR1709. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0044
namespace StrictCycles
open Finset
variable {V : Type} [Fintype V]
abbrev Incoming (V : Type) := V → Finset (V × ℤ)
variable (G : Incoming V)

inductive Walk : V → V → ℕ → ℤ → Prop
  | nil (v) : Walk v v 0 0
  | push {x u v k d r} : Walk x u k d → (u,r) ∈ G v → Walk x v (k+1) (d+r)

def score (n k : ℕ) (d : ℤ) := (n : ℤ)*d+k

def phase : ℕ → V → ℤ
  | 0, _ => 0
  | k+1, v =>
    let s := insert (phase k v) ((G v).image fun e =>
      phase k e.1 + score (Fintype.card V) 1 e.2)
    s.sup' (insert_nonempty _ _) id

def feasible (a : V → ℤ) := ∀ v u r, (u,r) ∈ G v →
  a u + score (Fintype.card V) 1 r ≤ a v

def beats := ∀ v k d, Walk G v v k d → 0 < k → d < 0


-- Incoming arcs store b * duration - a * delay at a rational target a/b.
def Test : Prop :=
  ∀ (V : Type) [Fintype V] (G : Incoming V) (n : ℕ), n+1 = Fintype.card V →
    (beats G ↔ phase G (n+1) = phase G n) ∧
    (phase G (n+1) ≠ phase G n →
      ∃ v k d, Walk G v v k d ∧ 0 < k ∧ k ≤ Fintype.card V ∧ 0 ≤ d)
end StrictCycles

namespace PlacementGap
variable {V I C : Type} [Fintype V] [DecidableEq C]
variable (owner : V → I) (b : ℕ)

def packing (f : I → C) :=
  ∀ c : C, Fintype.card {x : V // f (owner x) = c} = b

def localOnly (e : V ≃ C × Fin b) :=
  ∀ x y, owner x = owner y → (e x).1 = (e y).1


open Finset StrictCycles

-- One unit task per processor. Vertices with common owner form a bidirected clique.
def duration [DecidableEq V] (H : ℕ) (e : V ≃ C × Fin b) (x y : V) : ℕ :=
  if x = y then 1 else 1 + (if (e x).1 = (e y).1 then 1 else H)

def graph [DecidableEq V] [DecidableEq I] (H : ℕ) (e : V ≃ C × Fin b)
    (t : ℕ) : Incoming V := fun y =>
  (univ.filter fun x => owner x = owner y).image fun x =>
    (x,(duration b H e x y : ℤ) - t)

def Hardness : Prop :=
  ∀ (V I C : Type) [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]
    (owner : V → I) (b H : ℕ), 2 ≤ H →
    Function.Surjective owner → (∃ x y, x ≠ y ∧ owner x = owner y) →
    Nonempty (V ≃ C × Fin b) →
    (∀ e : V ≃ C × Fin b, beats (graph owner b H e (H+2)) ∧
      ¬ beats (graph owner b H e 2)) ∧
    ((∃ f : I → C, packing owner b f) ↔
      ∃ e : V ≃ C × Fin b, beats (graph owner b H e 3)) ∧
    (∀ e : V ≃ C × Fin b, beats (graph owner b H e (H+1)) →
      ∃ f : I → C, packing owner b f)
end PlacementGap

namespace Burst
open Finset

-- Elapsed time and drift along a causal path. The budget at the
-- destination step pays for an excess over the static edge duration.
variable {V : Type}
structure Model (V : Type) where
  edge : V → V → ℕ → ℤ → Prop
  excess : V → ℕ → ℤ
  phase : V → ℤ
  rate : ℤ
  budget : ℕ → ℤ
  staticBound : ∀ u v d c, edge u v d c →
    phase u + c ≤ phase v + rate * d
  positive : ∀ u v d c, edge u v d c → 0 < d
  burstBound : ∀ v t, excess v (t+1) ≤ budget (t+1) - budget t
  mono : Monotone budget

variable (M : Model V)
inductive Path : V → ℕ → V → ℕ → ℤ → Prop
  | start (v t) : Path v t v t 0
  | next {x s u t v d c y} : Path x s u t y → M.edge u v d c →
      Path x s v (t+d) (y+c+M.excess v (t+d))

def need : List ℤ → ℤ
  | [] => 0
  | x::xs => max 0 (x + need xs)

variable {Ω E : Type} [Fintype Ω] [Fintype E]

def peak (events : E → List ℤ) := univ.sup fun e => (need (events e)).toNat

def fits (events : E → List ℤ) (b : ℕ) :=
  ∀ e, ∀ l r : List ℤ, events e = l ++ r → l.sum ≤ (b : ℤ)

def covered (events : Ω → E → List ℤ) (mass : Ω → ℕ) (b : ℕ) :=
  ∑ w, if peak (events w) ≤ b then mass w else 0


def Robust : Prop :=
  (∀ (V : Type) (M : Model V) (x : V) (s : ℕ) (v : V) (t : ℕ) (y : ℤ),
    Path M x s v t y →
    y ≤ M.rate * ((t:ℤ)-s) + M.phase v - M.phase x + (M.budget t - M.budget s)) ∧
  (∀ xs ys, need (xs ++ ys) = max (need xs) (xs.sum + need ys)) ∧
  (∀ (E : Type) [Fintype E] (events : E → List ℤ) (b : ℕ), peak events ≤ b ↔ fits events b) ∧
  ∀ (Ω E : Type) [Fintype Ω] [Fintype E] (events : Ω → E → List ℤ)
    (mass : Ω → ℕ) (target : ℕ), target ≤ ∑ w, mass w →
    ∃ b : ℕ, ∀ c, target ≤ covered events mass c ↔ b ≤ c
end Burst

def OpenProblem : Prop := PlacementGap.Hardness ∧ StrictCycles.Test ∧ Burst.Robust
end Boundless.Curated.CS_A_ARCH_0044

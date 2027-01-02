import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0048.
namespace Boundless.Curated.CS_A_ARCH_0048
open Finset
namespace Frontier

structure Row where
  labels : ℕ
  span : ℚ
  peak : ℚ
  risk : ℚ
def Le (a b : Row) : Prop :=
  a.labels = b.labels ∧ b.span ≤ a.span ∧ a.peak ≤ b.peak ∧ a.risk ≤ b.risk
instance (a b : Row) : Decidable (Le a b) := by unfold Le; infer_instance
def join (a b : Row) : Row :=
  ⟨a.labels+b.labels,a.span+b.span,max a.peak b.peak,a.risk+b.risk⟩
def keep (a : Row) (xs : List Row) : List Row :=
  if ∃ b ∈ xs, Le b a then xs else a :: xs.filter (fun b => decide (¬ Le a b))
def Covers (xs ys : List Row) :=
  (∀ x ∈ xs, x ∈ ys) ∧ ∀ y ∈ ys, ∃ x ∈ xs, Le x y
def prune (xs : List Row) := xs.foldr keep []
def extend (options xs : List Row) := options.flatMap fun a => xs.map (join a)
def all : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => extend a (all rest)
def dp : List (List Row) → List Row
  | [] => [⟨0,0,0,0⟩]
  | a::rest => prune (extend a (dp rest))
def meets (budget : ℕ) (r e d : ℚ) (x : Row) :=
  x.labels = budget ∧ r ≤ x.span ∧ x.peak ≤ e ∧ x.risk ≤ d
def survival (p : ℕ) (x : ℚ) := 1 / x^p
def loss (p : ℕ) (x y : ℚ) :=
  (survival p x + survival p y - 2*survival p ((x+y)/2))/(p+1)
def bin (p i f : ℕ) (last : Bool) : Row :=
  let q : ℕ := 2^f
  let level := fun j : ℕ => (2:ℚ)^i * (1 + (j:ℚ)/q)
  let m := if last then q-1 else q
  let gaps := ((List.range m).map fun j => loss p (level j) (level (j+1))).sum
  ⟨q, if last then level m else 0, if m = 0 then 0 else 1/(2*(q:ℚ)+1),
   gaps + if last then survival p (level m)/(p+1) else 0⟩
def menus (bits n p : ℕ) :=
  (List.range n).map fun i => (List.range (bits+1)).map fun f =>
    bin p i f (decide (i+1 = n))
def uniform (is' : List ℕ) (n p f : ℕ) : Row :=
  is'.foldr (fun i a => join (bin p i f (decide (i+1 = n))) a) ⟨0,0,0,0⟩
end Frontier
namespace Gap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
end Gap
namespace Balance

variable {A B J K : Type} [Finite A] [Inhabited A] [Inhabited B]
abbrev Word (A B : Type) := Sum (A × Bool) B
def bit : Word A B → Bool
  | .inl (_,b) => b
  | .inr _ => false
def wires {X : Type} (src : X → J → Bool) (dst : X → K → Bool) :=
  ∀ k, (∃ b, ∀ x, dst x k = b) ∨ ∃ j, ∀ x, dst x k = src x j
end Balance
namespace Codec

open Finset
abbrev Col := Bool × Bool × Bool × Bool
def col (f : Bool → Bool → Bool) : Col :=
  (f false false, f false true, f true false, f true true)
def x := col fun a _ => a
def y := col fun _ b => b
def high := col fun a b => a && b
def low := col fun a b => a && !b
def tail := col fun a b => !a && b
def base : Finset Col := {col (fun _ _ => false),col (fun _ _ => true)}
def raw := insert x (insert y base)
def canonical := insert high (insert low (insert tail base))
def gate (f : Bool → Bool → Bool) (a b : Col) : Col :=
  (f a.1 b.1, f a.2.1 b.2.1, f a.2.2.1 b.2.2.1, f a.2.2.2 b.2.2.2)
inductive Build : Finset Col → Finset Col → ℕ → Prop
| start (s) : Build s s 0
| add {s t k} (prev : Build s t k) {a b} (ha : a ∈ t) (hb : b ∈ t)
    (f : Bool → Bool → Bool) : Build s (insert (gate f a b) t) (k+1)
def Cost (s t : Finset Col) (n : ℕ) := ∃ u, Build s u n ∧ t ⊆ u
def altLow := col fun a b => !a && b
def altExtra := col fun a b => a && b
def alt := insert x (insert altLow (insert altExtra base))
end Codec
namespace Cone

abbrev Wires := Finset ℕ
inductive Expand : Wires → Wires → ℕ → Prop
| stop (s) : Expand s s 0
| gate {s t n} (w x y : ℕ) (live : w ∈ s)
    (rest : Expand (insert x (insert y (s.erase w))) t n) : Expand s t (n+1)
inductive Layers : Wires → Wires → ℕ → Prop
| stop (s) : Layers s s 0
| layer {s u t k d} (step : Expand s u k) (once : k ≤ s.card)
    (rest : Layers u t d) : Layers s t (d+1)
end Cone
namespace Synth

open Finset
variable {X : Type} [Fintype X]
abbrev Signal (X : Type) := (X → Bool) × ℕ
def extend (u v : Signal X) (g : Bool → Bool → Bool) : Signal X :=
  (fun x => g (u.1 x) (v.1 x), max u.2 v.2 + 1)
inductive Net (s : Finset (Signal X)) : ℕ → Finset (Signal X) → Prop
| inputs : Net s 0 s
| add {k t} (prev : Net s k t) {u v} (hu : u ∈ t) (hv : v ∈ t)
    (g : Bool → Bool → Bool) : Net s (k+1) (insert (extend u v g) t)
def successors (t : Finset (Signal X)) :=
  t.biUnion fun u => t.biUnion fun v =>
    (univ : Finset (Bool → Bool → Bool)).image fun g => insert (extend u v g) t
def reach (s : Finset (Signal X)) : ℕ → Finset (Finset (Signal X))
  | 0 => {s}
  | n+1 => let r := reach s n; r ∪ r.biUnion successors
def delivers (t : Finset (Signal X)) (outputs : Finset (X → Bool)) (d : ℕ) :=
  ∀ o ∈ outputs, ∃ w ∈ t, w.1 = o ∧ w.2 ≤ d
end Synth

open Frontier Balance Codec Synth in
def OpenProblem : Prop :=
  (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b E : K),
    0 < a → a ≤ b → ((∀ x : K, a ≤ x → x ≤ b → min (x-a) (b-x) ≤ E*x) ↔
      b-a ≤ E*(a+b))) ∧
  (∀ (ms : List (List Row)) (budget : ℕ) (r e d : ℚ),
    (∃ x ∈ dp ms, meets budget r e d x) ↔ ∃ y ∈ Frontier.all ms, meets budget r e d y) ∧
  (∀ (bits n p : ℕ) (r e d : ℚ),
    (∃ x ∈ dp (menus bits n p), meets (2^bits) r e d x) ↔
    ∃ y ∈ Frontier.all (menus bits n p), meets (2^bits) r e d y) ∧
  (∀ e f p : ℕ, uniform (List.range (2^e)) (2^e) p f ∈ Frontier.all (menus (e+f) (2^e) p) ∧
    (uniform (List.range (2^e)) (2^e) p f).labels = 2^(e+f)) ∧
  (∀ (X : Type) [Fintype X] (s : Finset (Signal X)) (outputs : Finset (X → Bool)) (n d : ℕ),
    (∃ t ∈ reach s n, delivers t outputs d) ↔
    ∃ k ≤ n, ∃ t, Net s k t ∧ delivers t outputs d) ∧
  (∀ (A B J K : Type) [Finite A] [Inhabited A] [Inhabited B]
    (payload : Word A B ≃ (J → Bool)) (canon : Word A B → K → Bool)
    (k : K), (∀ x, canon x k = bit x) →
    (∀ j, j ≠ k → ∀ a, canon (.inl (a,true)) j = canon (.inl (a,false)) j) →
    ¬ wires payload canon ∧ ¬ wires canon payload) ∧
  (∀ (s : Cone.Wires) (n d out : ℕ), Cone.Expand {out} s n → Cone.Layers {out} s d →
    s.card ≤ n+1 ∧ s.card ≤ 2^d) ∧
  ((Cost raw canonical 3 ∧ ∀ n, Cost raw canonical n → 3 ≤ n) ∧
    (Cost canonical raw 2 ∧ ∀ n, Cost canonical raw n → 2 ≤ n)) ∧
  ((Cost raw alt 2 ∧ ∀ n, Cost raw alt n → 2 ≤ n) ∧
    (Cost alt raw 1 ∧ ∀ n, Cost alt raw n → 1 ≤ n))
end Boundless.Curated.CS_A_ARCH_0048

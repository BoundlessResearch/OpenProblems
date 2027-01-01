import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/- OP-AR1715. Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0046
open Finset
noncomputable section

abbrev Layout (n b : ℕ) := Fin n → Fin b
abbrev Bundle (n : ℕ) := Finset (Fin n)
abbrev Pool (n : ℕ) := List (Bundle n)
variable {n b : ℕ}

def stalls (f : Layout n b) (u : Bundle n) : ℕ :=
  u.sup fun i => (u.filter fun j => f j = f i).card - 1

def rate (f : Layout n b) (p : Pool n) : ℚ :=
  ((p.map (stalls f)).sum : ℚ) / p.length

def clean (p : Finset (Pool n)) (f : Layout n b) :=
  ∀ a ∈ p, ∀ u ∈ a, stalls f u = 0

def adjacent (p : Finset (Pool n)) (i j : Fin n) :=
  i ≠ j ∧ ∃ a ∈ p, ∃ u ∈ a, i ∈ u ∧ j ∈ u

def chromatic (p : Finset (Pool n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Layout n k, ∀ i j, adjacent p i j → f i ≠ f j}

-- Name each class by its first address. Retain only fixed-point representatives.
def partitions (n b : ℕ) : Finset (Layout n n) :=
  univ.filter fun f => (univ.image f).card ≤ b ∧
    ∀ i, f i ≤ i ∧ f (f i) = f i

def Banks : Prop :=
  ∀ (n b : ℕ), 0 < n → 0 < b → ∀ (p : Finset (Pool n)) (hp : p.Nonempty),
    (∀ a ∈ p, a ≠ []) →
    ((∃ f : Layout n b, clean p f) ↔ chromatic p ≤ b) ∧
    ∃ h : (partitions n b).Nonempty,
      let bound := (partitions n b).inf' h fun f => p.sup' hp (rate f)
      (∀ f : Layout n b, bound ≤ p.sup' hp (rate f)) ∧
      (∃ f : Layout n b, bound = p.sup' hp (rate f)) ∧
      (0 < bound ↔ b < chromatic p)

abbrev Shape := ℕ × ℕ × ℕ
abbrev History := List Shape

structure Device (n b m : ℕ) where
  R : ℕ
  P : ℕ
  rows : Fin m → ℕ
  cols : Fin m → ℕ
  ports : ∀ i, 0 < rows i ∧ rows i ≤ R ∧ R ≤ cols i ∧ rows i + cols i = P
  distinct : Function.Injective rows
  trace : Shape → Fin m → Pool n
  ideal : Shape → Fin m → ℕ
  drain : Fin m → Fin m → ℕ
  reorg : ℕ
  base : ℝ
  gamma : ℝ
  clock : 0 < base ∧ 0 ≤ gamma

variable {m : ℕ}
abbrev Menu (m : ℕ) := {s : Finset (Fin m) // s.Nonempty}
abbrev Act (n b : ℕ) (s : Menu m) := ↥s.val × Layout n b

def period (d : Device n b m) (s : Menu m) :=
  d.base * (1 + d.gamma * (Real.log s.val.card / Real.log 2))

def cycles (d : Device n b m) {s : Menu m} (x : Shape)
    (prev : Option (Act n b s)) (a : Act n b s) : ℕ :=
  d.ideal x a.1 + ((d.trace x a.1).map (stalls a.2)).sum +
    match prev with
    | none => 0
    | some z => d.drain z.1 a.1 + if z.2 = a.2 then 0 else d.reorg

-- Conditional probabilities may leave mass for stopping.
structure Work where
  next : History → Finset Shape
  prob : History → Shape → ℝ
  valid : ∀ h, (∀ x ∈ next h, 0 ≤ prob h x) ∧ (∑ x ∈ next h, prob h x) ≤ 1

abbrev Policy (n b : ℕ) (s : Menu m) :=
  History → Option (Act n b s) → Act n b s

def cost (d : Device n b m) (w : Work) {s : Menu m} (π : Policy n b s) :
    ℕ → History → Option (Act n b s) → ℝ
  | 0, _, _ => 0
  | t+1, h, z => ∑ x ∈ w.next h, w.prob h x *
      (let a := π (x::h) z
       (cycles d x z a : ℝ) + cost d w π t (x::h) (some a))

def bell (d : Device n b m) (w : Work) (s : Menu m)
    (ha : (univ : Finset (Act n b s)).Nonempty) :
    ℕ → History → Option (Act n b s) → ℝ
  | 0, _, _ => 0
  | t+1, h, z => ∑ x ∈ w.next h, w.prob h x *
      (univ.inf' ha fun a => (cycles d x z a : ℝ) + bell d w s ha t (x::h) (some a))

def Online : Prop :=
  ∀ (n b m : ℕ), 0 < b → 0 < m → ∀ (d : Device n b m) (w : Work) (T : ℕ),
    ∃ ha : ∀ s : Menu m, (univ : Finset (Act n b s)).Nonempty,
    ∃ s : Menu m, ∃ π : Policy n b s,
      cost d w π T [] none = bell d w s (ha s) T [] none ∧
      (∀ u : Menu m, period d s * bell d w s (ha s) T [] none ≤
        period d u * bell d w u (ha u) T [] none) ∧
      (∀ u : Menu m, ∀ ρ : Policy n b u, period d s * cost d w π T [] none ≤
        period d u * cost d w ρ T [] none)

def OpenProblem : Prop := Banks ∧ Online
end
end Boundless.Curated.CS_A_ARCH_0046

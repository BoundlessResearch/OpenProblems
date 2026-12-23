/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B147db-TC848): is there an
unambiguous query-to-communication lifting theorem, `U₁(f ∘ gⁿ) ≥ Ω(UC₁(f))`?

Source: Mika Göös, Stefan Kiefer and Weiqiang Yuan, "Lower Bounds for Unambiguous Automata via
Communication Complexity", ICALP 2022, arXiv:2109.09155, §3: "It is an open problem to prove an
unambiguous lifting theorem. That is, it is not known whether the unambiguous communication
complexity of f∘gⁿ is at least Ω(UC₁(f))." They work around it with conical juntas.

What `Goal` states: there are constants `C, d ≥ 1` such that for every `n ≥ 2` some two-party
gadget `g : {0,1}^b × {0,1}^b → {0,1}` with `1 ≤ b ≤ C(⌊log₂ n⌋ + 1)` satisfies, for every
`f : {0,1}ⁿ → {0,1}`, `2^{UC₁(f)} ≤ Par₁(f ∘ gⁿ)^d`, i.e. `U₁(f ∘ gⁿ) = log₂ Par₁(f ∘ gⁿ) ≥
UC₁(f)/d`.

Modelling choices:
* `UC₁(f)` (unambiguous 1-certificate complexity) is the least `k` such that `f` is computed by an
  unambiguous `k`-DNF: every 1-input satisfies exactly one term, no 0-input satisfies any.
* Unambiguous communication complexity `U₁(F)` is `log₂` of the 1-rectangle partition number
  `Par₁(F)`: the least number of pairwise disjoint combinatorial rectangles covering `F⁻¹(1)`.
  The statement says: if `UC₁(f) ≥ k + 1` and `F⁻¹(1)` is partitioned into `r` rectangles, then
  `2^{k+1} ≤ r^d`.
* Gadget: one gadget per `n` (the same for all `f`), with `O(log n)` input bits per party, as for
  the index and inner-product gadgets of known lifting theorems. As in the source, the bound is
  `Ω(UC₁(f))` with no factor `b`; this is weaker than lifting with a `log n` gain.
* Related work: Pabbaraju (arXiv:2608.02533, "Optimal Unambiguous DNFs and Alon–Saks–Seymour")
  proves a constant-gadget lifting theorem only for a special family of unambiguous DNFs, and it
  lifts 0-certificate complexity to the 0-rectangle cover number, not `UC₁` to `Par₁`. Related site
  entries: CS-F-CPLX-0206 (deterministic lifting with a constant-size gadget), CS-F-CPLX-0250
  (depth-to-size lifting).
-/
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.UnambiguousQueryCommunicationLifting

/-- A term (set of literals `(i, value)`) is satisfied by `x`. -/
def TermHolds {n : Nat} (t : Finset (Fin n × Bool)) (x : Fin n → Bool) : Prop :=
  ∀ p ∈ t, x p.1 = p.2

/-- `UC₁(f) ≤ k`: `f` is computed by an unambiguous DNF with terms of width at most `k`. -/
def UC1AtMost {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∃ D : Finset (Finset (Fin n × Bool)),
    (∀ t ∈ D, t.card ≤ k) ∧
    (∀ x, f x = true ↔ ∃ t ∈ D, TermHolds t x) ∧
    (∀ x, ∀ t₁ ∈ D, ∀ t₂ ∈ D, TermHolds t₁ x → TermHolds t₂ x → t₁ = t₂)

/-- Block composition `f ∘ gⁿ`. -/
def compose {n b : Nat} (f : (Fin n → Bool) → Bool) (g : (Fin b → Bool) → (Fin b → Bool) → Bool) :
    (Fin n → Fin b → Bool) → (Fin n → Fin b → Bool) → Bool :=
  fun x y => f (fun i => g (x i) (y i))

/-- `F⁻¹(1)` is partitioned into `r` pairwise disjoint rectangles `A j × B j`. -/
def RectPartition {α β : Type} (F : α → β → Bool) (r : Nat) : Prop :=
  ∃ (A : Fin r → α → Prop) (B : Fin r → β → Prop),
    (∀ x y, F x y = true ↔ ∃ j, A j x ∧ B j y) ∧
    (∀ x y j₁ j₂, A j₁ x ∧ B j₁ y → A j₂ x ∧ B j₂ y → j₁ = j₂)

/-- Open question (Göös–Kiefer–Yuan): unambiguous lifting with an `O(log n)`-bit gadget. -/
def Goal : Prop :=
  ∃ C d : Nat, 1 ≤ C ∧ 1 ≤ d ∧
    ∀ n : Nat, 2 ≤ n →
      ∃ b : Nat, 1 ≤ b ∧ b ≤ C * (Nat.log2 n + 1) ∧
        ∃ g : (Fin b → Bool) → (Fin b → Bool) → Bool,
          ∀ (f : (Fin n → Bool) → Bool) (k r : Nat),
            ¬ UC1AtMost f k → RectPartition (compose f g) r → 2 ^ (k + 1) ≤ r ^ d

end Boundless.Problems.Curated.UnambiguousQueryCommunicationLifting

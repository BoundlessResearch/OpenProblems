import Mathlib.Analysis.Real.Sqrt
-- Reserve definitions copied from site/data/p/CS-A-ARCH-0027.json leanSources.
namespace BoundlessResearch.Round49.MultiDraft

open scoped BigOperators

/-- Exact finite rational probability distributions. -/
structure Distribution (v : Nat) where
  mass : Fin v → ℚ
  nonnegative : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

abbrev Draft (v n : Nat) := Fin n → Fin v

def draftMass {v n : Nat} (q : Fin n → Distribution v) (x : Draft v n) : ℚ :=
  ∏ j, (q j).mass (x j)

/-- A verifier's joint law: draft tuple and its returned token. -/
def Lossless {v n : Nat} (p : Distribution v) (q : Fin n → Distribution v)
    (C : Draft v n → Fin v → ℚ) : Prop :=
  (∀ x a, 0 ≤ C x a) ∧
  (∀ x, ∑ a, C x a = draftMass q x) ∧
  (∀ a, ∑ x, C x a = p.mass a)

def acceptance {v n : Nat} (C : Draft v n → Fin v → ℚ) : ℚ :=
  ∑ x, ∑ a, if (∃ j, x j = a) then C x a else 0

/-- Concrete optimization contract, not an algorithm or an open existence claim. -/
def NearOptimalVerifier {v n : Nat} (p : Distribution v)
    (q : Fin n → Distribution v) (epsilon : ℚ)
    (C : Draft v n → Fin v → ℚ) : Prop :=
  0 ≤ epsilon ∧ Lossless p q C ∧
    ∀ D : Draft v n → Fin v → ℚ,
      Lossless p q D → acceptance D ≤ acceptance C + epsilon

/-- The remaining general heterogeneous-draft regime singled out by the source. -/
def HeterogeneousRegime {v n : Nat} (q : Fin n → Distribution v) : Prop :=
  3 ≤ n ∧ ∃ i j a, (q i).mass a ≠ (q j).mass a

-- Bin Huang (@benny108), assisted by OpenAI Codex.
open Finset
variable {Ω : Type} [Fintype Ω] {m v n : ℕ}
variable (w : Ω → ℚ) (X : Ω → Fin m → Draft v n)
  (Y : Ω → Fin m → Fin v) (σ : Ω → Equiv.Perm (Fin m))

def slotLaw (x : Draft v n) (a : Fin v) : ℚ :=
  ∑ b, ∑ i, if X b i = x ∧ Y b (σ b i) = a then w b else 0

theorem slotLossless (p : Distribution v) (q : Fin n → Distribution v)
    (hw : ∀ b, 0 ≤ w b)
    (hx : ∀ x, (∑ b, ∑ i, if X b i = x then w b else 0) = draftMass q x)
    (hy : ∀ a, (∑ b, ∑ i, if Y b i = a then w b else 0) = p.mass a) :
    Lossless p q (slotLaw w X Y σ) := by
  refine ⟨fun x a => sum_nonneg fun b _ => sum_nonneg fun i _ => ?_, ?_, ?_⟩
  · split
    · exact hw b
    · exact le_rfl
  · intro x
    unfold slotLaw
    rw [sum_comm, ← hx x]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : X b i = x <;> simp [h]
  · intro a
    unfold slotLaw
    rw [sum_comm, ← hy a]
    apply sum_congr rfl
    intro b _
    rw [sum_comm, ← Equiv.sum_comp (σ b) (fun i => if Y b i = a then w b else 0)]
    apply sum_congr rfl
    intro i _
    by_cases h : Y b (σ b i) = a <;> simp [h]

theorem slotAcceptance :
    acceptance (slotLaw w X Y σ) =
      ∑ b, ∑ i, if (∃ j, X b i j = Y b (σ b i)) then w b else 0 := by
  unfold acceptance slotLaw
  have push (P : Prop) [Decidable P] {α : Type} [Fintype α] (g : α → ℚ) :
      (if P then ∑ t, g t else 0) = ∑ t, if P then g t else 0 := by
    by_cases h : P <;> simp [h]
  simp_rw [push]
  have swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (f : A → B → C → D → ℚ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    let g : A × B → C × D → ℚ := fun x y => f x.1 x.2 y.1 y.2
    simpa only [Fintype.sum_prod_type,g] using
      (sum_comm (s := univ) (t := univ) (f := g))
  rw [swap]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (X b i)]
  · rw [sum_eq_single (Y b (σ b i))]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp
end BoundlessResearch.Round49.MultiDraft

namespace Auction
open Finset
variable {m : ℕ}
theorem compare (L : ℚ) (reward : Fin m → Fin m → ℚ)
    (u price : Fin m → ℚ) (chosen alternative : Equiv.Perm (Fin m))
    (cover : ∀ i j, L * reward i j ≤ u i + price j)
    (tight : ∀ i, u i + price (chosen i) ≤ (L+1)*reward i (chosen i)) :
    L * (∑ i, reward i (alternative i)) ≤ (L+1) * ∑ i, reward i (chosen i) := by
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ i, (u i + price (alternative i)) := sum_le_sum fun i _ => cover i _
    _ = ∑ i, (u i + price (chosen i)) := by
      rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp alternative price,
        Equiv.sum_comp chosen price]
    _ ≤ _ := sum_le_sum fun i _ => tight i
end Auction

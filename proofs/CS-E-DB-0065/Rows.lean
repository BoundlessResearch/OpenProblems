import Boundless.Problems.Curated.ArmstrongCodeFourThree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Word := Fin 11 → Fin 4
variable {C : Finset Word}

theorem lower (h : IsArmstrong C) : 11 ≤ C.card := by
  classical
  let p : Finset Word → Finset (Fin 11) :=
    fun R => univ.filter fun i => ∀ u ∈ R, ∀ v ∈ R, u i = v i
  have incl : powersetCard 2 (univ : Finset (Fin 11)) ⊆ (powersetCard 2 C).image p := by
    intro T ht
    obtain ⟨u,hu,v,hv,ne,rfl⟩ := h.2 T (mem_powersetCard.mp ht).2
    refine mem_image.mpr ⟨{u,v},mem_powersetCard.mpr ⟨by intro w hw; simp only [mem_insert,mem_singleton] at hw; rcases hw with rfl|rfl <;> assumption,by simp [ne]⟩,?_⟩
    ext i
    simp [p,agree]
    grind
  have a := (card_le_card incl).trans card_image_le
  rw [card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin] at a
  by_contra! m
  have r := a.trans (Nat.choose_le_choose 2 (show C.card ≤ 10 by omega))
  exact (by decide : ¬Nat.choose 11 2 ≤ Nat.choose 10 2) r

def count (C : Finset Word) (i : Fin 11) (b : Fin 4) := (C.filter fun u => u i = b).card

theorem line (C : Finset Word) (i : Fin 11) :
    ∑ u ∈ C, ∑ v ∈ C, (if u i = v i then 1 else 0 : ℕ) =
    ∑ b : Fin 4, (count C i b)^2 := by
  have H : ∀ u ∈ C, u i ∈ (univ : Finset (Fin 4)) := by simp
  rw [← sum_fiberwise_of_maps_to H]
  refine sum_congr rfl ?_
  intro b _
  rw [sq]
  unfold count
  conv => rhs; lhs; rw [card_eq_sum_ones]
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro u hu
  rw [(mem_filter.mp hu).2,one_mul]
  simp [eq_comm, sum_boole]

theorem total (C : Finset Word) (i : Fin 11) :
    ∑ b : Fin 4, count C i b = C.card := by
  have H : ∀ u ∈ C, u i ∈ (univ : Finset (Fin 4)) := by simp
  simpa [count] using sum_fiberwise_of_maps_to H (fun _ => (1 : ℕ))

def pairs (C : Finset Word) := ∑ u ∈ C, ∑ v ∈ C, (agree u v).card
theorem identity (C : Finset Word) :
    pairs C = ∑ i : Fin 11, ∑ b : Fin 4, (count C i b)^2 := by
  simp_rw [← line]
  rw [sum_comm]
  unfold pairs
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := univ)]
  simp [agree, sum_boole]

theorem upper (h : IsArmstrong C) : pairs C ≤ C.card * (2*C.card+9) := by
  classical
  unfold pairs
  calc
    _ ≤ ∑ u ∈ C, ∑ v ∈ C, (2 + if v = u then 9 else 0) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      by_cases e : v = u
      · subst v
        simp [agree]
      · simpa [e] using h.1 u hu v hv (Ne.symm e)
    _ = _ := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl ?_
      intro u hu
      simp [sum_add_distrib,hu,mul_comm]

theorem size (h : IsArmstrong C) : C.card = 11 ∨ C.card = 12 := by
  have a : 11 * C.card^2 ≤ 4 * pairs C := by
    rw [identity,mul_sum]
    have b : ∀ i : Fin 11, C.card^2 ≤ 4 * ∑ j : Fin 4, (count C i j)^2 := by
      intro i
      simpa [total] using sq_sum_le_card_mul_sum_sq (s := univ) (f := count C i)
    simpa using sum_le_sum (s := univ) (fun i _ => b i)
  have m := lower h
  by_contra! e
  have k : 13 ≤ C.card := by omega
  nlinarith [upper h]
theorem step (x : ℕ) : 5*x ≤ x^2+6 := by
  by_cases e : x ≤ 2
  · nlinarith
  · have f : 3 ≤ x := by omega
    nlinarith

theorem tight (h : IsArmstrong C) : pairs C = C.card * (2*C.card+9) := by
  have a : 11 * (5*C.card) ≤ pairs C + 264 := by
    rw [identity]
    have b : ∀ i : Fin 11, 5*C.card ≤ (∑ j : Fin 4, (count C i j)^2) + 24 := by
      intro i
      have e := sum_le_sum (s := univ) (fun j _ => step (count C i j))
      simpa [← mul_sum, total, sum_add_distrib] using e
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => b i)
  apply le_antisymm (upper h)
  rcases size h with k|k <;> rw [k] at a ⊢ <;> omega

theorem exactly (h : IsArmstrong C) (u : Word) (hu : u ∈ C) (v : Word) (hv : v ∈ C)
    (hne : u ≠ v) : (agree u v).card = 2 := by
  classical
  let f (x y : Word) : ℕ := 2 + if y = x then 9 else 0
  have p : ∀ x ∈ C, ∀ y ∈ C, (agree x y).card ≤ f x y := by
    intro x hx y hy
    by_cases e : y = x
    · subst y
      simp [f,agree]
    · simpa [f,e] using h.1 x hx y hy (Ne.symm e)
  have e : pairs C = ∑ x ∈ C, ∑ y ∈ C, f x y := by
    rw [tight h, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro x hx
    simp [f,sum_add_distrib,hx,mul_comm]
  have q := (sum_eq_sum_iff_of_le (fun x hx => sum_le_sum (p x hx))).mp e u hu
  simpa [f,Ne.symm hne] using (sum_eq_sum_iff_of_le (p u hu)).mp q v hv

theorem balanced (h : IsArmstrong C) (i : Fin 11) (b : Fin 4) :
    count C i b = 2 ∨ count C i b = 3 := by
  have e : (∑ j : Fin 11, ∑ a : Fin 4, 5*count C j a) =
      ∑ j : Fin 11, ∑ a : Fin 4, ((count C j a)^2+6) := by
    simp only [← mul_sum,total,sum_add_distrib]
    rw [← identity, tight h]
    rcases size h with k|k <;> norm_num [k]
  have q := (sum_eq_sum_iff_of_le (fun j _ => sum_le_sum (fun a _ =>
    step (count C j a)))).mp e i (mem_univ _)
  have a := (sum_eq_sum_iff_of_le (fun t _ => step (count C i t))).mp q b (mem_univ _)
  by_contra! k
  have z : count C i b ≤ 1 ∨ 4 ≤ count C i b := by omega
  rcases z with l|l <;> nlinarith
theorem lift (h : IsArmstrong C) (m : C.card = 11) :
    ∃ D : Finset Word, IsArmstrong D ∧ D.card = 12 := by
  classical
  have small : ∀ i : Fin 11, ∃ b : Fin 4, count C i b = 2 := by
    intro i
    by_contra! e
    have r := total C i
    have all : ∀ b, count C i b = 3 := fun b => (balanced h i b).resolve_left (e b)
    simp [all,m] at r
  choose v hv using small
  have val : ∀ i b, count C i b + (if v i = b then 1 else 0) = 3 := by
    intro i b
    by_cases eb : v i = b
    · subst b
      simp [hv]
    have alt : count C i b ≠ 2 := by
      intro eq
      have g : ∀ a : Fin 4, count C i a + (if v i = a then 1 else 0) +
          (if b = a then 1 else 0) ≤ 3 := by
        intro a
        by_cases e : v i = a
        · subst a
          simp [hv,Ne.symm eb]
        by_cases f : b = a
        · subst a
          simp [eq,eb]
        simp [e,f]
        rcases balanced h i a with o|o <;> omega
      have z := sum_le_sum (s := univ) (fun a _ => g a)
      simp [sum_add_distrib,total,m] at z
    simp [eb,(balanced h i b).resolve_left alt]
  have same : ∀ u ∈ C, (agree v u).card = 2 := by
    intro u hu
    have a : ∑ i, count C i (u i) = ∑ w ∈ C, (agree w u).card := by
      simp only [count,agree,card_filter]
      rw [sum_comm]
    have b : ∑ w ∈ C, (agree w u).card = 31 := by
      calc
        _ = ∑ w ∈ C, (2 + if w = u then 9 else 0) := by
          refine sum_congr rfl ?_
          intro w hw
          by_cases e : w = u
          · subst w
            simp [agree]
          · simp [exactly h w hw u hu e,e]
        _ = 31 := by simp [sum_add_distrib,hu,m]
    have r := sum_congr (s₁ := (univ : Finset (Fin 11))) rfl (fun i _ => val i (u i))
    rw [sum_add_distrib,a,b] at r
    simp [sum_boole] at r
    unfold agree
    omega
  have outside : v ∉ C := by
    intro vv
    have q := same v vv
    simp [agree] at q
  refine ⟨insert v C,⟨?_,?_⟩,by simp [outside,m]⟩
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hh <;> rcases mem_insert.mp hy with rfl|gg
    · exact False.elim (ne rfl)
    · exact le_of_eq (same y gg)
    · have e : agree x y = agree y x := by ext; simp [agree,eq_comm]
      rw [e]
      exact le_of_eq (same x hh)
    · exact h.1 x hh y gg ne
  · intro T ht
    obtain ⟨x,hx,y,hy,ne,e⟩ := h.2 T ht
    exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,ne,e⟩

theorem reduction : Goal ↔ ∃ D : Finset Word, IsArmstrong D ∧ D.card = 12 := by
  constructor
  · rintro ⟨C,h⟩
    rcases size h with m|m
    · exact lift h m
    · exact ⟨C,h,m⟩
  · rintro ⟨C,h,_⟩
    exact ⟨C,h⟩
end Rows

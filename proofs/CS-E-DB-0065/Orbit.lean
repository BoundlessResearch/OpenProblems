import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Matrix
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

theorem orderFour (x y : Sym) (n : x ≠ y) (t : Sym → ℕ) :
    ∃ p : Equiv.Perm Sym, p 0 = x ∧ p 1 = y ∧ t (p 3) ≤ t (p 2) := by
  let a := Equiv.swap (0 : Sym) x
  have z : a 0 = x := Equiv.swap_apply_left _ _
  have yn : a.symm y ≠ 0 := by
    intro e
    have l := congrArg a e
    rw [Equiv.apply_symm_apply,z] at l
    exact n l.symm
  let b := (Equiv.swap (1 : Sym) (a.symm y)).trans a
  have u : b 0 = x := by
    change a (Equiv.swap 1 (a.symm y) 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) yn.symm,z]
  have v : b 1 = y := by
    change a (Equiv.swap 1 (a.symm y) 1) = y
    rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  rcases le_total (t (b 3)) (t (b 2)) with l|l
  · exact ⟨b,u,v,l⟩
  · refine ⟨(Equiv.swap 2 3).trans b,?_,?_,?_⟩
    · exact (congrArg b (show Equiv.swap (2 : Sym) 3 0 = 0 by decide)).trans u
    · exact (congrArg b (show Equiv.swap (2 : Sym) 3 1 = 1 by decide)).trans v
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using l

theorem uniqueTwo (f : Sym → ℕ) (m : ∑ i, f i = 3)
    (x y : Sym) (hx : f x = 2) (hy : f y = 2) : x = y := by
  by_contra n
  have u : (∑ i ∈ ({x,y} : Finset Sym), f i) ≤ ∑ i, f i := sum_le_sum_of_subset (subset_univ _)
  rw [m] at u
  simp [n,hx,hy] at u

theorem twoCells (t : Sym → Sym → ℕ)
    (rows : ∀ i, ∑ j, t i j = 3) (cols : ∀ j, ∑ i, t i j = 3)
    (h : ∑ i, ∑ j, (t i j).choose 2 = 2) :
    ∃ p q : Equiv.Perm Sym, t (p 0) (q 0) = 2 ∧ t (p 1) (q 1) = 2 ∧
      t (p 0) (q 3) ≤ t (p 0) (q 2) ∧ t (p 3) (q 0) ≤ t (p 2) (q 0) ∧
      ∀ i j : Sym, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → t (p i) (q j) ≤ 1 := by
  let w (r : Sym × Sym) := t r.1 r.2
  have z : ∑ r : Sym × Sym, (w r).choose 2 = 2 := by rw [Fintype.sum_prod_type];exact h
  have le (r : Sym × Sym) : w r ≤ 2 := by
    have v := single_le_sum (f:=fun r => (w r).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ r)
    rw [z] at v
    by_contra! gt
    have u := Nat.choose_le_choose 2 (show 3 ≤ w r by omega)
    exact (by decide : ¬(3 : ℕ).choose 2 ≤ 2) (u.trans v)
  have m : (univ.filter fun r => w r = 2).card = 2 := by
    rw [card_filter]
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro r _
    have := le r
    rcases (show w r = 0 ∨ w r = 1 ∨ w r = 2 by omega) with e|e|e <;> rw [e] <;> decide
  obtain ⟨x,y,n,d⟩ := card_eq_two.mp m
  have eq (r : Sym × Sym) : w r = 2 ↔ r = x ∨ r = y := by
    have u := (show r ∈ univ.filter (fun r => w r = 2) ↔ w r = 2 by simp)
    rw [d] at u
    simpa using u.symm
  have hx := (eq x).mpr (.inl rfl)
  have hy := (eq y).mpr (.inr rfl)
  have nx : x.1 ≠ y.1 := by
    intro e
    have yy : t x.1 y.2 = 2 := by rw [e]; exact hy
    exact n (Prod.ext e (uniqueTwo _ (rows x.1) _ _ hx yy))
  have ny : x.2 ≠ y.2 := by
    intro e
    have yy : t y.1 x.2 = 2 := by rw [e]; exact hy
    exact nx (uniqueTwo (fun i => t i x.2) (cols x.2) _ _ hx yy)
  obtain ⟨p,p0,p1,l⟩ := orderFour _ _ nx (fun i => t i x.2)
  obtain ⟨q,q0,q1,k⟩ := orderFour _ _ ny (t x.1)
  refine ⟨p,q,by rw [p0,q0];exact hx,by rw [p1,q1];exact hy,by rw [p0];exact k,
    by rw [q0];exact l,?_⟩
  intro i j a b
  by_contra! gt
  have u := le (p i,q j)
  change t (p i) (q j) ≤ 2 at u
  rcases (eq (p i,q j)).mp (by exact Nat.le_antisymm u gt) with v|v
  · exact a ⟨p.injective ((congrArg Prod.fst v).trans p0.symm),
      q.injective ((congrArg Prod.snd v).trans q0.symm)⟩
  · exact b ⟨p.injective ((congrArg Prod.fst v).trans p1.symm),
      q.injective ((congrArg Prod.snd v).trans q1.symm)⟩

def second : Label := fun i => match i.val with
  | 0 | 1 | 6 => 0
  | 3 | 4 | 9 => 1
  | 2 | 7 | 10 => 2
  | _ => 3

theorem fourSum (g : Sym → ℕ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 := by
  rw [show (univ : Finset Sym) = {0,1,2,3} by decide]
  simp [Sym,add_assoc]

theorem shape (t : Sym → Sym → ℕ)
    (row : ∀ i, ∑ j, t i j = 3) (col : ∀ j, ∑ i, t i j = 3)
    (h : ∑ i, ∑ j, (t i j).choose 2 = 2) :
    ∃ p q : Equiv.Perm Sym, ∀ i j, t (p i) (q j) = tab first second i j := by
  obtain ⟨p,q,a,b,c,d,l⟩ := twoCells t row col h
  have r (i : Sym) := (fourSum (fun j => t (p i) (q j))).symm.trans
    ((Equiv.sum_comp q (t (p i))).trans (row (p i)))
  have s (j : Sym) := (fourSum (fun i => t (p i) (q j))).symm.trans
    ((Equiv.sum_comp p (fun i => t i (q j))).trans (col (q j)))
  have r0 := r 0
  have s0 := s 0
  have e01 := l 0 1 (by decide) (by decide)
  have e02 := l 0 2 (by decide) (by decide)
  have e03 := l 0 3 (by decide) (by decide)
  have r1 := r 1
  have s1 := s 1
  have e10 := l 1 0 (by decide) (by decide)
  have e12 := l 1 2 (by decide) (by decide)
  have e13 := l 1 3 (by decide) (by decide)
  have r2 := r 2
  have s2 := s 2
  have e20 := l 2 0 (by decide) (by decide)
  have e21 := l 2 1 (by decide) (by decide)
  have e22 := l 2 2 (by decide) (by decide)
  have e23 := l 2 3 (by decide) (by decide)
  have r3 := r 3
  have s3 := s 3
  have e30 := l 3 0 (by decide) (by decide)
  have e31 := l 3 1 (by decide) (by decide)
  have e32 := l 3 2 (by decide) (by decide)
  have e33 := l 3 3 (by decide) (by decide)
  have aa : t (p 0) (q 1) = 0 ∧ t (p 1) (q 0) = 0 := by omega
  have bb : t (p 0) (q 2) = 1 ∧ t (p 2) (q 0) = 1 := by omega
  refine ⟨p,q,?_⟩
  have cases4 : ∀ i : Sym, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl
  · rw [show tab first second 0 0 = 2 by decide];omega
  · rw [show tab first second 0 1 = 0 by decide];omega
  · rw [show tab first second 0 2 = 1 by decide];omega
  · rw [show tab first second 0 3 = 0 by decide];omega
  · rw [show tab first second 1 0 = 0 by decide];omega
  · rw [show tab first second 1 1 = 2 by decide];omega
  · rw [show tab first second 1 2 = 0 by decide];omega
  · rw [show tab first second 1 3 = 1 by decide];omega
  · rw [show tab first second 2 0 = 1 by decide];omega
  · rw [show tab first second 2 1 = 0 by decide];omega
  · rw [show tab first second 2 2 = 1 by decide];omega
  · rw [show tab first second 2 3 = 1 by decide];omega
  · rw [show tab first second 3 0 = 0 by decide];omega
  · rw [show tab first second 3 1 = 1 by decide];omega
  · rw [show tab first second 3 2 = 1 by decide];omega
  · rw [show tab first second 3 3 = 1 by decide];omega
end Rows

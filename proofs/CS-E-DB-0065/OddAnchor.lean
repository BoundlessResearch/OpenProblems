import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Anchors
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def link (C : Finset Word) (i j : Col) : ℕ := extra C i j % 2
def paths (C : Finset Word) (i j : Col) : ℕ :=
  ∑ k, link C i k * link C j k

theorem twiceCount (f : Col → Col → ℕ) (sym : ∀ i j, f i j = f j i)
    (zero : ∀ i, f i i = 0) : ∃ r, (∑ i, ∑ j, f i j) = 2*r := by
  let g (i j : Col) := if i < j then f i j else 0
  have e (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · subst j
      simp [g,zero]
    · simp [g,h,not_lt.mpr h.le,sym i j]
  refine ⟨∑ i, ∑ j, g i j, ?_⟩
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f:=fun i j => g j i),two_mul]

theorem pathSum (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j, paths C i j = 2 * ∑ j, link C i j := by
  unfold paths
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,mul_comm (link C i k)]
  by_cases e : link C i k = 0
  · simp [e]
  have d : extra C k i = 1 := by
    have l := single_le_sum (f:=extra C k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [extraSum h m] at l
    rw [link,symmetric] at e
    omega
  congr 1
  refine Eq.trans ?_ (extraSum h m k)
  apply sum_congr rfl
  intro j _
  rw [link,symmetric]
  by_cases q : j = i
  · rw [q,d]
  have r := extraSum h m k
  rw [← sum_erase_add _ _ (mem_univ i),d] at r
  have a := single_le_sum (f:=extra C k) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨q,mem_univ j⟩)
  omega

theorem oddPath (h : IsArmstrong C) (m : C.card = 12) :
    ∃ b z, b ≠ z ∧ paths C b z % 2 = 1 := by
  by_contra! q
  let g (i j : Col) := if i = j then 0 else paths C i j / 2
  have sym (i j) : paths C i j = paths C j i := by
    unfold paths
    apply sum_congr rfl
    exact fun k _ => Nat.mul_comm _ _
  obtain ⟨a,ha⟩ := twiceCount g (by intro i j; simp only [g,sym i j,eq_comm (a:=i) (b:=j)])
    (by intro i; simp [g])
  obtain ⟨d,hd⟩ := twiceCount (fun i j => extra C i j / 2)
    (by intro i j; rw [symmetric]) (by intro i; simp [extra])
  have t (i) : (∑ j, link C i j) + 2 * (∑ j, extra C i j / 2) = 2 := by
    refine Eq.trans ?_ (extraSum h m i)
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold link
    omega
  have f (i) : (∑ j, link C i j) = 2 * ∑ j, g i j := by
    have e (j) : paths C i j = (if j = i then paths C i i else 0) + 2 * g i j := by
      by_cases ne : i = j
      · subst j
        simp [g]
      simp only [g,ite_eq_right (Ne.symm ne),zero_add,ite_eq_right ne]
      have := q i j ne
      omega
    have u := pathSum h m i
    rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,← mul_sum] at u
    have w : paths C i i = ∑ j, link C i j := by
      apply sum_congr rfl
      intro j _
      rcases (show link C i j = 0 ∨ link C i j = 1 by unfold link; omega) with p|p <;> simp [p]
    simp only [sum_ite_eq',mem_univ,ite_true,w] at u
    omega
  have e := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  simp only [f,sum_add_distrib,← mul_sum,ha,hd,sum_const,card_univ,smul_eq_mul] at e
  have c : Fintype.card Col = 11 := by simp [Col]
  omega

theorem tightAnchor (h : IsArmstrong C) (m : C.card = 12) :
    ∃ b z a : Col, b ≠ z ∧ b ≠ a ∧ z ≠ a ∧ overlap C b a = 2 ∧ overlap C z a = 2 ∧
      ∀ j : Col, j ≠ a → j ≠ b → j ≠ z → overlap C b j = 2 → overlap C z j ≠ 2 := by
  obtain ⟨b,z,bz,p⟩ := oddPath h m
  have lim : paths C b z ≤ 2 := by
    refine le_trans ?_ (extraSum h m b).le
    apply sum_le_sum
    intro i _
    refine le_trans (Nat.mul_le_mul_left (link C b i) (show link C z i ≤ 1 by unfold link;omega)) ?_
    rw [mul_one]
    exact Nat.mod_le _ _
  have one : ∑ k, link C b k * link C z k = 1 := by change paths C b z = 1;omega
  obtain ⟨a,ha,t⟩ := exists_ne_zero_of_sum_ne_zero (by rw [one];decide :
    ∑ k, link C b k * link C z k ≠ 0)
  have d (i : Col) (ne : link C i a ≠ 0) : i ≠ a ∧ overlap C i a = 2 := by
    have y := single_le_sum (f:=extra C i) (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [extraSum h m] at y
    rw [link,extra] at ne
    rw [extra] at y
    by_cases r : a = i
    · simp [r] at ne
    rw [ite_eq_right r] at ne y
    exact ⟨Ne.symm r,by omega⟩
  obtain ⟨ba,x⟩ := d b (left_ne_zero_of_mul t)
  obtain ⟨za,y⟩ := d z (right_ne_zero_of_mul t)
  refine ⟨b,z,a,bz,ba,za,x,y,?_⟩
  intro j ja jb jz bj zj
  rw [← sum_erase_add _ _ ha] at one
  have e := single_le_sum (f:=fun k => link C b k * link C z k) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ja,mem_univ j⟩)
  have w : link C b j * link C z j = 1 := by simp [link,extra,jb,jz,bj,zj]
  omega

def cleanTurn (C : Finset Word) (a b z : Col) : Prop :=
  ∀ j, j ≠ a → j ≠ b → j ≠ z → overlap C b j = 2 → overlap C z j ≠ 2

theorem rotateTurn (h : IsArmstrong C) (m : C.card = 12)
    {a b z y : Col} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (ya : y ≠ a) (yb : y ≠ b) (yz : y ≠ z)
    (x : overlap C a b = 2) (w : overlap C a z = 2)
    (good : cleanTurn C a b z) (by2 : overlap C b y = 2) :
    cleanTurn C b a y := by
  intro j jb ja jy aj yj
  have e := rest h m ab x
  have mem : z ∈ (univ.erase a).erase b := by simp [Ne.symm az,Ne.symm bz]
  rw [← sum_erase_add _ _ mem,extra,ite_eq_right (Ne.symm az),w] at e
  by_cases jz : j = z
  · subst j
    apply good y ya yb yz by2
    rw [overlap,inter_comm,← overlap,yj]
  have k := single_le_sum (f:=extra C a) (fun _ _ => Nat.zero_le _)
    (show j ∈ ((univ.erase a).erase b).erase z by simp [jb,ja,jz])
  rw [extra,ite_eq_right ja,aj] at k
  omega

end Rows

import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Mark21
import ComparatorSolution.Legs
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Mark21 Row16
namespace Pick16
variable {C : Finset Word} {i j : Col}
def score (f : Label) := value 0 (num (eqPairs f)) + value 3 (num (eqPairs f))
def Normal (C : Finset Word) (i j : Col) (t : Col → Label) :=
  Model C t ∧ t i = first ∧ t j = second

theorem keep {t : Col → Label} (g : Normal C i j t) (p : Equiv.Perm Index)
    (d : ∀ r, first (p r) = first r ∧ second (p r) = second r) :
    Normal C i j (rename p t) := by
  refine ⟨⟨renGood p (fun _ => Equiv.refl _) _ g.1.table,?_⟩,?_,?_⟩
  · intro a b
    rw [rename,rename,renMeet,g.1.agree]
  · unfold rename
    rw [g.2.1]
    exact funext fun r => (d r).1
  · unfold rename
    rw [g.2.2]
    exact funext fun r => (d r).2

theorem pick (k : Col) (h : ∃ t, Model C t ∧ t i = first ∧ t j = second) :
    ∃ t, Model C t ∧ t i = first ∧ t j = second ∧ ordered (num (eqPairs (t k))) := by
  classical
  let Q (n : ℕ) := ∃ t, Normal C i j t ∧ score (t k) = n
  have a : ∃ n, Q n := by
    obtain ⟨t,u⟩ := h
    exact ⟨_,t,u,rfl⟩
  obtain ⟨t,u,v⟩ := Nat.find_spec a
  have low (p : Equiv.Perm Index)
      (d : ∀ r, first (p r) = first r ∧ second (p r) = second r)
      (d0 : ∀ j ∈ hi, p j = j ∧ 0 < j ∧ p 0 < j)
      (d3 : ∀ j ∈ hi, p j = j ∧ 3 < j ∧ p 3 < j) :
      score (t k) ≤ value (p 0) (num (eqPairs (t k))) + value (p 3) (num (eqPairs (t k))) := by
    rw [v,← action _ p 0 d0,← action _ p 3 d3]
    exact Nat.find_min' a ⟨_,keep u p d,rfl⟩
  refine ⟨t,u.1,u.2.1,u.2.2,?_,?_⟩
  · have b := low (Equiv.swap 0 1) (by decide) (by decide) (by decide)
    rw [score,Equiv.swap_apply_left,show (Equiv.swap (0 : Index) 1) 3 = 3 by decide] at b
    exact Nat.le_of_add_le_add_right b
  · have b := low (Equiv.swap 3 4) (by decide) (by decide) (by decide)
    rw [score,Equiv.swap_apply_left,show (Equiv.swap (3 : Index) 4) 0 = 0 by decide] at b
    exact Nat.le_of_add_le_add_left b
end Pick16

namespace Mark21
variable {C : Finset Word} {f : Col → Label} {a b : Col}

theorem normalize (g : Model C f) (d : Link C a b) :
    ∃ t, Model C t ∧ t a = first ∧ t b = second := by
  have h := g.table
  have ab := d.ne
  have x := (g.agree a b).symm.trans d.two
  have r (i : Sym) := (margins (f a) (f b) i).trans (h.1 a i)
  have s (j : Sym) : ∑ i, tab (f a) (f b) i j = 3 := by
    rw [← h.1 b j,← margins (f b) (f a) j]
    apply sum_congr rfl
    intro i _
    rw [tab,tab,inter_comm]
  obtain ⟨u,v,t⟩ := shape _ r s ((meetFormula _ _).symm.trans x)
  have m (i j : Sym) : tab first second i j =
      tab (fun k => u.symm (f a k)) (fun k => v.symm (f b k)) i j := by
    rw [← t i j]
    simp only [tab,Equiv.symm_apply_eq]
  obtain ⟨p,hp⟩ := pairAlign _ _ _ _ m
  let q := fun i : Col => if i = a then u else v
  have a0 : ren p (q a) (f a) = first := by
    simp only [q,ite_true];exact funext fun i => (hp i).1
  have b0 : ren p (q b) (f b) = second := by
    simp only [q,ite_eq_right ab.symm];exact funext fun i => (hp i).2
  exact ⟨_,⟨renGood p q f h,fun i j => (g.agree i j).trans
    (renMeet p (q i) (q j) _ _).symm⟩,a0,b0⟩

theorem start (h : IsArmstrong C) (m : C.card = 12) :
    ∃ z ∈ Route.reps, Rep C z := by
  obtain ⟨i,j,k,ij,ik,jk,mi⟩ := marked h m
  obtain ⟨r,hr,_⟩ := number h m i
  have g : Model C (fun j t => r t j) := ⟨toTable h m r hr,transportMeet r hr⟩
  obtain ⟨t,s,x,y,ord⟩ := Pick16.pick k (normalize g ij)
  let P := fun l => eqPairs (t l)
  have ph : feasible P := (reprIff P).mpr ⟨t,s.table,fun _ => rfl⟩
  have u := Rows.rest h m ij.ne.symm (flip ij).two
  have l := single_le_sum (f:=extra C j) (fun _ _ => Nat.zero_le _)
    (show k ∈ (univ.erase j).erase i by simp [ik.ne.symm,jk.symm])
  rw [u,extra,ite_eq_right jk.symm,s.agree] at l
  have dom : domainD (P k) := by
    rw [domainD,← x,← y]
    exact ⟨ph.1 k,(s.agree i k).symm.trans ik.two,ph.2.2 j k jk,
      show meet (t j) (t k) ≤ 2 by omega,noThree ph i j k ij.ne ik.ne jk⟩
  have test := (exactD (ph.1 k)).mpr dom
  rw [Grid.anchors.1,Grid.anchors.2] at test
  have a0 : name t i = Slice.a := by rw [name,x]; exact Grid.anchors.1
  have b0 : name t j = Slice.b := by rw [name,y]; exact Grid.anchors.2
  have p : Rep C (num (P k)) := ⟨t,s,⟨i,mi,a0⟩,⟨j,inheritMark h m ij mi,b0⟩,
    k,inheritMark h m ik mi,rfl⟩
  have v := Grid.covered Route.verified (ph.1 k)
  rw [Ordered16.guardD,show testD Slice.a Slice.b (num (P k)) = true from test,
    Bool.not_true,Bool.false_or,show decide (Row16.ordered (num (P k))) = true from decide_eq_true ord,
    Bool.not_true,Bool.false_or] at v
  obtain ⟨w,e,rw'⟩ := route v p
  exact ⟨w,List.contains_iff_mem.mp e,rw'⟩

theorem least (h : IsArmstrong C) (m : C.card = 12) (rank : ℕ → ℕ) :
    ∃ z ∈ Route.reps, Rep C z ∧ ∀ w ∈ Route.reps, Rep C w → rank z ≤ rank w := by
  classical
  let Q (n : ℕ) := ∃ z ∈ Route.reps, Rep C z ∧ rank z = n
  have e : ∃ n, Q n := by
    obtain ⟨z,k,t⟩ := start h m
    exact ⟨_,z,k,t,rfl⟩
  obtain ⟨z,k,t,r⟩ := Nat.find_spec e
  refine ⟨z,k,t,?_⟩
  intro w i u
  rw [r]
  exact Nat.find_min' e ⟨w,i,u,rfl⟩
end Mark21

import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Batch21_0
import ComparatorSolution.Batch21_1
import ComparatorSolution.Batch21_2
import ComparatorSolution.Batch21_3
import ComparatorSolution.Batch21_4
import ComparatorSolution.Batch21_5
import ComparatorSolution.Batch21_6
import ComparatorSolution.Batch21_7
import ComparatorSolution.Search
import ComparatorSolution.Tree21_0
import ComparatorSolution.Tree21_1
import ComparatorSolution.Tree21_2
import ComparatorSolution.Tree21_3
import ComparatorSolution.Tree21_4
import ComparatorSolution.Tree21_5
import ComparatorSolution.Tree21_6
import ComparatorSolution.Tree21_7

section
-- Fixed21
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer SIMD Missing Quota
namespace Deferred
theorem fixedData {z : ℕ} (kz : z ∈ Route.reps) (f : Col → Label)
    (q : goodTable f) (fa : hits f a) (fb : hits f b) (fz : hits f z) :
    let P := fun i => eqPairs (f i)
    feasible P ∧ good (univ.image P) ∧ within (univ.image P) [a,b,z] ∧
      twice (univ.image P) ∧ complete z (univ.image P) ∧ state (univ.image P) z [b,z] (Six.seed z) := by
  obtain ⟨i,r⟩ := fa
  obtain ⟨j,s⟩ := fb
  obtain ⟨k,w⟩ := fz
  obtain ⟨test,za,zb⟩ := vetted z kz
  let P := fun l => eqPairs (f l)
  have h : feasible P := (reprIff P).mpr ⟨f,q,fun _ => rfl⟩
  have ij : i ≠ j := by rintro rfl;exact (show a ≠ b by decide) (r.symm.trans s)
  have ik : i ≠ k := by rintro rfl;exact za (w.symm.trans r)
  have jk : j ≠ k := by rintro rfl;exact zb (w.symm.trans s)
  have u : domainD (P k) := by
    apply (exactD (h.1 k)).mp
    rw [anchors.1,anchors.2,show num (P k) = z from w]
    exact test
  have ea : fixedA = P i := inj (labels first) (labels _) (anchors.1.trans r.symm)
  have eb : fixedB = P j := inj (labels second) (labels _) (anchors.2.trans s.symm)
  have x : (P i ∩ P j).card = 2 := by rw [← ea,← eb];decide
  have y : (P i ∩ P k).card = 2 := by rw [← ea];exact u.2.1
  let F := univ.image P
  have all : ∀ X ∈ F, small X := by
    intro X m
    obtain ⟨l,_,rfl⟩ := mem_image.mp m
    exact labels _
  have incl (l : Col) : num (P l) ∈ F.image num :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  have anc := extend (incl i) (extend (incl j) (extend (incl k) (show within F [] by simp [within])))
  change num (P i) = a at r
  change num (P j) = b at s
  change num (P k) = z at w
  rw [r,s,w] at anc
  refine ⟨h,⟨all,passAll h _ Subset.rfl⟩,anc,owners h,?_,?_⟩
  case refine_2 =>
    apply start (F:=F) kz ⟨all,passAll h _ Subset.rfl⟩ anc
    intro inS m hm
    obtain ⟨X,hX,eq⟩ := mem_image.mp hm.2.1
    obtain ⟨l,_,rfl⟩ := mem_image.mp hX
    have d := SIMD.different hm
    have li : l ≠ i := by rintro rfl;exact d.1 (eq.symm.trans r)
    have lj : l ≠ j := by rintro rfl;exact d.2.1 (eq.symm.trans s)
    have lk : l ≠ k := by rintro rfl;exact d.2.2 (eq.symm.trans w)
    rw [← eq]
    exact Six.restriction h ea.symm eb.symm (show num (P k) ∈ Six.shallow by rw [w];exact inS)
      ij ik jk li lj lk
  intro t ht outside
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
  obtain ⟨l,_,rfl⟩ := mem_image.mp hX
  change num (P l) ∉ [a,b,z] at outside
  have li : l ≠ i := by rintro rfl;exact outside (by simp [r])
  have lj : l ≠ j := by rintro rfl;exact outside (by simp [s])
  have lk : l ≠ k := by rintro rfl;exact outside (by simp [w])
  obtain ⟨R,qR⟩ := inSlot h i j k l ij ik jk li lj lk x y
  rw [← ea,← eb] at qR
  exact register u w (mem_image_of_mem _ (mem_univ l)) qR


theorem fixedFail {m z q : ℕ} (F : Col → Label)
    (ok : goodTable F) (fa : hits F a) (fb : hits F b) (fz : hits F z)
    (ex : ∀ i, m.testBit i = true → ¬ hits F (column i)) (k : z ∈ Route.reps) (e : TravelLP44.root m z q = 1) : False := by
  let P := fun i => eqPairs (F i)
  obtain ⟨ph,g,w,y,c,l⟩ := fixedData k F ok fa fb fz
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,b,z].Nodup := by simp [ab,za.symm,zb.symm]
  have ls : state (univ.image P) z [b,z] (clear (Six.seed z) m) := by
    intro i t p
    apply SIMD.delete (l i t p)
    apply Bool.eq_false_iff.mpr
    intro j
    obtain ⟨X,hX,eq⟩ := mem_image.mp t.2.1
    obtain ⟨d,_,rfl⟩ := mem_image.mp hX
    exact ex i j ⟨d,eq⟩
  have f : TravelLP44.root m z q = 0 := TravelLP44.fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v ls nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Deferred

end

section
-- Transfer21
namespace Mark21
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def Checks : List (Nat × Nat) → Prop
 | [] => True
 | (z,x)::l => Absent z weight x ∧ Checks l

theorem works : Checks catalog :=
  ⟨ban0,ban1,ban2,ban3,ban4,ban5,ban6,ban7,ban8,ban9,ban10,ban11,ban12,ban13,ban14,ban15,ban16,ban17,ban18,ban19,ban20,ban21,ban22,ban23,ban24,ban25,ban26,ban27,ban28,ban29,ban30,ban31,ban32,ban33,ban34,ban35,ban36,ban37,ban38,ban39,ban40,ban41,ban42,ban43,ban44,ban45,ban46,ban47,ban48,ban49,ban50,ban51,ban52,ban53,ban54,ban55,ban56,ban57,ban58,ban59,ban60,ban61,ban62,ban63,ban64,ban65,ban66,ban67,ban68,ban69,ban70,ban71,ban72,ban73,ban74,ban75,ban76,ban77,ban78,ban79,True.intro⟩

theorem eachOne (l : List (Nat × Nat)) (h : Checks l) (p : Nat × Nat)
    (e : p ∈ l) : Absent p.1 weight p.2 := by
  induction l with
  | nil => simp at e
  | cons q l ih =>
    obtain ⟨z,x⟩ := q
    rw [Checks] at h
    rcases List.mem_cons.mp e with rfl|u
    · exact h.1
    · exact ih h.2 u

theorem represents : ∀ z ∈ Route.reps, z ∈ catalog.map Prod.fst := by decide +kernel

open Boundless.Problems.Curated.ArmstrongCodeFourThree
theorem select (g : Goal) :
    ∃ C f z n, (z,n) ∈ catalog ∧ Chosen C weight f z ∧
      ∀ i, n.testBit i = true → ¬ Transfer.hits f (Bank.column i) := by
  obtain ⟨C,f,z,t⟩ := choose g weight
  obtain ⟨⟨v,n⟩,u,e⟩ := List.mem_map.mp (represents z t.mem)
  change v=z at e
  subst v
  exact ⟨C,f,z,n,u,t,eachOne _ works _ u C f t⟩
end Mark21

end

section
-- Proof
namespace Mark21
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def Trees : List (Nat × Nat) → Prop
  | [] => True
  | (z,m)::l => (∃ q, TravelLP44.root m z q = 1) ∧ Trees l

theorem forest : Trees catalog :=
  ⟨finish0,finish1,finish2,finish3,finish4,finish5,finish6,finish7,finish8,finish9,finish10,finish11,finish12,finish13,finish14,finish15,finish16,finish17,finish18,finish19,finish20,finish21,finish22,finish23,finish24,finish25,finish26,finish27,finish28,finish29,finish30,finish31,finish32,finish33,finish34,finish35,finish36,finish37,finish38,finish39,finish40,finish41,finish42,finish43,finish44,finish45,finish46,finish47,finish48,finish49,finish50,finish51,finish52,finish53,finish54,finish55,finish56,finish57,finish58,finish59,finish60,finish61,finish62,finish63,finish64,finish65,finish66,finish67,finish68,finish69,finish70,finish71,finish72,finish73,finish74,finish75,finish76,finish77,finish78,finish79,True.intro⟩
theorem resolve (l : List (Nat × Nat)) (h : Trees l) (p : Nat × Nat)
    (e : p ∈ l) : ∃ q, TravelLP44.root p.2 p.1 q = 1 := by
  induction l with
  | nil => simp at e
  | cons x l ih =>
    obtain ⟨z,m⟩ := x
    rw [Trees] at h
    rcases List.mem_cons.mp e with rfl|u
    · exact h.1
    · exact ih h.2 u
end Mark21
theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨C,f,z,n,mem,H,ex⟩ := Mark21.select g
  obtain ⟨q,e⟩ := Mark21.resolve _ Mark21.forest _ mem
  obtain ⟨i,_,r⟩ := H.u
  obtain ⟨j,_,s⟩ := H.v
  obtain ⟨k,_,w⟩ := H.w
  exact Deferred.fixedFail f H.s.table ⟨i,r⟩ ⟨j,s⟩ ⟨k,w⟩ ex H.mem e

end

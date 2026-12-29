import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Walk38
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
    (ex : ∀ i, m.testBit i = true → ¬ hits F (column i)) (k : z ∈ Route.reps) (e : Walk38.root m z q = 1) : False := by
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
  have f : Walk38.root m z q = 0 := Walk38.fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v ls nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Deferred

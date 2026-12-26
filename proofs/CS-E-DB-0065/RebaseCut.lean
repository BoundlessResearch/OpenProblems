import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Quota
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer SIMD Missing
namespace Quota
theorem start {F : Family} {z : ℕ} (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z])
    (t : z ∈ Six.shallow → Six.tightRows z F) : state F z [b,z] (Six.seed z) := by
  unfold Six.seed
  split
  next u => exact Six.narrower k g w (t u)
  next => exact Missing.ready k g w
theorem initialData {z : ℕ} (kz : z ∈ Route.reps) (q0 : present z) :
    ∃ P : Col → Pattern, feasible P ∧ good (univ.image P) ∧ within (univ.image P) [a,b,z] ∧
      twice (univ.image P) ∧ complete z (univ.image P) ∧ state (univ.image P) z [b,z] (Six.seed z) := by
  obtain ⟨f,q,⟨i,r⟩,⟨j,s⟩,k,w⟩ := q0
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
  refine ⟨P,h,⟨all,passAll h _ Subset.rfl⟩,anc,owners h,?_,?_⟩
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
  have li : l ≠ i := by rintro rfl;exact outside (by simp [r])
  have lj : l ≠ j := by rintro rfl;exact outside (by simp [s])
  have lk : l ≠ k := by rintro rfl;exact outside (by simp [w])
  obtain ⟨R,qR⟩ := inSlot h i j k l ij ik jk li lj lk x y
  rw [← ea,← eb] at qR
  exact register u w (mem_image_of_mem _ (mem_univ l)) qR


end Quota

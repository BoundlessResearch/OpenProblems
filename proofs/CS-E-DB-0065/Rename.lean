import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Transfer
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Slice
namespace Transfer
def hits (f : Col → Label) (x : ℕ) := ∃ i, num (eqPairs (f i)) = x
def present (z : ℕ) := ∃ f, goodTable f ∧ hits f a ∧ hits f b ∧ hits f z

theorem existsThird (g : Goal) : ∃ z, testD a b z = true ∧ present z := by
  obtain ⟨P,i,j,k,h,r,s,_,_,_,u⟩ := catalogGoal.mp g
  obtain ⟨f,q,e⟩ := (reprIff _).mp h
  have z := (exactD u.1).mpr u
  rw [anchors.1,anchors.2] at z
  exact ⟨_,z,f,q,⟨i,by rw [e,r];exact anchors.1⟩,⟨j,by rw [e,s];exact anchors.2⟩,k,congrArg num (e k)⟩

theorem noD : ¬ present d := by
  rintro ⟨f,q,⟨i,r⟩,⟨j,s⟩,k,w⟩
  let P := fun l => eqPairs (f l)
  have h : feasible P := (reprIff P).mpr ⟨f,q,fun _ => rfl⟩
  have ij : i ≠ j := by rintro rfl;exact (show a ≠ b by decide) (r.symm.trans s)
  have ik : i ≠ k := by rintro rfl;exact (show a ≠ d by decide) (r.symm.trans w)
  have jk : j ≠ k := by rintro rfl;exact (show b ≠ d by decide) (s.symm.trans w)
  have u : domainD (P k) := by
    apply (exactD (h.1 k)).mp
    rw [anchors.1,anchors.2,show num (P k) = d from w]
    decide
  have ea : fixedA = P i := inj (labels first) (labels _) (anchors.1.trans r.symm)
  have eb : fixedB = P j := inj (labels second) (labels _) (anchors.2.trans s.symm)
  have x : (P i ∩ P j).card = 2 := by rw [← ea,← eb];decide
  have y : (P i ∩ P k).card = 2 := by rw [← ea];exact u.2.1
  refine removed (D:=P k) (F:=univ.image P) w u (ea.symm ▸ mem_image_of_mem P (mem_univ i))
    (eb.symm ▸ mem_image_of_mem P (mem_univ j)) (mem_image_of_mem P (mem_univ k)) ?_ (passAll h)
  unfold cells validAt
  rw [ea,eb]
  intro R hr
  obtain ⟨l,t⟩ := ownerAt h i j k ij ik jk x y R hr
  exact ⟨_,mem_image_of_mem P (mem_univ l),t⟩

def rename (p : Equiv.Perm Index) (f : Col → Label) := fun i => ren p (Equiv.refl Sym) (f i)
theorem take (p : Equiv.Perm Index) (s : E) {f : Col → Label} (t : hits f (code p s)) :
    hits (rename p f) (code id s) := by
  obtain ⟨i,e⟩ := t
  have r := inj (labels (f i)) (tiny p s) (e.trans (numeric p s).symm)
  have j : send p (eqPairs (rename p f i)) = send p (patt s) :=
    (renEdges p (Equiv.refl Sym) (f i)).trans r
  have k : eqPairs (rename p f i) = patt s := Finset.map_injective _ j
  exact ⟨i,(congrArg num k).trans (each s)⟩
end Transfer

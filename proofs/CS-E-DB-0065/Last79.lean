import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Stock
import ComparatorSolution.Legs
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer
namespace Bank
def possible (z : ℕ) := ∃ F : Family, good F ∧ within F [a,b,z] ∧ full z F

theorem vetted : ∀ z ∈ Route.reps, testD a b z = true ∧ z ≠ a ∧ z ≠ b := by decide +kernel

theorem numeric {z : ℕ} (kz : z ∈ Route.reps) (q0 : present z) : possible z := by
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
  refine ⟨F,⟨all,passAll h _ Subset.rfl⟩,anc,stock u w (P:=P) ?_⟩
  unfold cells validAt
  rw [ea,eb]
  exact ownerAt h i j k ij ik jk x y

def remaining := Route.reps.erase Slice.d
theorem count : remaining.length = 79 ∧ remaining.Nodup := by decide +kernel
theorem need (g : Goal) : ∃ z ∈ remaining, possible z := by
  obtain ⟨z,k,n,t⟩ := Route.narrowed g
  exact ⟨z,(List.mem_erase_of_ne n).mpr k,numeric k t⟩
theorem close (e : ∀ z ∈ remaining, ¬ possible z) : ¬ Goal := by
  intro g
  obtain ⟨z,k,t⟩ := need g
  exact e z k t
end Bank

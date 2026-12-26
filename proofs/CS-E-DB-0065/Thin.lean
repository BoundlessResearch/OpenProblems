import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.CutMask
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer SIMD Missing
namespace Six
def tightRows (z : ℕ) (F : Family) := ∀ i, actual F z i → test (column i) = 2
def valid (z : ℕ) := ∃ F : Family, good F ∧ within F [a,b,z] ∧ twice F ∧
  complete z F ∧ tightRows z F
theorem validOf {z : ℕ} (inS : z ∈ shallow) (kz : z ∈ Route.reps) (q0 : present z) :
    valid z := by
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
  refine ⟨F,⟨all,passAll h _ Subset.rfl⟩,anc,owners h,?_,?_⟩
  case refine_2 =>
    intro m hm
    obtain ⟨X,hX,eq⟩ := mem_image.mp hm.2.1
    obtain ⟨l,_,rfl⟩ := mem_image.mp hX
    have d := SIMD.different hm
    have li : l ≠ i := by rintro rfl;exact d.1 (eq.symm.trans r)
    have lj : l ≠ j := by rintro rfl;exact d.2.1 (eq.symm.trans s)
    have lk : l ≠ k := by rintro rfl;exact d.2.2 (eq.symm.trans w)
    rw [← eq]
    exact restriction h ea.symm eb.symm (show num (P k) ∈ shallow by rw [w];exact inS)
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


def thin (z : ℕ) := allow (initial z) (tags 0xc78e38007).mid
theorem liftTest {x : ℕ} (e : tally 5 x = 2) : tally 4 x = 2 := by
  simp only [tally] at e ⊢
  split_ifs at * <;> omega

theorem narrower {F : Family} {z : ℕ} (k : z ∈ Route.reps) (g : good F)
    (w : within F [a,b,z]) (d : tightRows z F) : state F z [b,z] (thin z) := by
  intro i h n
  apply keep (ready k g w i h n)
  have t := d i h
  unfold test at t
  rw [Nat.and_comm] at t
  have e := liftTest t
  have a0 := tag h.1 (show 0xc78e38007 < 2^66 by decide) (by omega) (by omega)
  simpa [e,SIMD.slot] using a0

def search (z q : ℕ) := Missing.walk z 8 (used [b,z]) (both [b,z]) (thin z) q
theorem reject {z q : ℕ} (u : z ∈ shallow) (v : search z q ≠ 0) : ¬ present z := by
  have k := List.mem_of_mem_erase (List.mem_of_mem_erase
    (List.mem_filter.mp (List.mem_filter.mp u).1).1)
  intro e
  obtain ⟨F,g,w,h,c,d⟩ := validOf u k e
  apply v
  exact Missing.preserve g w h c (K:=[b,z]) (by simp) (by simp)
    (fun x hx => w x (List.mem_cons_of_mem _ hx)) (narrower k g w d)
end Six

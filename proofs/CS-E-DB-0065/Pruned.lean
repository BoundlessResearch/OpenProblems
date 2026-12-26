import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.CutWalk
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota
variable (table : ℕ → Cut)
def branch (z i q : ℕ) := walk table z 7 (used [column i,b,z]) (both [column i,b,z])
    (Swift.move z (used [b,z]) (Six.seed z) i) q
def covered (z m : ℕ) := ∀ i, m.testBit i = true → ∃ q, branch table z i q ≠ 0
variable {table} {z i r m q t : ℕ}
theorem allBranches (k : z ∈ Route.reps) (d : r < 66 ∧ (both [a,b,z]).testBit r = false)
    (h : covered table z (avail (Six.seed z) r)) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  obtain ⟨i,t,j,e⟩ := oneMore d.1 c l (by simp) (by simp) y d.2
  obtain ⟨q,n⟩ := h i e
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,column i,b,z].Nodup := by
    have dif := SIMD.different t
    simp [dif.1.symm,dif.2.1,dif.2.2,ab,za.symm,zb.symm]
  exact n (fails table k ph g w y c (K:=[column i,b,z]) (n:=7) (by simp) (by simp)
    (extend t.2.1 v) (Swift.advance k g w t j v l) nd rfl q)

theorem leaf (d : branch table z i q = 1) : covered table z (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst k
  exact ⟨q,by rw [d];decide⟩

theorem join (p : covered table z m) (h : covered table z t) : covered table z (m ||| t) := by
  intro k e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (p k) (h k)

theorem finishMask (e : avail (Six.seed z) r = m) (h : covered table z m) :
    covered table z (avail (Six.seed z) r) := e.symm ▸ h
end Quota

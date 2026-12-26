import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Residual
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Six
def seed (z : ℕ) := if z ∈ shallow then thin z else initial z
def branch (z i q : ℕ) := Missing.walk z 7 (used [column i,b,z]) (both [column i,b,z])
    (move z (used [b,z]) (seed z) i) q
def covered (z m : ℕ) := ∀ i, m.testBit i = true → ∃ q, branch z i q ≠ 0

variable {z i r m q t : ℕ}
theorem beginAt (k : z ∈ Route.reps) (u : present z) :
    ∃ F, good F ∧ within F [a,b,z] ∧ twice F ∧ complete z F ∧ state F z [b,z] (seed z) := by
  unfold seed
  split
  next l =>
    obtain ⟨F,g,w,h,c,d⟩ := validOf l k u
    exact ⟨F,g,w,h,c,narrower k g w d⟩
  next =>
    obtain ⟨F,g,w,h,c⟩ := richOf k u
    exact ⟨F,g,w,h,c,ready k g w⟩

theorem allBranches (k : z ∈ Route.reps) (d : r < 66 ∧ (both [a,b,z]).testBit r = false)
    (h : covered z (avail (seed z) r)) : ¬ present z := by
  intro u
  obtain ⟨F,g,w,y,c,l⟩ := beginAt k u
  have v : within F [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  obtain ⟨i,t,j,e⟩ := oneMore d.1 c l (by simp) (by simp) y d.2
  obtain ⟨q,n⟩ := h i e
  exact n (Missing.preserve g w y c (K:=[column i,b,z]) (by simp) (by simp)
    (extend t.2.1 v) (advanceAll g w t j v l))

theorem leaf (d : branch z i q = 1) : covered z (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst k
  exact ⟨q,by rw [d];decide⟩

theorem join (p : covered z m) (h : covered z t) : covered z (m ||| t) := by
  intro k e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (p k) (h k)

theorem finishMask (e : avail (seed z) r = m) (h : covered z m) :
    covered z (avail (seed z) r) := e.symm ▸ h
end Six

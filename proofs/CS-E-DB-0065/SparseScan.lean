import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SparseLoad
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Sparse
def scan (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := q%128
    if q ≠ 0 ∧ r < 66 ∧ (V ||| (U &&& a)).testBit r = false then
      let m := avail s r
      if (U ||| a).testBit r = false ∧ m = 2^m.log2 then q/128 else
      visit (fun i => scan z n (U ||| column i) (V ||| (U &&& column i))
        (update U s i)) 200 m (q/128)
    else 0
variable {z n q : ℕ} {K : List ℕ} {F : Family} {s : Load}

theorem emptyScan (n U V : ℕ) (s : Load) : scan z n U V s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [scan,ne_eq,not_true_eq_false,false_and,ite_false]

theorem fails (g : good F) (w : within F [a,b,z]) (h : twice F) (c : complete z F)
    (b0 : b ∈ K) (z0 : z ∈ K) (v : within F K) (l : state F z K s) :
    scan z n (used K) (both K) s q = 0 := by
  induction n generalizing K q s with
  | zero => rfl
  | succ n ih =>
    by_contra t
    rw [scan] at t
    dsimp only at t
    split at t
    next e =>
      obtain ⟨i,y,u,j⟩ := oneMore e.2.1 c l b0 z0 h e.2.2
      split at t
      next p => exact twoMore e.2.1 c l b0 z0 h p.1 p.2
      next =>
        obtain ⟨a1,nt⟩ := selected (fun _ => emptyScan _ _ _ _) t j
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (retain g w y u v l))
    next => exact t rfl

def branch (z i q : ℕ) := scan z 7 (used [column i,b,z]) (both [column i,b,z])
    (update (used [b,z]) (Six.seed z) i) q
def covered (z m : ℕ) := ∀ i, m.testBit i = true → ∃ q, branch z i q ≠ 0

variable {z i r m q t : ℕ}
theorem allBranches (k : z ∈ Route.reps) (d : r < 66 ∧ (both [a,b,z]).testBit r = false)
    (h : covered z (avail (Six.seed z) r)) : ¬ present z := by
  intro u
  obtain ⟨F,g,w,y,c,l⟩ := Six.beginAt k u
  have v : within F [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  obtain ⟨i,t,j,e⟩ := oneMore d.1 c l (by simp) (by simp) y d.2
  obtain ⟨q,n⟩ := h i e
  exact n (fails g w y c (K:=[column i,b,z]) (by simp) (by simp)
    (extend t.2.1 v) (retain g w t j v l))

theorem leaf (d : branch z i q = 1) : covered z (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  subst k
  exact ⟨q,by rw [d];decide⟩

theorem join (p : covered z m) (h : covered z t) : covered z (m ||| t) := by
  intro k e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (p k) (h k)

theorem finishMask (e : avail (Six.seed z) r = m) (h : covered z m) :
    covered z (avail (Six.seed z) r) := e.symm ▸ h
end Sparse

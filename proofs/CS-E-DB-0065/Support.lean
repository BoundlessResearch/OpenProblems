import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Fees
open Rows Finset
namespace Packed
abbrev Domains := List (List ℕ)
def live (F : Family) (T : Domains) := ∀ b ∈ T, ∃ x ∈ b, x ∈ F.image num
def keep (A K : List ℕ) (T : Domains) (x : ℕ) :=
  T.all fun b => b.any fun y => accept A (y::x::K)
def step (A K : List ℕ) (done : Domains) : Domains → Domains
  | [] => done.reverse
  | b::bs => step A K ((b.filter (keep A K (done ++ bs)))::done) bs
def start (A K : List ℕ) (T : Domains) :=
  T.map fun b => b.filter fun x => accept A (x::K)
def wipes (A K : List ℕ) : ℕ → Domains → Bool
  | 0,T => T.any List.isEmpty
  | k+1,T => T.any List.isEmpty || wipes A K k (step A K [] T)
def excludes (A : List ℕ) (T : Domains) (I J : List ℕ) (k : ℕ) :=
  I.all fun x => J.all fun y =>
    let K := x::y::A
    !accept A K || wipes A K k (start A K T)
variable {F : Family} {A K : List ℕ} {T : Domains}
theorem extend {x : ℕ} (h : x ∈ F.image num) (w : within F K) : within F (x::K) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|c
  · exact h
  · exact w y c

theorem survive (g : good F) (a : within F A) (b : within F K) (l : live F T) :
    live F (start A K T) := by
  intro t ht
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp ht
  obtain ⟨x,h,u⟩ := l q m
  exact ⟨x,List.mem_filter.mpr ⟨h,accepts g a (extend u b)⟩,u⟩

theorem advance (g : good F) (a : within F A) (b : within F K) (done : Domains)
    (p : live F done) (l : live F T) : live F (step A K done T) := by
  induction T generalizing done with
  | nil =>
    rw [step]
    exact fun q m => p q (List.mem_reverse.mp m)
  | cons s ss ih =>
    have t : live F ss := fun q m => l q (List.mem_cons_of_mem _ m)
    rw [step]
    refine ih _ ?_ t
    intro q m
    rcases List.mem_cons.mp m with rfl|v
    · obtain ⟨x,h,u⟩ := l s (List.mem_cons_self ..)
      refine ⟨x,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩,u⟩
      intro z hz
      obtain ⟨y,j,r⟩ := (List.mem_append.mp hz).elim (p z) (t z)
      exact List.any_eq_true.mpr ⟨y,j,accepts g a (extend r (extend u b))⟩
    · exact p q v

theorem persists (g : good F) (a : within F A) (b : within F K) (l : live F T) (k : ℕ) :
    wipes A K k T = false := by
  have h (S : Domains) (q : live F S) : S.any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro z m
    obtain ⟨x,hx,_⟩ := q z m
    cases z
    · simp at hx
    · simp
  induction k generalizing T with
  | zero => exact h T l
  | succ k ih => rw [wipes,h T l,Bool.false_or,ih (advance g a b [] (by simp [live]) l)]

theorem protectedPair (g : good F) (a : within F A) (l : live F T)
    {I J : List ℕ} (i : ∃ x ∈ I, x ∈ F.image num) (j : ∃ y ∈ J, y ∈ F.image num)
    (k : ℕ) : excludes A T I J k ≠ true := by
  obtain ⟨x,m,u⟩ := i
  obtain ⟨y,n,v⟩ := j
  intro t
  have o := List.all_eq_true.mp (List.all_eq_true.mp t x m) y n
  have b := extend u (extend v a)
  simp only [accepts g a b,Bool.not_true,Bool.false_or,persists g a b (survive g a b l),
    Bool.false_eq_true] at o
end Packed

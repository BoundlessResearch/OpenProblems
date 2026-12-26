import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Tags
open Rows Finset
namespace Cached
open Packed
abbrev Bins := List (List Tag)
def has (P : Tag → Prop) (T : Bins) := ∀ b ∈ T, ∃ x ∈ b, P x
def test (f : Tag → Tag → Bool) (T : Bins) (x : Tag) :=
  T.all fun b => b.any (f x)
def sweep (f : Tag → Tag → Bool) (done : Bins) : Bins → Bins
  | [] => done.reverse
  | b::bs => sweep f ((b.filter (test f (done ++ bs)))::done) bs
def empties (f : Tag → Tag → Bool) : ℕ → Bins → Bool
  | 0,T => T.any List.isEmpty
  | k+1,T => T.any List.isEmpty || empties f k (sweep f [] T)
variable {P : Tag → Prop} {f : Tag → Tag → Bool} {T : Bins}
theorem advance (g : ∀ x, P x → ∀ y, P y → f x y = true) (done : Bins)
    (p : has P done) (l : has P T) : has P (sweep f done T) := by
  induction T generalizing done with
  | nil =>
    rw [sweep]
    exact fun q m => p q (List.mem_reverse.mp m)
  | cons s ss ih =>
    have t : has P ss := fun q m => l q (List.mem_cons_of_mem _ m)
    rw [sweep]
    refine ih _ ?_ t
    intro q m
    rcases List.mem_cons.mp m with rfl|v
    · obtain ⟨x,h,u⟩ := l s (List.mem_cons_self ..)
      refine ⟨x,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩,u⟩
      intro z hz
      obtain ⟨y,j,r⟩ := (List.mem_append.mp hz).elim (p z) (t z)
      exact List.any_eq_true.mpr ⟨y,j,g x u y r⟩
    · exact p q v

theorem persists (g : ∀ x, P x → ∀ y, P y → f x y = true) (l : has P T) (k : ℕ) :
    empties f k T = false := by
  have h (S : Bins) (q : has P S) : S.any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro z m
    obtain ⟨x,hx,_⟩ := q z m
    cases z
    · simp at hx
    · simp
  induction k generalizing T with
  | zero => exact h T l
  | succ k ih => rw [empties,h T l,Bool.false_or,ih (advance g [] (by simp [has]) l)]

def reject (A K C : List ℕ) (U : Packed.Domains) (k : ℕ) :=
  let T := start A K U
  T.any List.isEmpty || empties (link A (C.map (cost K))) k (T.map (List.map (tag K C)))
def excludes (A : List ℕ) (U : Packed.Domains) (I J : List ℕ) (k : ℕ) :=
  I.all fun x => J.all fun y =>
    let K := x::y::A
    !accept A K || reject A K [x,y] U k

variable {F : Family} {A K C : List ℕ} {U : Packed.Domains}
theorem sound (g : good F) (a : within F A) (w : within F K) (s : C ⊆ K) (l : live F U)
    (k : ℕ) : reject A K C U k = false := by
  let Q := fun x => ∃ n ∈ F.image num, x = tag K C n
  have t := survive g a w l
  have p : has Q ((start A K U).map (List.map (tag K C))) := by
    intro b m
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,h,u⟩ := t b r
    exact ⟨_,List.mem_map.mpr ⟨x,h,rfl⟩,x,u,rfl⟩
  have y : ∀ x, Q x → ∀ z, Q z → link A (C.map (cost K)) x z = true := by
    rintro _ ⟨x,i,rfl⟩ _ ⟨z,j,rfl⟩
    exact linked g a w i j s
  have h : (start A K U).any List.isEmpty = false := Packed.persists g a w t 0
  rw [reject,h,Bool.false_or,persists y p]

theorem protectedPair (g : good F) (a : within F A) (l : live F U)
    {I J : List ℕ} (i : ∃ x ∈ I, x ∈ F.image num) (j : ∃ y ∈ J, y ∈ F.image num)
    (k : ℕ) : excludes A U I J k ≠ true := by
  obtain ⟨x,m,u⟩ := i
  obtain ⟨y,n,v⟩ := j
  intro t
  have o := List.all_eq_true.mp (List.all_eq_true.mp t x m) y n
  have b := extend u (extend v a)
  have h : [x,y] ⊆ x::y::A := by simp
  simp only [accepts g a b,Bool.not_true,Bool.false_or,sound g a b h l,Bool.false_eq_true] at o
end Cached

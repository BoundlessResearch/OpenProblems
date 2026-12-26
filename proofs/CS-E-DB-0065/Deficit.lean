import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Shared
open Bank Packed Plane Rows SIMD Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Missing

def walk (z : ℕ) : ℕ → ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | n+1,U,V,s,q =>
    let r := q%128
    if q ≠ 0 ∧ r < 66 ∧ (V ||| (U &&& a)).testBit r = false then
      let m := avail s r
      if (U ||| a).testBit r = false ∧ m = 2^m.log2 then q/128 else
      visit (fun i => walk z n (U ||| column i) (V ||| (U &&& column i))
        (move z U s i)) 200 m (q/128)
    else 0
def initial (z : ℕ) := clear (tight z) (layers 66 0 (a &&& z)).one
theorem ready {F : Family} {z : ℕ} (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z]) :
    state F z [b,z] (initial z) := by
  intro i h n
  have e := of_decide_eq_true (three g (w a (by simp)) (w z (by simp)) h.2.1)
  have u := ((e.resolve_left (vetted z k).2.1.symm).resolve_left
    (SIMD.different h).1.symm).resolve_left (SIMD.different h).2.2.symm
  exact delete (tighter k i h n) (unusable h.1 (Nat.and_lt_two_pow _ (width z k).1) u)

def tryPlan (z q : ℕ) := walk z 8 (used [b,z]) (both [b,z]) (initial z) q

variable {z n q : ℕ} {K : List ℕ} {F : Family} {s : Load}

theorem emptyPlan (n U V : ℕ) (s : Load) : walk z n U V s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [walk,ne_eq,not_true_eq_false,false_and,ite_false]

theorem preserve (g : good F) (w : within F [a,b,z]) (h : twice F) (c : complete z F)
    (b0 : b ∈ K) (z0 : z ∈ K) (v : within F K) (l : state F z K s) :
    walk z n (used K) (both K) s q = 0 := by
  induction n generalizing K q s with
  | zero => rfl
  | succ n ih =>
    by_contra t
    rw [walk] at t
    dsimp only at t
    split at t
    next e =>
      obtain ⟨i,y,u,j⟩ := oneMore e.2.1 c l b0 z0 h e.2.2
      split at t
      next p => exact twoMore e.2.1 c l b0 z0 h p.1 p.2
      next =>
        obtain ⟨a1,nt⟩ := selected (fun _ => emptyPlan _ _ _ _) t j
        exact nt (ih (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
          (extend y.2.1 v) (advanceAll g w y u v l))
    next => exact t rfl

theorem rule (k : z ∈ Route.reps) (v : tryPlan z q ≠ 0) : ¬ rich z := by
  rintro ⟨F,g,w,h,c⟩
  apply v
  exact preserve g w h c (K:=[b,z]) (by simp) (by simp)
    (fun x hx => w x (List.mem_cons_of_mem _ hx)) (ready k g w)

def verifyAll : List ℕ → List ℕ → Bool
  | [],[] => true
  | z::zs,q::qs => (tryPlan z q == 1) && verifyAll zs qs
  | _,_ => false
theorem extract {zs qs : List ℕ} {x : ℕ} (v : verifyAll zs qs = true) (k : x ∈ zs) :
    ∃ q, tryPlan x q = 1 := by
  induction zs generalizing qs with
  | nil => simp at k
  | cons z zs ih =>
    cases qs with
    | nil => simp [verifyAll] at v
    | cons q qs =>
      rw [verifyAll,Bool.and_eq_true,beq_iff_eq] at v
      rcases List.mem_cons.mp k with rfl|m
      · exact ⟨q,v.1⟩
      exact ih v.2 m

theorem finish {plans : List ℕ} (v : verifyAll openCases plans = true) : ¬ Goal := by
  intro g
  obtain ⟨z,h,t⟩ := focus g
  obtain ⟨q,l⟩ := extract v h
  have r := List.mem_of_mem_erase (List.mem_of_mem_erase h)
  exact rule r (q:=q) (by rw [l];decide) t
end Missing

import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Cache
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Cached
open Packed
def trial (a b : ℕ) (S : Store) (D : Pattern) (u : ℕ) :=
  let i := codes[u % 66]?.getD ∅
  let j := codes[u / 66 % 66]?.getD ∅
  let rem := codes.filter fun k => decide (k ∈ cells D ∧ k ≠ i ∧ k ≠ j)
  let L := pull a b (num D) S
  decide (i ∈ cells D ∧ j ∈ cells D) &&
    excludes [a,b,num D] (rem.map L) (L i) (L j) 6

def scan (a b : ℕ) (S : Store) : List Pattern → ℕ → Bool
  | [],_ => true
  | D::ds,u => trial a b S D u && scan a b S ds (u/4356)

theorem locate {a b : ℕ} {S : Store} {ds : List Pattern} {u : ℕ}
    (c : scan a b S ds u = true) {D : Pattern} (t : D ∈ ds) : ∃ v, trial a b S D v = true := by
  induction ds generalizing u with
  | nil => simp at t
  | cons d ds ih =>
    rw [scan,Bool.and_eq_true] at c
    rcases List.mem_cons.mp t with rfl|q
    · exact ⟨_,c.1⟩
    · exact ih c.2 q

def finalCheck := scan (num fixedA) (num fixedB) bank scope Packed.order

theorem close (c : finalCheck = true) : ¬ Goal := by
  classical
  intro g
  obtain ⟨D,m,F,a,b,d,u,v⟩ := setGoal g
  have h : D ∈ scope := List.mem_filter.mpr ⟨m.1,(exactD m.1).mpr m⟩
  obtain ⟨w,z⟩ := locate c h
  let H := F.filter small
  have ok : good H := ⟨fun _ j => (mem_filter.mp j).2,v H (filter_subset _ _)⟩
  have anc : within H [num fixedA,num fixedB,num D] :=
    extend (mem_image_of_mem _ (mem_filter.mpr ⟨a,labels first⟩))
      (extend (mem_image_of_mem _ (mem_filter.mpr ⟨b,labels second⟩))
        (extend (mem_image_of_mem _ (mem_filter.mpr ⟨d,tile m.1⟩)) (by simp [within])))
  have atR (R : Piece) (r : R ∈ cells D) :
      ∃ x ∈ pull (num fixedA) (num fixedB) (num D) bank R, x ∈ H.image num := by
    obtain ⟨X,j,k⟩ := u R r
    exact ⟨_,access m k,mem_image_of_mem _ (mem_filter.mpr ⟨j,tile k.1⟩)⟩
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at z
  refine protectedPair ok anc ?_ (atR _ z.1.1) (atR _ z.1.2) 6 z.2
  intro t ht
  obtain ⟨R,k,rfl⟩ := List.mem_map.mp ht
  exact atR R (of_decide_eq_true (List.mem_filter.mp k).2).1
end Cached

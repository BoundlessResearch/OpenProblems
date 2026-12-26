import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Pruned
import ComparatorSolution.BookFast
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota
open Grid Boundless.Problems.Curated.ArmstrongCodeFourThree

def excluded (m : ℕ) := ∀ i, m.testBit i = true → ¬ present (column i)

def batch (s : Transfer.E) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (i,p,r)::t =>
    if verify Route.L Route.R (fun _ => true) (column i) ⟨p,r,s⟩ then
      2^i ||| batch s t
    else 0

theorem extendMask {m n : ℕ} (s : Transfer.E) (t : List (ℕ × ℕ × ℕ))
    (e : excluded m) {w : ℕ} (u : ¬ present w) (r : code id s = w)
    (v : m ||| batch s t = n) : excluded n := by
  subst n
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with a|a
  · exact e i a
  induction t with
  | nil => simp [batch] at a
  | cons l tail ih =>
    obtain ⟨j,p,q⟩ := l
    rw [batch] at a
    split at a
    next b =>
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at a
      rcases a with eq|a
      · subst j
        intro g
        have b' : verify Route.L Route.R (fun x => x == w) (column i) ⟨p,q,s⟩ = true := by
          simpa only [verify,r,beq_self_eq_true] using b
        obtain ⟨x,k,y⟩ := transport b' g
        exact u ((eq_of_beq k : x = w) ▸ y)
      exact ih a
    next => simp at a

theorem zeroMask : excluded 0 := by simp [excluded]

def root (m z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (clear (Six.seed z) m) q
theorem done {m z q : ℕ} (ex : excluded m) (k : z ∈ Route.reps) (e : root m z q = 1) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,b,z].Nodup := by simp [ab,za.symm,zb.symm]
  have ls : state (univ.image P) z [b,z] (clear (Six.seed z) m) := by
    intro i t p
    apply SIMD.delete (l i t p)
    apply Bool.eq_false_iff.mpr
    intro j
    obtain ⟨F,ok,eq⟩ := (reprIff _).mp ph
    have hit (x : ℕ) (q : x ∈ (univ.image P).image num) : hits F x := by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp q
      obtain ⟨k,_,rfl⟩ := mem_image.mp hX
      exact ⟨k,congrArg num (eq k)⟩
    exact ex i j ⟨F,ok,hit a (w a (by simp)),hit b (w b (by simp)),hit _ t.2.1⟩
  have f : root m z q = 0 := fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v ls nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Quota

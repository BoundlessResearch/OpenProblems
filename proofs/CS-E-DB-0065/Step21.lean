import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Root21
import ComparatorSolution.Last79
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {C : Finset Word} {f : Col → Label} {z y d : ℕ}
def adj (x y : ℕ) := x != y && tally 3 (x &&& y) == 2

theorem adjacent {i j : Col} (h : Model C f) (e : adj (name f i) (name f j) = true) :
    Link C i j := by
  simp only [adj,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  refine ⟨fun eq => e.1 (congrArg _ eq),?_⟩
  have u := e.2
  rw [name,name,mask,Packed.size (sub (labels _))] at u
  rw [h.agree,meet]
  omega

theorem pushHit (h : IsArmstrong C) (m : C.card = 12) (s : Model C f)
    (u : Hit C f d) (v : hits f y) (e : adj d y = true) : Hit C f y := by
  obtain ⟨i,t,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  exact ⟨j,inheritMark h m (adjacent s e) t,rfl⟩

theorem square (s : Model C f) (u : Hit C f a) (v : Hit C f b) (w : Hit C f z)
    (hy : hits f y) (az : adj a z = true) (bz : b ≠ z) (ya : y ≠ a)
    (by' : adj b y = true) (zy : adj z y = true) : False := by
  have ab : adj a b = true := by decide
  obtain ⟨i,t,x⟩ := u
  obtain ⟨j,_,p⟩ := v
  obtain ⟨k,_,rfl⟩ := w
  obtain ⟨l,rfl⟩ := hy
  rw [← x,← p] at ab
  rw [← x] at az ya
  rw [← p] at bz by'
  exact t (adjacent s ab) (adjacent s az) (fun e => bz (congrArg _ e))
    (fun e => ya (congrArg (name f) e)) (adjacent s by') (adjacent s zy)

def via (d y : ℕ) (t : Pass) :=
  let p := readAt t.toRows
  let ok := fun x => x == a || x == d || x == y
  (List.finRange 12).all (fun i => readAt t.fromRows (p i) == i) &&
    ok (code p Route.L) && ok (code p Route.R) && ok (code p t.target)

theorem shifted {t : Pass} (s : Model C f) (u : Hit C f a) (v : Hit C f d) (w : Hit C f y)
    (e : via d y t = true) : Rep C (code id t.target) := by
  simp only [via,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  obtain ⟨⟨⟨h,l⟩,r⟩,g⟩ := e
  have q : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp q.injective)
  have take' (c : E) (k : (code p c == a || code p c == d || code p c == y) = true) :
      Hit C (rename p f) (code id c) := by
    apply move
    simp only [Bool.or_eq_true,beq_iff_eq] at k
    rcases k with (e|e)|e
    · rw [e]; exact u
    · rw [e]; exact v
    · rw [e]; exact w
  have t' : Model C (rename p f) := by
    refine ⟨renGood p (fun _ => Equiv.refl _) _ s.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,s.agree]
  have hl : code id Route.L = a := by decide
  have hr : code id Route.R = b := by decide
  exact ⟨_,t',hl ▸ take' _ l,hr ▸ take' _ r,take' _ g⟩
end Mark21

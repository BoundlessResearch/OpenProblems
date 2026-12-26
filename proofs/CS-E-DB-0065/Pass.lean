import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Rename
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Slice
namespace Transfer
def readAt (r : ℕ) (i : Index) : Index := Fin.ofNat 12 ((r >>> (4*i.val)) &&& 15)

structure Pass where
  toRows : ℕ
  fromRows : ℕ
  target : E

def among (z y : ℕ) := y == a || y == b || y == z
def verify (L R : E) (ok : ℕ → Bool) (z : ℕ) (t : Pass) :=
  let p := readAt t.toRows
  (List.finRange 12).all (fun i => readAt t.fromRows (p i) == i) &&
  code id L == a && code id R == b &&
  among z (code p L) && among z (code p R) && among z (code p t.target) &&
  ok (code id t.target)

theorem transport {z : ℕ} {L R : E} {ok : ℕ → Bool} {t : Pass}
    (v : verify L R ok z t = true) (g : present z) :
    ∃ w, ok w = true ∧ present w := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨h,l⟩,r⟩,u⟩,x⟩,y⟩,w⟩ := v
  have e : Function.LeftInverse (readAt t.fromRows) (readAt t.toRows) :=
    fun i => h i (List.mem_finRange i)
  let p := Equiv.ofBijective (readAt t.toRows) (Finite.injective_iff_bijective.mp e.injective)
  obtain ⟨f,q,h1,h2,h3⟩ := g
  have m (s : E) (a1 : among z (code p s) = true) : hits (rename p f) (code id s) := by
    apply take
    simp only [among,Bool.or_eq_true,beq_iff_eq] at a1
    rcases a1 with (k|k)|k
    · rw [k];exact h1
    · rw [k];exact h2
    · rw [k];exact h3
  exact ⟨_,w,rename p f,renGood p (fun _ => Equiv.refl _) _ q,l ▸ m L u,r ▸ m R x,m _ y⟩

def probe (L R : E) (ok : ℕ → Bool) (find : ℕ → Pass) (z : ℕ) :=
  !testD a b z || verify L R ok z (find z)
theorem liftGoal {L R : E} {ok : ℕ → Bool} {find : ℕ → Pass}
    (v : covers (probe L R ok find) = true) (g : Goal) :
    ∃ w, ok w = true ∧ w ≠ d ∧ present w := by
  obtain ⟨z,h,f,q,x,y,k,r⟩ := existsThird g
  have u : eqPairs (f k) ∈ tiles 4 univ := (tilesIff _).mpr ⟨f k,q.1 k,rfl⟩
  have j := covered v u
  rw [r,probe,h,Bool.not_true,Bool.false_or] at j
  obtain ⟨w,i,b⟩ := transport j ⟨f,q,x,y,k,r⟩
  exact ⟨w,i,fun e => noD (e ▸ b),b⟩
end Transfer

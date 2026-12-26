import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.CutState
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota

structure Cut where
  key : ℕ
  three : ℕ
  four : ℕ
  spec : ∃ S : Finset Index, S.card = 6 ∧ key = num (S.powersetCard 2) ∧
    key < 2^66 ∧ three = (layers 66 0 key).three ∧ four = (layers 66 0 key).four

def room (n U V : ℕ) (c : Cut) :=
  31 - (2*n + tally 66 (U &&& c.key) + tally 66 (V &&& c.key))
def narrowBy (n U V m : ℕ) (c : Cut) :=
  let r := room n U V c
  if r = 0 then 0 else if r > 2 then m else
    m ^^^ (m &&& (if r = 1 then c.three else c.four))

theorem mono (x k l : ℕ) (h : k ≤ l) : tally k x ≤ tally l x := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans ((clip _ x).le.trans (min_le_right _ _))

variable {P : Col → Pattern} {K : List ℕ} {n m i : ℕ}
theorem save (c : Cut) (h : feasible P) (v : within (univ.image P) K)
    (d : K.Nodup) (t : K.length+n = 11) (j : i < 1776)
    (u : column i ∈ (univ.image P).image num) (o : column i ∉ K)
    (e : m.testBit i = true) :
    (narrowBy n (used K) (both K) m c).testBit i = true := by
  obtain ⟨S,s,a1,a2,a3,a4⟩ := c.spec
  have r := Adaptive.remaining (.inr s) h v d u o
  rw [Adaptive.measured,Adaptive.measured,Adaptive.unitCost,s,← a1] at r
  have b0 := mono (column i &&& c.key) 4 66 (by decide)
  have f := Plane.full i j a2
  rw [Nat.and_comm c.key] at f
  have cap : 1 ≤ room n (used K) (both K) c ∧
      tally 4 (column i &&& c.key) < room n (used K) (both K) c + 2 := by
    unfold room
    omega
  rw [narrowBy]
  split
  · omega
  split
  · exact e
  rw [Nat.testBit_xor,Nat.testBit_and,e]
  split
  · have w := f.2.2.1
    rw [a3,show (layers 66 0 c.key).three.testBit i = false by
      apply Bool.eq_false_iff.mpr;intro hh;have := w.mp hh;omega]
    rfl
  · have w := f.2.2.2
    rw [a4,show (layers 66 0 c.key).four.testBit i = false by
      apply Bool.eq_false_iff.mpr;intro hh;have := w.mp hh;omega]
    rfl

variable (table : ℕ → Cut)
def prune (n U V : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => m
  | k+1,m,q => prune n U V k (narrowBy n U V m (table (q%512))) (q/512)

theorem safe (k q : ℕ) (h : feasible P) (v : within (univ.image P) K)
    (d : K.Nodup) (t : K.length+n = 11) (j : i < 1776)
    (u : column i ∈ (univ.image P).image num) (o : column i ∉ K)
    (e : m.testBit i = true) :
    (prune table n (used K) (both K) k m q).testBit i = true := by
  induction k generalizing m q with
  | zero => exact e
  | succ k ih => exact ih _ (save _ h v d t j u o e)
end Quota

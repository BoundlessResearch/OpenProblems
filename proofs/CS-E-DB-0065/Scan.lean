import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Bank
import ComparatorSolution.Route
open Rows Finset Packed Grid Transfer
namespace Row16
def hi : List Index := [5,6,7,8,9,10,11]
def gather (i : Index) : List Index → ℕ
  | [] => 0
  | j::l => single i j ||| gather i l
def value (i : Index) (x : ℕ) := (x &&& gather i hi) >>> i.val
def ordered (x : ℕ) := value 0 x ≤ value 1 x ∧ value 3 x ≤ value 4 x
instance (x : ℕ) : Decidable (ordered x) := by unfold ordered; infer_instance

theorem atEdge (f : Label) {i j : Index} (u : i < j) :
    (num (eqPairs f) &&& single i j) >>> i.val =
      if f i = f j then 2^(j.val*(j.val-1)/2) else 0 := by
  rw [← Grid.unit i j u,Packed.mask]
  by_cases e : f i = f j
  · rw [ite_eq_left e,inter_singleton_of_mem ((pairMeaning f u.ne).mpr e),Grid.unit i j u,
      single,Nat.shiftRight_eq_div_pow,Nat.pow_div (Nat.le_add_left _ _) (by decide),
      Nat.add_sub_cancel]
  · rw [ite_eq_right e,inter_singleton_of_notMem (mt (pairMeaning f u.ne).mp e),
      (Packed.null (T:=∅) (empty_subset _)).mpr rfl,Nat.zero_shiftRight]

theorem action (f : Label) (p : Equiv.Perm Index) (i : Index)
    (h : ∀ j ∈ hi, p j = j ∧ i < j ∧ p i < j) :
    value i (num (eqPairs (ren p (Equiv.refl Sym) f))) =
    value (p i) (num (eqPairs f)) := by
  unfold value
  generalize hi = l at *
  induction l with
  | nil => simp [gather]
  | cons j l ih =>
    obtain ⟨e,a,b⟩ := h j (by simp)
    rw [gather,gather,Nat.and_or_distrib_left,Nat.and_or_distrib_left,
       Nat.shiftRight_or_distrib,Nat.shiftRight_or_distrib,atEdge _ a,atEdge _ b,
       ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp only [ren,e]
    rfl
end Row16

open Rows Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Ordered16
def guardD (x : ℕ) := !testD Slice.a Slice.b x ||
  (!decide (Row16.ordered x) ||
  Transfer.verify Route.L Route.R Route.reps.contains x (Route.find x))
def test (x : ℕ) := Bank.safe x && Ordered16.guardD x

def endScan (z : Index) (x : ℕ) : Free → Bool
  | [i,j] => decide (i<j) && test (x ||| triple z i j)
  | _ => false

def scan : ℕ → Free → ℕ → Bool
  | 0,_,x => test x
  | _+1,[],_ => true
  | k+1,z::L,x =>
    if k=0 then endScan z x L
    else L.all fun i => L.all fun j =>
      if i < j then scan k (rest L i j) (x ||| triple z i j) else true

theorem implies {p : ℕ → Bool} (h : ∀ x, test x = true → p x = true)
    (k : ℕ) (L : Free) (x : ℕ) (m : scan k L x = true) : walk p k L x = true := by
  induction k generalizing L x with
  | zero => exact h _ m
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons z L =>
      rw [walk]
      rw [scan] at m
      split at m
      next e =>
        subst k
        unfold endScan at m
        split at m
        next i j =>
          obtain ⟨l,u⟩ := (iff_of_eq (Bool.and_eq_true _ _)).mp m
          have b := of_decide_eq_true l
          simp [b,not_lt.mpr b.le,walk,h _ u]
        next => contradiction
      next =>
        apply List.all_eq_true.mpr
        intro i a
        apply List.all_eq_true.mpr
        intro j b
        have v := List.all_eq_true.mp (List.all_eq_true.mp m i a) j b
        split
        next n => exact ih _ _ (by simpa [n] using v)
        next => rfl

def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then scan 3 (rest t i j) (0 ||| triple 0 i j) else true
theorem join (s : ∀ i ∈ (List.finRange 12).tail, stage i = true) :
    covers Bank.safe = true ∧ covers Ordered16.guardD = true := by
  have J : scan 4 (List.finRange 12) 0 = true := List.all_eq_true.mpr s
  exact ⟨implies (fun _ e => ((iff_of_eq (Bool.and_eq_true _ _)).mp e).1) _ _ _ J,
    implies (fun _ e => ((iff_of_eq (Bool.and_eq_true _ _)).mp e).2) _ _ _ J⟩

end Ordered16


open Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Ordered16
set_option maxHeartbeats 4000000
theorem block1 : stage 1 = true := by decide +kernel
theorem block2 : stage 2 = true := by decide +kernel
theorem block3 : stage 3 = true := by decide +kernel
theorem block4 : stage 4 = true := by decide +kernel
theorem block5 : stage 5 = true := by decide +kernel
theorem block6 : stage 6 = true := by decide +kernel
theorem block7 : stage 7 = true := by decide +kernel
theorem block8 : stage 8 = true := by decide +kernel
theorem block9 : stage 9 = true := by decide +kernel
theorem block10 : stage 10 = true := by decide +kernel
theorem block11 : stage 11 = true := by decide +kernel
theorem full : Grid.covers Bank.safe = true ∧ Grid.covers Ordered16.guardD = true := by
  apply Ordered16.join
  rw [show (List.finRange 12).tail = [1,2,3,4,5,6,7,8,9,10,11] by decide]
  intro i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst i
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
end Ordered16


namespace Bank
theorem verified : Grid.covers safe = true := Ordered16.full.1

theorem inside {T : Rows.Pattern} (m : T ∈ Rows.tiles 4 Finset.univ)
    (e : eligible (Packed.num T) = true) :
    lookup (Packed.num T) < 1776 ∧ column (lookup (Packed.num T)) = Packed.num T := by
  have g := Grid.covered verified m
  simpa only [safe,e,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using g
end Bank

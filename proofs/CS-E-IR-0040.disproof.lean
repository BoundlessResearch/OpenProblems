import Boundless.Problems.Curated.GreedyLzbeTwoApproximation
import Mathlib.Data.List.Infix

/-
A binary counterexample to the factor-two conjecture for greedy LZBE.
The two displayed lists are factorizations, not just phrase lengths. For each
start the checker enumerates pairs of earlier boundaries. The alternative
need not be optimal: any parse of size 12 suffices against greedy size 25.
-/

open Boundless.Problems.Curated.GreedyLzbeTwoApproximation

namespace LzbeWitness

private abbrev Parse := List (List Nat)

private def greedy : Parse :=
  [[0], [1], [0], [0,1,0], [0,0,1,0], [1], [1,0], [0,0,1,0,1],
   [0,1], [1,0], [0], [0,1,1,0,0], [0,1,0], [1,1,0,0,0,1,0,1,0,1,1,0,0],
   [0,1,0], [1,0], [1,1,0], [0,0,1,1,0,0,0,1,0], [1,1,0], [0,0,1,1,0,0],
   [1,0,0,0,1,0,1], [1,0,0,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,1,0], [1,1,0], [0], [0,1]]

private def shorter : Parse :=
  [[0], [1], [0], [0], [1,0,0], [0,1], [0,1], [1,0,0,0,1], [0,1,0,1,1,0,0,0,1],
   [1,0,0,0,1,0,1,1,0,0,0,1],
   [0,1,0,1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,1,0,1,1,0,0,0,1],
   [1,0,0,1,0,0,0,1,0,1,1,0,0,0,1,0,1,0,1,1,0,0,0,1,1,0,0,0,1,0,1,1,0,0,0,1]]

private def block (F : Parse) (j k : Nat) : List Nat :=
  ((F.take (k + 1)).drop j).flatten

private def valid (F : Parse) : Bool :=
  (List.range F.length).all fun i =>
    let p := F[i]?.getD []
    decide (p ≠ []) && (p.length == 1 || (List.range i).any fun k =>
      (List.range (k + 1)).any fun j => p == block F j k)

private def longest (F : Parse) : Bool :=
  (List.range F.length).all fun i =>
    let rest := (F.drop i).flatten
    let len := (F[i]?.getD []).length
    (List.range i).all fun k =>
      (List.range (k + 1)).all fun j =>
        let w := block F j k
        !(w.isPrefixOf rest) || decide (w.length ≤ len)

private theorem valid_sound (F : Parse) (h : valid F = true) : IsLZBE F.flatten F := by
  have step (i : Nat) (hi : i < F.length) : F[i] ≠ [] ∧
      (F[i].length = 1 ∨ ∃ j k, j ≤ k ∧ k < i ∧ F[i] = block F j k) := by
    have r := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, Option.getD_some, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, List.mem_range] at r
    refine ⟨r.1, r.2.imp_right ?_⟩
    rintro ⟨k, hk, j, hj, he⟩
    exact ⟨j, k, Nat.le_of_lt_succ hj, hk, he⟩
  refine ⟨rfl, ?_, fun i hi => (step i hi).2⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  exact (step i hi).1

private theorem greedy_sound (F : Parse) (v : valid F = true) (h : longest F = true) :
    IsGreedyLZBE F.flatten F := by
  refine ⟨valid_sound F v, ?_⟩
  intro i hi j k hj hk hp
  have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)) j
    (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hit : (block F j k).isPrefixOf (F.drop i).flatten = true :=
    List.isPrefixOf_iff_prefix.mpr hp
  change (block F j k).length ≤ F[i].length
  simpa only [hit, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    List.getElem?_eq_getElem hi, Option.getD_some] using r

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem no_extension : longest greedy = true := by decide +kernel

private theorem violation : ¬ Goal := by
  intro h
  have g := greedy_sound greedy (by decide +kernel) no_extension
  have a : IsLZBE greedy.flatten shorter := by
    have same : greedy.flatten = shorter.flatten := by decide +kernel
    rw [same]
    exact valid_sound shorter (by decide +kernel)
  have ub : zOpt greedy.flatten ≤ shorter.length :=
    Nat.sInf_le (s := {z | ∃ F, IsLZBE greedy.flatten F ∧ F.length = z}) ⟨shorter, a, rfl⟩
  have bad := (h greedy.flatten (by decide +kernel) greedy g).trans (Nat.mul_le_mul_left 2 ub)
  exact (by decide : ¬ greedy.length ≤ 2 * shorter.length) bad

end LzbeWitness

theorem BR.solution : ¬ Boundless.Problems.Curated.GreedyLzbeTwoApproximation.Goal :=
  LzbeWitness.violation

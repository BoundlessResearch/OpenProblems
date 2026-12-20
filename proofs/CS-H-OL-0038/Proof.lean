import Boundless.Featured.Targets
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

namespace CS_H_OL_0038_Proof

open RevealingAction

private def extractBest : List (Option Bool) → Bool
  | [] => false
  | (some b) :: _ => b
  | none :: rest => extractBest rest

private def revealThenExploit : List (Option Bool) → Bool
  | [] => false
  | h => extractBest h

private theorem play_exploit_zero (best : Bool) :
    ∀ t h, extractBest h = best → h ≠ [] → play revealThenExploit best t h = 0
  | 0, _, _, _ => rfl
  | t + 1, [], _, hne => absurd rfl hne
  | t + 1, x :: xs, hex, _ => by
    simp only [play, revealThenExploit, hex, ite_true, Nat.zero_add]
    cases best with
    | false =>
      exact play_exploit_zero false t (some false :: x :: xs) rfl (List.cons_ne_nil _ _)
    | true =>
      exact play_exploit_zero true t (none :: x :: xs) (by simpa [extractBest] using hex) (List.cons_ne_nil _ _)

private theorem play_revealThenExploit_le_one (best : Bool) (t : Nat) :
    play revealThenExploit best (t + 1) [] ≤ 1 := by
  unfold play
  have hr : revealThenExploit [] = false := rfl
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hrest : play revealThenExploit best t [some best] = 0 :=
    play_exploit_zero best t [some best] rfl (List.cons_ne_nil _ _)
  rw [hrest, Nat.add_zero]
  cases best <;> decide

private theorem upper_bound_one (T : Nat) (hT : 0 < T) : UpperBound T 1 := by
  refine ⟨1, Nat.zero_lt_one, fun _ => revealThenExploit, ?_⟩
  intro b
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  have hle : play revealThenExploit b (t + 1) [] ≤ 1 := play_revealThenExploit_le_one b t
  unfold regret
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_one, div_one]
  exact_mod_cast hle

private theorem play_sum_ge_one (choose : List (Option Bool) → Bool) (t : Nat) :
    1 ≤ play choose false (t + 1) [] + play choose true (t + 1) [] := by
  unfold play
  cases hc : choose [] <;> simp <;> omega

private theorem list_sum_add_ge {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, 1 ≤ f x + g x) :
    l.length ≤ (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem lower_bound_half (T : Nat) (hT : 0 < T) : LowerBound T (1 / 2) := by
  intro s hs p
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  have hsum :
      s ≤ ((List.finRange s).map (fun i => play (p i) false (t + 1) [])).sum +
          ((List.finRange s).map (fun i => play (p i) true (t + 1) [])).sum := by
    have h1 := list_sum_add_ge (List.finRange s)
      (fun i => play (p i) false (t + 1) [])
      (fun i => play (p i) true (t + 1) [])
      (fun i _ => play_sum_ge_one (p i) t)
    simpa [List.length_finRange] using h1
  let S0 : Nat := ((List.finRange s).map (fun i => play (p i) false (t + 1) [])).sum
  let S1 : Nat := ((List.finRange s).map (fun i => play (p i) true (t + 1) [])).sum
  have hcases : s ≤ 2 * S0 ∨ s ≤ 2 * S1 := by omega
  have hs_pos : (0 : Rat) < (s : Rat) := by exact_mod_cast hs
  rcases hcases with h0 | h1
  · refine ⟨false, ?_⟩
    unfold regret
    change (1 : Rat) / 2 ≤ (S0 : Rat) / (s : Rat)
    have h0r : (s : Rat) ≤ 2 * (S0 : Rat) := by exact_mod_cast h0
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 2) hs_pos]
    linarith
  · refine ⟨true, ?_⟩
    unfold regret
    change (1 : Rat) / 2 ≤ (S1 : Rat) / (s : Rat)
    have h1r : (s : Rat) ≤ 2 * (S1 : Rat) := by exact_mod_cast h1
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 2) hs_pos]
    linarith

end CS_H_OL_0038_Proof

theorem BR.solution : Boundless.Targets.RevealingAction_whole := by
  intro T hT
  exact ⟨CS_H_OL_0038_Proof.lower_bound_half T hT, CS_H_OL_0038_Proof.upper_bound_one T hT⟩

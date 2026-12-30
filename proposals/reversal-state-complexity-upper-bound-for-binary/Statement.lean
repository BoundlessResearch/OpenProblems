import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# TC1215 — State Complexity of Reversals of Binary DFAOs

Source: Sylvie Davies (2017),
"State Complexity of Reversals of Deterministic Finite Automata with Output"
(arXiv:1705.07150v2), Abstract & Section 5 (Open Problem 1).

Verbatim quote (Section 5, Open Problem 1):
  "Is the upper bound of k^n is reachable over a binary alphabet when k >= 3?"
Next sentence:
  "We strongly suspect it is not."
(Abstract: "We conjecture it cannot be reached with a binary input alphabet except
when k = 2, and give a lower bound for the case 3 <= k < n.")
-/

namespace DriveCurated.Batch239.TC1215

/-- A complete deterministic finite automaton with output (DFAO) having `n` states,
input alphabet `Fin σ`, and output alphabet `Fin k`. -/
structure DFAO (n σ k : Nat) where
  start : Fin n
  step : Fin n → Fin σ → Fin n
  out : Fin n → Fin k

/-- Transition function extended to input words. -/
def DFAO.run {n σ k : Nat} (A : DFAO n σ k) (q : Fin n) : List (Fin σ) → Fin n
  | [] => q
  | a :: w => A.run (A.step q a) w

/-- Function `Σ* → Δ` computed by DFAO `A`. -/
def DFAO.eval {n σ k : Nat} (A : DFAO n σ k) (w : List (Fin σ)) : Fin k :=
  A.out (A.run A.start w)

/-- Every state of `A` is reachable from `A.start`. -/
def DFAO.IsReachable {n σ k : Nat} (A : DFAO n σ k) : Prop :=
  ∀ q : Fin n, ∃ w : List (Fin σ), A.run A.start w = q

/-- All pairs of distinct states of `A` are distinguishable by some input word. -/
def DFAO.IsStateMinimal {n σ k : Nat} (A : DFAO n σ k) : Prop :=
  ∀ p q : Fin n, p ≠ q → ∃ w : List (Fin σ), A.out (A.run p w) ≠ A.out (A.run q w)

/-- `A` is a minimal DFAO iff every state is reachable and distinct states are distinguishable. -/
def DFAO.IsMinimal {n σ k : Nat} (A : DFAO n σ k) : Prop :=
  A.IsReachable ∧ A.IsStateMinimal

/-- The output map `τ : Q → Δ` of `A` is surjective onto the `k`-element output alphabet. -/
def DFAO.HasSurjOut {n σ k : Nat} (A : DFAO n σ k) : Prop :=
  ∀ d : Fin k, ∃ q : Fin n, A.out q = d

/-- The state complexity of the reversed function `f^R(w) = f(w^R)` is strictly below `bound`
iff some DFAO with fewer than `bound` states computes `f^R`. -/
def RevStateComplexityLt {n σ k : Nat} (A : DFAO n σ k) (bound : Nat) : Prop :=
  ∃ (m : Nat) (B : DFAO m σ k), m < bound ∧ ∀ w : List (Fin σ), B.eval w = A.eval w.reverse

/--
**Davies Conjecture (arXiv:1705.07150v2, Abstract & Section 5, Open Problem 1):**
For all `3 ≤ k < n`, no minimal `n`-state binary DFAO with `k` outputs reaches the
worst-case reversal state complexity upper bound of `k^n`.
-/
def BinaryDFAOReversalUpperBoundUnreachable : Prop :=
  ∀ (k n : Nat), 3 ≤ k → k < n →
    ∀ A : DFAO n 2 k,
      A.IsMinimal →
      A.HasSurjOut →
      RevStateComplexityLt A (k ^ n)

private theorem fin2_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exfalso; omega

private theorem fin4_eq (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  rcases q with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exfalso; omega

private theorem fin3_eq (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by
  rcases d with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => exfalso; omega

private def mod4DFAO : DFAO 4 2 3 where
  start := 0
  step q a :=
    if a = 0 then ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ else q
  out q :=
    if q = 0 then 0 else if q = 1 then 1 else 2

private theorem mod4_step_comm (q : Fin 4) (a b : Fin 2) :
    mod4DFAO.step (mod4DFAO.step q a) b = mod4DFAO.step (mod4DFAO.step q b) a := by
  rcases fin4_eq q with rfl | rfl | rfl | rfl <;>
    rcases fin2_eq a with rfl | rfl <;>
    rcases fin2_eq b with rfl | rfl <;>
    decide

private theorem mod4_run_append_single (w : List (Fin 2)) (a : Fin 2) (q : Fin 4) :
    mod4DFAO.run q (w ++ [a]) = mod4DFAO.run (mod4DFAO.step q a) w := by
  induction w generalizing q with
  | nil => rfl
  | cons b ws ih =>
      simp only [List.cons_append, DFAO.run]
      rw [ih (mod4DFAO.step q b)]
      rw [mod4_step_comm]

private theorem mod4_run_reverse (w : List (Fin 2)) (q : Fin 4) :
    mod4DFAO.run q w.reverse = mod4DFAO.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
      simp only [List.reverse_cons, DFAO.run]
      rw [mod4_run_append_single]
      exact ih (mod4DFAO.step q a)

/-- Sanity witness for TC1215: for `k = 3 < n = 4`, `mod4DFAO` is a minimal 4-state
binary DFAO with surjective 3-letter output whose reversal has state complexity `4 < 3^4 = 81`. -/
theorem tc1215_sanity_witness :
    mod4DFAO.IsMinimal ∧
    mod4DFAO.HasSurjOut ∧
    RevStateComplexityLt mod4DFAO (3 ^ 4) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro q
    rcases fin4_eq q with rfl | rfl | rfl | rfl
    · exact ⟨[], rfl⟩
    · exact ⟨[0], (by decide)⟩
    · exact ⟨[0, 0], (by decide)⟩
    · exact ⟨[0, 0, 0], (by decide)⟩
  · intro p q hpq
    rcases fin4_eq p with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq q with rfl | rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact absurd rfl hpq
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact absurd rfl hpq
    · exact ⟨[0], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[], (by decide)⟩
    · exact ⟨[0], (by decide)⟩
    · exact absurd rfl hpq
  · intro d
    rcases fin3_eq d with rfl | rfl | rfl
    · exact ⟨0, (by decide)⟩
    · exact ⟨1, (by decide)⟩
    · exact ⟨2, (by decide)⟩
  · refine ⟨4, mod4DFAO, (by decide), fun w => ?_⟩
    simp only [DFAO.eval, mod4_run_reverse]

end DriveCurated.Batch239.TC1215

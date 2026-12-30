import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# SE1015 — Sufficiency of Finite Well-Founded Transition Covers for Rational SLC Loop Termination

Primary source:
  Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026),
  "Termination Analysis of Linear-Constraint Programs",
  Foundations and Trends in Programming Languages 10(1-2):1-145,
  arXiv:2509.06752v3, Chapter 5, Section 5.9 ("The Power of Transition Invariants"), Problem #9.

Verbatim open question (`survey.tex` L9625-9630):
  "For an SLC loop over the rationals, does T ⊆ T_1 ∪ ⋯ ∪ T_k, where each T_i is
   well-founded, i.e., a terminating SLC loop, imply termination of T?"
(Note: the source TeX contains a minor typographical subscript `T_i \cup \cdots \cup T_k`
for `T_1 \cup \cdots \cup T_k`; over integers the analogous implication fails for
`T = {x ≥ 0, x' = 1 - x} ⊆ T_x ∪ T_{-x}`.)

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization following the rational SLC loop
    encoding of `SE1002.lean` / `SE1010.lean` (`A x + A' x' + c ≥ 0` conjunctions over `ℚ^n`).
  - `Terminates T` holds iff `T` admits no infinite transition chain `s : Nat → (Fin n → ℚ)`.
  - Sanity witnesses verify over `ℚ` that `T_nonterm = {x ≥ 0, x' = 1 - x}` admits an infinite
    alternating run `0 → 1 → 0 → ...`, whereas `T_term = {x ≥ 1, x' = 1 - x}` terminates.
-/

namespace DriveCurated.Batch241.SE1015

/-- Standard inner product `⟨a, x⟩` on `ℚ^n`. -/
def dotVec : (n : Nat) → (Fin n → ℚ) → (Fin n → ℚ) → ℚ
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * x 0 + dotVec _ (fun i => a i.succ) (fun i => x i.succ)

private lemma dotVec_one (a x : Fin 1 → ℚ) : dotVec 1 a x = a 0 * x 0 := by
  change a 0 * x 0 + 0 = a 0 * x 0
  linarith

/-- A rational linear transition inequality `⟨a, x⟩ + ⟨a', x'⟩ + c ≥ 0` over `ℚ^n × ℚ^n`. -/
structure RatTransConstraint (n : Nat) where
  coeffX : Fin n → ℚ
  coeffX' : Fin n → ℚ
  const : ℚ

/-- Evaluation of a rational transition constraint at `(x, x')`. -/
def RatTransConstraint.holds {n : Nat} (c : RatTransConstraint n)
    (x x' : Fin n → ℚ) : Prop :=
  0 ≤ dotVec n c.coeffX x + dotVec n c.coeffX' x' + c.const

/-- A rational single-path linear-constraint (SLC) loop `T ⊆ ℚ^(2n)`. -/
abbrev RatLoop (n : Nat) := List (RatTransConstraint n)

/-- Membership of transition `(x, x')` in rational SLC loop `T`. -/
def memLoop {n : Nat} (T : RatLoop n) (x x' : Fin n → ℚ) : Prop :=
  ∀ c ∈ T, c.holds x x'

/-- Well-foundedness (termination from every initial state) of a rational SLC loop `T`:
there exists no infinite execution `(x_k)_{k ∈ ℕ}` with `(x_k, x_{k+1}) ∈ T` for all `k`. -/
def Terminates {n : Nat} (T : RatLoop n) : Prop :=
  ¬ ∃ s : Nat → (Fin n → ℚ), ∀ k : Nat, memLoop T (s k) (s (k + 1))

/--
**SE1015 (Ben-Amram, Genaim, Ouaknine, and Worrell, `arXiv:2509.06752v3`, Ch. 5, §5.9, Problem #9):**
For a rational SLC loop `T` in dimension `n ≥ 1`, if `T ⊆ T_1 ∪ ⋯ ∪ T_k` where `k ≥ 1` and
each `T_i` is a well-founded (terminating) rational SLC loop, must `T` itself terminate?
-/
def FiniteWellFoundedCoverImpliesSLCTermination : Prop :=
  ∀ (n : Nat), 1 ≤ n →
  ∀ (T : RatLoop n) (Ts : List (RatLoop n)),
    Ts ≠ [] →
    (∀ Ti ∈ Ts, Terminates Ti) →
    (∀ x x' : Fin n → ℚ, memLoop T x x' → ∃ Ti ∈ Ts, memLoop Ti x x') →
    Terminates T

private def witnessNonTerm : RatLoop 1 :=
  [ ⟨fun _ => 1, fun _ => 0, 0⟩
  , ⟨fun _ => 1, fun _ => 1, -1⟩
  , ⟨fun _ => -1, fun _ => -1, 1⟩ ]

private def witnessTerm : RatLoop 1 :=
  [ ⟨fun _ => 1, fun _ => 0, -1⟩
  , ⟨fun _ => 1, fun _ => 1, -1⟩
  , ⟨fun _ => -1, fun _ => -1, 1⟩ ]

/-- Sanity check 1: `{x ≥ 0, x' = 1 - x}` is non-terminating over `ℚ` (witnessed by
the infinite alternating sequence `0, 1, 0, 1, ...`). -/
theorem se1015_sanity_nonterm : ¬ Terminates witnessNonTerm := by
  intro hterm
  apply hterm
  refine ⟨fun k _ => if k % 2 = 0 then 0 else 1, fun k c hc => ?_⟩
  simp only [witnessNonTerm, List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    rcases hc with rfl | rfl | rfl <;>
      · simp only [RatTransConstraint.holds, dotVec_one]
        split_ifs
        linarith
  · have hk1 : (k + 1) % 2 = 0 := by omega
    rcases hc with rfl | rfl | rfl <;>
      · simp only [RatTransConstraint.holds, dotVec_one]
        split_ifs
        linarith

/-- Sanity check 2: tightening the guard to `{x ≥ 1, x' = 1 - x}` yields a well-founded
(terminating) rational SLC loop. -/
theorem se1015_sanity_term : Terminates witnessTerm := by
  rintro ⟨s, hs⟩
  have h0_guard := hs 0 ⟨fun _ => 1, fun _ => 0, -1⟩ (by simp [witnessTerm])
  have h0_le := hs 0 ⟨fun _ => -1, fun _ => -1, 1⟩ (by simp [witnessTerm])
  have h1_guard := hs 1 ⟨fun _ => 1, fun _ => 0, -1⟩ (by simp [witnessTerm])
  simp only [RatTransConstraint.holds, dotVec_one] at h0_guard h0_le h1_guard
  linarith

end DriveCurated.Batch241.SE1015

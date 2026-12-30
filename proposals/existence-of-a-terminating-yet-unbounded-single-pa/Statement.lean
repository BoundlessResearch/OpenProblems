import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# SE999: Existence of a Terminating Yet Unbounded Single-Path Linear-Constraint (SLC) Loop

Primary source:
  Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell,
  "Termination Analysis of Linear-Constraint Programs",
  Foundations and Trends in Programming Languages 10 (2026), no. 1–2, 1–145;
  arXiv:2509.06752v3 [cs.PL] (July 24, 2026), Section 6.5 (Open Problem 16).
  URL: https://arxiv.org/abs/2509.06752

Verbatim open quote (arXiv:2509.06752v3, Section 6.5):
  "Is there a terminating, yet unbounded, SLC loop?"

Following text in Section 6.6 ("Other Approaches to Non-Termination"):
  "Brockschmidt et al. present an approach for detecting non-termination in Java Bytecode
   programs using termination graphs, which are finite representations of all potential program
   executions."

Formalization notes:
  - Re-formalized cleanly against Section 2.3 and Section 6.5 of arXiv:2509.06752v3, where
    an SLC loop is specified by rational linear inequalities `A'' x'' <= c''` (equivalently
    integer coefficients after clearing denominators) and variables range over a numerical
    domain `D ∈ {ℤ, ℚ, ℝ}` (extending Batch 236 `Domain4_SoftwarePL.lean` which only quantified
    over integer loops `ℤ`).
  - A transition relation `T` is (universally) terminating if it admits no infinite trace,
    and unbounded if there exists an initial state `x0` admitting finite executions of every
    length `k : Nat`.
  - Sanity witness: the 1-variable decrement loop `x >= 1 /\ x' = x - 1` has a valid
    execution of length 2 starting from `x0 = 2` over `ℤ`.
-/

namespace DriveCurated.Batch236.SE999

/-- A single linear inequality `sum_i a_i x_i + sum_i b_i x'_i <= rhs` with integer
    (equivalently, denominator-cleared rational) coefficients. -/
structure LinearInequality (d : Nat) where
  coeffCur : Fin d → Int
  coeffNext : Fin d → Int
  rhs : Int

/-- Sum of `f i` over `i : Fin d` in any ring `D`. -/
def sumFin {D : Type} [Zero D] [Add D] {d : Nat} (f : Fin d → D) : D :=
  (List.finRange d).foldl (fun acc i => acc + f i) 0

/-- Evaluation of a single linear inequality on a transition `(x, x')` over domain `D`. -/
def LinearInequality.holdsOn (D : Type) [Ring D] [LE D] {d : Nat}
    (ineq : LinearInequality d) (x x' : Fin d → D) : Prop :=
  sumFin (fun i => (ineq.coeffCur i : D) * x i + (ineq.coeffNext i : D) * x' i) ≤
    (ineq.rhs : D)

/-- A single-path linear-constraint (SLC) loop over `d` variables. -/
abbrev SLCLoop (d : Nat) := List (LinearInequality d)

/-- The transition relation `T(x, x')` over `D^d` induced by an SLC loop. -/
def SLCStepOn (D : Type) [Ring D] [LE D] {d : Nat} (L : SLCLoop d)
    (x x' : Fin d → D) : Prop :=
  ∀ ineq ∈ L, ineq.holdsOn D x x'

/-- Existence of a finite execution of length `k` starting from initial state `x0 : Fin d → D`. -/
def SLCHasRunOfLengthOn (D : Type) [Ring D] [LE D] {d : Nat} (L : SLCLoop d)
    (x0 : Fin d → D) (k : Nat) : Prop :=
  ∃ seq : Fin (k + 1) → (Fin d → D),
    seq ⟨0, Nat.zero_lt_succ k⟩ = x0 ∧
    ∀ (i : Nat) (hi : i < k),
      SLCStepOn D L (seq ⟨i, Nat.lt_succ_of_lt hi⟩) (seq ⟨i + 1, Nat.succ_lt_succ hi⟩)

/-- An SLC loop is universally terminating over `D` if it has no infinite execution. -/
def SLCTerminatingOn (D : Type) [Ring D] [LE D] {d : Nat} (L : SLCLoop d) : Prop :=
  ¬ ∃ seq : Nat → (Fin d → D), ∀ i : Nat, SLCStepOn D L (seq i) (seq (i + 1))

/-- An SLC loop is unbounded over `D` if some initial state has executions of every finite length. -/
def SLCUnboundedOn (D : Type) [Ring D] [LE D] {d : Nat} (L : SLCLoop d) : Prop :=
  ∃ x0 : Fin d → D, ∀ k : Nat, SLCHasRunOfLengthOn D L x0 k

/-- Existence of a terminating yet unbounded SLC loop over a fixed domain `D`. -/
def HasTerminatingUnboundedLoopOn (D : Type) [Ring D] [LE D] : Prop :=
  ∃ d : Nat, d ≥ 1 ∧ ∃ L : SLCLoop d, SLCTerminatingOn D L ∧ SLCUnboundedOn D L

/--
Open Problem SE999 (Ben-Amram, Genaim, Ouaknine, and Worrell, `arXiv:2509.06752v3`,
Section 6.5, Open Problem 16):
Does there exist a terminating, yet unbounded, single-path linear-constraint (SLC) loop
over one of the numerical domains `ℤ`, `ℚ`, or `ℝ`?
-/
def TerminatingUnboundedSLCLoop : Prop :=
  HasTerminatingUnboundedLoopOn ℤ ∨
  HasTerminatingUnboundedLoopOn ℚ ∨
  HasTerminatingUnboundedLoopOn ℝ

/-- Sanity witness for SE999: the 1-variable decrement loop `x >= 1 /\ x' = x - 1`
    has a valid execution of length 2 starting from `x0 = 2` over `ℤ`. -/
theorem se999_sanity_witness :
    let ineq1 : LinearInequality 1 := ⟨fun _ => -1, fun _ => 0, -1⟩
    let ineq2 : LinearInequality 1 := ⟨fun _ => -1, fun _ => 1, -1⟩
    let ineq3 : LinearInequality 1 := ⟨fun _ => 1, fun _ => -1, 1⟩
    let L : SLCLoop 1 := [ineq1, ineq2, ineq3]
    SLCHasRunOfLengthOn ℤ L (fun _ => 2) 2 := by
  refine ⟨fun idx _ => 2 - (idx.val : Int), rfl, ?_⟩
  intro i hi ineq hineq
  have hi2 : i = 0 ∨ i = 1 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  rcases hineq with rfl | rfl | rfl
  · rcases hi2 with rfl | rfl <;>
      simp [LinearInequality.holdsOn, sumFin, List.finRange]
  · rcases hi2 with rfl | rfl <;>
      simp [LinearInequality.holdsOn, sumFin, List.finRange]
  · rcases hi2 with rfl | rfl <;>
      simp [LinearInequality.holdsOn, sumFin, List.finRange]

end DriveCurated.Batch236.SE999

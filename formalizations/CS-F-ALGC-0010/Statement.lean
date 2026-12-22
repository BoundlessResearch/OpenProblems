import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Rat.Defs

/-!
# Open Problem CS-F-ALGC-0010: Burgisser's Factor Conjecture

## Problem Statement
Let `f` be a nonzero `n`-variate polynomial over `Q` computed by an algebraic (arithmetic)
circuit of size `s` (with no bound on the degree of `f`), and let `g` be a factor of `f`
(`g | f` in `Q[x_1, ..., x_n]`).

Burgisser's Factor Conjecture (Burgisser, 2000, Conjecture 8.3; Bhargav, Dwivedi, and
Saxena, arXiv:2506.19604, Open Problem 5.2.1) asks whether the arithmetic circuit size of
`g` is bounded by a fixed polynomial in `s`, `deg(g)`, and `n` (independently of `deg(f)`
and the multiplicity of `g`).

## References
- Peter Burgisser,
  *Completeness and Reduction in Algebraic Complexity Theory*,
  Algorithms and Computation in Mathematics Vol. 7, Springer (2000), Conjecture 8.3.
- C. S. Bhargav, Prateek Dwivedi, and Nitin Saxena,
  *A primer on the closure of algebraic complexity classes under factoring*,
  arXiv:2506.19604 (June 2025, revised June 2026), Open Problem 5.2.1.
-/

namespace Boundless.Curated.CS_F_ALGC_0010

/-! ### Algebraic (Arithmetic) Circuits over ℚ -/

/-- A single gate operation at index `k` of a fan-in-2 arithmetic circuit over `ℚ`
with `n` input variables. Referencing earlier gates via `Fin k` enforces DAG acyclicity
by construction. -/
inductive GateOp (n k : ℕ) where
  | const (c : ℚ)
  | var (v : Fin n)
  | add (a b : Fin k)
  | mul (a b : Fin k)

/-- Recursive evaluation of gate `i` in a straight-line arithmetic circuit of size `s`
as a multivariate polynomial in `MvPolynomial (Fin n) ℚ`. -/
noncomputable def evalGate (n s : ℕ) (gates : (i : Fin s) → GateOp n i.val)
    (i : Fin s) : MvPolynomial (Fin n) ℚ :=
  match gates i with
  | GateOp.const c => MvPolynomial.C c
  | GateOp.var v => MvPolynomial.X v
  | GateOp.add a b =>
      evalGate n s gates ⟨a.val, lt_trans a.isLt i.isLt⟩ +
      evalGate n s gates ⟨b.val, lt_trans b.isLt i.isLt⟩
  | GateOp.mul a b =>
      evalGate n s gates ⟨a.val, lt_trans a.isLt i.isLt⟩ *
      evalGate n s gates ⟨b.val, lt_trans b.isLt i.isLt⟩
termination_by i.val

/-- Output polynomial computed by the final gate (`s - 1`) of a non-empty arithmetic
circuit of size `s ≥ 1`. -/
noncomputable def evalCircuit (n s : ℕ) (hs : 1 ≤ s)
    (gates : (i : Fin s) → GateOp n i.val) : MvPolynomial (Fin n) ℚ :=
  evalGate n s gates ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩

/-- Predicate stating that `f ∈ ℚ[x_1, ..., x_n]` is computed by an arithmetic circuit
of size `s` (`1 ≤ s`). -/
def hasCircuitOfSize (n s : ℕ) (f : MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ (hs : 1 ≤ s) (gates : (i : Fin s) → GateOp n i.val),
    evalCircuit n s hs gates = f

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-ALGC-0010 (Burgisser's Factor Conjecture)**:
There exist universal constants `C, d : ℕ` such that for every `n ≥ 1`, every nonzero
polynomial `f ∈ ℚ[x_1, ..., x_n]` computed by an arithmetic circuit of size `s`, and every
factor `g ∣ f`, there is an arithmetic circuit computing `g` of size at most
`C * (s + g.totalDegree + n + 1) ^ d`. -/
def OpenProblem : Prop :=
  ∃ (C d : ℕ),
    ∀ (n s : ℕ) (f g : MvPolynomial (Fin n) ℚ),
      1 ≤ n →
      f ≠ 0 →
      g ∣ f →
      hasCircuitOfSize n s f →
      ∃ (s' : ℕ),
        s' ≤ C * (s + g.totalDegree + n + 1) ^ d ∧
        hasCircuitOfSize n s' g

end Boundless.Curated.CS_F_ALGC_0010

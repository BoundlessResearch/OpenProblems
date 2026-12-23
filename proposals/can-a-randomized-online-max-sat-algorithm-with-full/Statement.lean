/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B139db-TC818): can a
randomized online MAX-SAT algorithm with full clause information beat competitive ratio 3/4 when
the variables arrive in uniformly random order?

Source: Lalani, "Randomized Online MAX-SAT Cannot Beat 3/4 Even with Full Clause Information",
arXiv:2612.03234v1 (2 Dec 2026). Under adversarial (oblivious) arrival order no randomized
algorithm beats 3/4 in Peña–Borodin's Model 3, and 3/4 is achieved already in Model 1 (Poloczek–
Schnitger, van Zuylen, Buchbinder et al.). Sec. 6: "In the Random Order Model (ROM), the variables
of a fixed formula arrive in a uniformly random order. Can a randomized algorithm achieve a
competitive ratio greater than 3/4 in ROM with full clause information? We leave this open."
The question was posed four days before this record was written, by a single author.

What `Goal` states: there are a constant c > 3/4 and a randomized online algorithm such that for
every n, every weighted CNF formula φ on n variables and every assignment σ, the expected weight
satisfied by the algorithm, over a uniformly random arrival order of the variables and over the
algorithm's coins, is at least c times the weight satisfied by σ. This is "competitive ratio
(inf over instances of E[ALG]/OPT, as in the source's Eq. (1)) greater than 3/4".

Modelling choices:
* Clauses are nonempty lists of literals with nonnegative real weights.
* Model 3 (full clause information): when the variable arriving at step t is presented, the
  algorithm sees every clause containing at least one variable that has arrived so far, with all
  its literals and its weight; clauses made only of future variables stay hidden.
* An algorithm is fixed before the instance. At step t it is given n, t, the arriving variable,
  the revealed clauses and the list of its own earlier (variable, value) decisions, and returns the
  probability of setting the variable to true. These behaviour strategies capture all randomized
  algorithms: the arrival order and the revealed information do not depend on the algorithm's
  decisions, and the algorithm remembers its decisions, so by Kuhn's theorem any distribution over
  deterministic algorithms has an equivalent behaviour strategy, and conversely. The expectation
  is computed exactly by summing over both choices at each step.
* The algorithm is told n (variable names are elements of `Fin n`); the source's adversarial upper
  bound holds even with much more advance knowledge.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.OnlineMaxSatRandomOrder

open scoped BigOperators

/-- A literal over `n` variables (`sign = true` for the positive literal). -/
structure Literal (n : Nat) where
  var : Fin n
  sign : Bool

/-- A nonempty clause with a nonnegative real weight. -/
structure WClause (n : Nat) where
  lits : List (Literal n)
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  lits_nonempty : lits ≠ []

/-- A weighted CNF formula on `n` variables. -/
abbrev WCNF (n : Nat) := List (WClause n)

/-- The assignment satisfies the clause. -/
def clauseSat {n : Nat} (σ : Fin n → Bool) (C : WClause n) : Bool :=
  C.lits.any (fun l => σ l.var == l.sign)

/-- Total weight of the clauses satisfied by `σ`. -/
noncomputable def satWeight {n : Nat} (φ : WCNF n) (σ : Fin n → Bool) : ℝ :=
  (φ.map (fun C => if clauseSat σ C then C.weight else 0)).sum

/-- Model 3 view after step `t` of arrival order `π` (`π k` arrives at step `k`): all clauses with
at least one variable that has arrived at a step `≤ t`, in full. -/
def revealed {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) (t : Nat) : WCNF n :=
  φ.filter (fun C => C.lits.any (fun l => decide ((π.symm l.var).val ≤ t)))

/-- A randomized online algorithm as a behaviour strategy: from `n`, the step `t`, the arriving
variable, the revealed clauses and its earlier decisions, the probability of choosing `true`. -/
structure RandOnlineAlg where
  prob : (n : Nat) → Nat → Fin n → WCNF n → List (Fin n × Bool) → ℝ
  prob_nonneg : ∀ n t v ψ h, 0 ≤ prob n t v ψ h
  prob_le_one : ∀ n t v ψ h, prob n t v ψ h ≤ 1

/-- The value given to `v` by a decision list (`false` if absent; every variable is decided by
the end of a run). -/
def lookup {n : Nat} (hist : List (Fin n × Bool)) (v : Fin n) : Bool :=
  match hist.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => false

/-- Expected final satisfied weight when `r` steps remain, the next step is `k`, and `hist` holds
the decisions so far. -/
noncomputable def expectedFrom (A : RandOnlineAlg) {n : Nat} (φ : WCNF n) (π : Equiv.Perm (Fin n)) :
    Nat → Nat → List (Fin n × Bool) → ℝ
  | 0, _, hist => satWeight φ (lookup hist)
  | r + 1, k, hist =>
      if h : k < n then
        let v := π ⟨k, h⟩
        let p := A.prob n k v (revealed φ π k) hist
        p * expectedFrom A φ π r (k + 1) (hist ++ [(v, true)]) +
          (1 - p) * expectedFrom A φ π r (k + 1) (hist ++ [(v, false)])
      else satWeight φ (lookup hist)

/-- Expected satisfied weight in the random order model: uniform average over all arrival orders
of the expectation over the algorithm's coins. -/
noncomputable def romExpected (A : RandOnlineAlg) (n : Nat) (φ : WCNF n) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), expectedFrom A φ π n 0 []

/-- Lalani's question: some randomized online algorithm with full clause information has
competitive ratio greater than 3/4 in the random order model. -/
def Goal : Prop :=
  ∃ c : ℝ, (3 : ℝ) / 4 < c ∧
    ∃ A : RandOnlineAlg,
      ∀ (n : Nat) (φ : WCNF n) (σ : Fin n → Bool), c * satWeight φ σ ≤ romExpected A n φ

end Boundless.Problems.Curated.OnlineMaxSatRandomOrder

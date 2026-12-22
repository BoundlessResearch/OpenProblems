/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B132db-DB689): does the
entropic-width circuit-size lower bound `Ω(N^entw(Q))` for conjunctive queries hold over the Boolean
semiring, for monotone Boolean circuits?

Question: Fan, Koutris and Zhao (PODS 2024, doi:10.1145/3651588) prove an `Ω(N^entw(Q))` circuit
lower bound for the tropical semiring. Koutris, Deep, Fan and Zhao, "The Quest for Faster Join
Algorithms" (invited talk, ICDT 2025, LIPIcs.ICDT.2025.1, Section 8), state: "The big open question
is whether we can show the same lower bound for the Boolean semiring. Resolving this question would
provide a vast generalization on a famous result by Alon and Boppana [1]".

What `Goal` states: for every valid self-join-free Boolean CQ `Q`, every positive entropic-width
lower bound `w` (`∀ w, IsEntropicWidthLowerBound Q w → ...`), and every `0 < ε < 1`, for all large
enough `N` there is a database instance `D` of size `M ≤ N` such that every monotone Boolean circuit
computing the Boolean provenance of `(Q, D)` has at least `N^{(1-ε)w}` gates.

Formalisation / modelling choices:
* Entropic width is rendered via `IsEntropicWidthLowerBound Q w` (a scale-invariant variational
  witness: an entropic function `h` and scale `B>0` with every atom `≤ B` and, in every tree
  decomposition, some bag `≥ w·B`). `Goal` quantifies universally over every admissible `w > 0`
  satisfying `IsEntropicWidthLowerBound Q w`, capturing every positive `w ≤ entw(Q)` while avoiding
  `sSup`/`sInf`/`Real.log 0` junk.
* Boolean provenance is homomorphism existence into the selected sub-instance; circuits are monotone
  (AND/OR/const/input), so a trivial witness circuit always exists (the lower bound is the content).
* This problem is DISTINCT FROM but ADJACENT TO the site entry CS-E-DB-0048 (size of union-product
  circuits for join results with unbounded relation arity): that entry uses submodular width `subw`,
  union-product circuits and the full answer set `Hom(A,B)`; this one uses entropic width `entw`,
  monotone Boolean circuits and the Boolean semiring. Cross-reference CS-E-DB-0048.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.EntropicWidthBooleanCircuitLowerBound

open scoped BigOperators

/-- A self-join-free Boolean CQ as a hypergraph: `numVars` variables and relation atoms. -/
structure BooleanCQ where
  numVars : Nat
  atoms : List (Finset (Fin numVars))

/-- Non-degeneracy: at least one variable and atom, every atom nonempty, every variable used. -/
def BooleanCQ.Valid (Q : BooleanCQ) : Prop :=
  Q.numVars ≥ 1 ∧
  Q.atoms ≠ [] ∧
  (∀ e ∈ Q.atoms, e.Nonempty) ∧
  (∀ v : Fin Q.numVars, ∃ e ∈ Q.atoms, v ∈ e)

/-- A rooted tree decomposition of `Q` by parent pointers, with coverage and running intersection. -/
structure TreeDecomp (Q : BooleanCQ) where
  numNodes : Nat
  hPos : numNodes ≥ 1
  parent : Fin numNodes → Fin numNodes
  hRoot : parent ⟨0, hPos⟩ = ⟨0, hPos⟩
  hParentLt : ∀ u : Fin numNodes, u.val ≠ 0 → (parent u).val < u.val
  bag : Fin numNodes → Finset (Fin Q.numVars)
  hCover : ∀ e ∈ Q.atoms, ∃ u : Fin numNodes, e ⊆ bag u
  hRunInter : ∀ v : Fin Q.numVars,
    (∀ u : Fin numNodes, v ∉ bag u) ∨
    ∃ r : Fin numNodes, v ∈ bag r ∧
      ∀ u : Fin numNodes, v ∈ bag u → u ≠ r → u.val ≠ 0 ∧ v ∈ bag (parent u)

/-- Guarded `-x log x`, returning `0` for `x ≤ 0` to avoid `Real.log 0` junk. -/
noncomputable def negMulLog (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -(x * Real.log x)

/-- Shannon entropy (nats) of a finite distribution pushed along a projection map. -/
noncomputable def projectedEntropy {K : Nat} (p : Fin K → ℝ) (X : Fin K → List Nat) : ℝ :=
  let vals := ((List.finRange K).map X).dedup
  (vals.map (fun val =>
    let mass : ℝ := ∑ ω : Fin K, if X ω = val then p ω else 0
    negMulLog mass)).sum

/-- `h : Finset (Fin n) → ℝ` is entropic (`h ∈ Γ*_n`): the joint entropy of `n` random variables. -/
def IsEntropic (n : Nat) (h : Finset (Fin n) → ℝ) : Prop :=
  ∃ (K : Nat) (_ : K ≥ 1) (p : Fin K → ℝ) (X : Fin n → Fin K → Nat),
    (∀ ω : Fin K, 0 ≤ p ω) ∧
    (∑ ω : Fin K, p ω = 1) ∧
    ∀ S : Finset (Fin n),
      h S = projectedEntropy p (fun ω =>
        (List.finRange n).map (fun i => if i ∈ S then X i ω else 0))

/-- Scale-invariant witness that `w > 0` lower-bounds the entropic width of `Q`. -/
def IsEntropicWidthLowerBound (Q : BooleanCQ) (w : ℝ) : Prop :=
  0 < w ∧
  ∃ (h : Finset (Fin Q.numVars) → ℝ) (B : ℝ),
    IsEntropic Q.numVars h ∧
    0 < B ∧
    (∀ e ∈ Q.atoms, h e ≤ B) ∧
    (∀ T : TreeDecomp Q, ∃ u : Fin T.numNodes, h (T.bag u) ≥ w * B)

/-- Monotone Boolean gate (no negation). -/
inductive MonoGate (numInputs : Nat) where
  | input (i : Fin numInputs)
  | const (b : Bool)
  | andGate (i j : Nat)
  | orGate (i j : Nat)
  deriving Repr

/-- A monotone circuit: a list of gates referencing earlier gates; output is the last gate. -/
abbrev MonoCircuit (numInputs : Nat) := List (MonoGate numInputs)

/-- Evaluate a single monotone gate. -/
def MonoGate.eval {numInputs : Nat} (x : Fin numInputs → Bool) (vals : List Bool) :
    MonoGate numInputs → Bool
  | .input i => x i
  | .const b => b
  | .andGate i j => (vals[i]?.getD false) && (vals[j]?.getD false)
  | .orGate i j => (vals[i]?.getD false) || (vals[j]?.getD false)

/-- Evaluate all gates in order. -/
def evalMonoAll {numInputs : Nat} (C : MonoCircuit numInputs) (x : Fin numInputs → Bool) :
    List Bool :=
  C.foldl (fun vals g => vals ++ [g.eval x vals]) []

/-- Output bit of a monotone circuit. -/
def evalMonoCircuit {numInputs : Nat} (C : MonoCircuit numInputs) (x : Fin numInputs → Bool) :
    Bool :=
  ((evalMonoAll C x).getLast?).getD false

/-- A finite database of `M` annotated tuples (atom index + valuation). -/
abbrev DBInstance (Q : BooleanCQ) (M : Nat) :=
  Fin M → (Fin Q.atoms.length × (Fin Q.numVars → Nat))

/-- Boolean provenance of `Q` on `D` under presence vector `x`: a homomorphism into the selected
    sub-instance. -/
def evalBoolCQ (Q : BooleanCQ) {M : Nat} (D : DBInstance Q M) (x : Fin M → Bool) : Prop :=
  ∃ ν : Fin Q.numVars → Nat,
    ∀ eIdx : Fin Q.atoms.length,
      ∃ k : Fin M,
        x k = true ∧
        (D k).1 = eIdx ∧
        ∀ v ∈ Q.atoms[eIdx.val], (D k).2 v = ν v

/-- `C` computes the Boolean provenance of `(Q, D)` iff it agrees on all presence assignments. -/
def ComputesBoolCQProvenance (Q : BooleanCQ) {M : Nat} (D : DBInstance Q M)
    (C : MonoCircuit M) : Prop :=
  ∀ x : Fin M → Bool, evalMonoCircuit C x = true ↔ evalBoolCQ Q D x

/-- **Koutris–Deep–Fan–Zhao (ICDT 2025, Section 8)**: the entropic-width circuit lower bound extends
    to monotone Boolean circuits over the Boolean semiring. -/
def Goal : Prop :=
  ∀ (Q : BooleanCQ), Q.Valid →
  ∀ (w : ℝ), IsEntropicWidthLowerBound Q w →
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
  ∃ N₀ : Nat, ∀ N : Nat, N ≥ N₀ →
    ∃ (M : Nat) (_ : 1 ≤ M) (_ : M ≤ N) (D : DBInstance Q M),
      ∀ (C : MonoCircuit M), ComputesBoolCQProvenance Q D C →
        (C.length : ℝ) ≥ (N : ℝ) ^ ((1 - ε) * w)

end Boundless.Problems.Curated.EntropicWidthBooleanCircuitLowerBound

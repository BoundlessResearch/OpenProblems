/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124db-SE665): is branching
bisimilarity decidable for general (unnormed) Basic Parallel Processes?

Source: P. Jančar, "Branching Bisimilarity of Normed BPA Processes as a Rational Monoid", LMCS
13(4:17), 2017 (arXiv:1602.05151), p. 2: the decidability results for branching bisimilarity
"cannot be essentially extended, possibly with the exception of the full classes of BPA processes
and of Basic Parallel Processes for which the decidability question remains open." Branching
bisimilarity is decidable on normed BPP (Czerwiński, Hofman and Lasota, CONCUR 2011). The BPA half
of the same sentence is `Boundless.Problems.Curated.BranchingBisimBpaDecidable`.

What `Goal` states: branching bisimilarity of two processes of a given BPP system is a computable
predicate (`ComputablePred`) of the instance `(Δ, p, q)`.

Formalisation choices (same BPP semantics as `Boundless.Problems.Curated.WeakBisimBPP`):
* Constants are natural numbers; an action is `Option ℕ`, with `none` the silent action `τ`.
* A rule is `(X, a, β)`; a process is a list of constants read as a multiset, and a step removes
  one occurrence of `X` and appends `β`. Permuted lists are strongly bisimilar, hence branching
  bisimilar, so lists instead of multisets do not change the relation.
* Branching bisimulation (van Glabbeek–Weijland), in the semi-branching form: a symmetric relation
  `B` such that whenever `B p q` and `p -a→ p'`, either `a = τ` and `B p' q`, or
  `q -τ*→ q₁ -a→ q₂` with `B p q₁` and `B p' q₂`. The largest semi-branching bisimulation is
  branching bisimilarity (Basten 1996), so the existence of such a `B` relating the pair is
  branching bisimilarity.
-/
import Mathlib.Computability.Halting
import Mathlib.Logic.Relation

namespace Boundless.Problems.Curated.BranchingBisimBppDecidable

/-- A rule `X --a--> β` (action `none` is the silent action). -/
abbrev Rule := ℕ × Option ℕ × List ℕ

/-- A process: a list of constants, read as a multiset. -/
abbrev Proc := List ℕ

/-- One step of a process under the rules `Δ`. -/
def Step (Δ : List Rule) (p : Proc) (a : Option ℕ) (p' : Proc) : Prop :=
  ∃ X β, (X, a, β) ∈ Δ ∧ X ∈ p ∧ p' = p.erase X ++ β

/-- Zero or more silent steps. -/
def TauStar (Δ : List Rule) : Proc → Proc → Prop :=
  Relation.ReflTransGen (fun p p' => Step Δ p none p')

/-- `B` is a (semi-)branching bisimulation for the system `Δ`. -/
def IsBranchingBisim (Δ : List Rule) (B : Proc → Proc → Prop) : Prop :=
  (∀ p q, B p q → B q p) ∧
  (∀ p q a p', B p q → Step Δ p a p' →
    (a = none ∧ B p' q) ∨
    (∃ q₁ q₂, TauStar Δ q q₁ ∧ Step Δ q₁ a q₂ ∧ B p q₁ ∧ B p' q₂))

/-- An instance: a BPP system and two processes. -/
abbrev Instance := List Rule × Proc × Proc

/-- The two processes of the instance are branching bisimilar. -/
def BranchingBisimilar (I : Instance) : Prop :=
  ∃ B : Proc → Proc → Prop, IsBranchingBisim I.1 B ∧ B I.2.1 I.2.2

/-- Branching bisimilarity on general BPP is decidable. -/
def Goal : Prop := ComputablePred BranchingBisimilar

end Boundless.Problems.Curated.BranchingBisimBppDecidable

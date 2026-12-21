/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124db-SE664): is weak
regularity (weak bisimilarity to some finite-state process) decidable for Basic Parallel Processes?

Source: J. Srba, "Complexity of Weak Bisimilarity and Regularity for BPA and BPP", BRICS Report
RS-00-16 (2000), abstract: "Weak regularity (finiteness) of BPA and BPP is not known to be decidable
either." Weak bisimilarity of a BPP process and a given finite-state process is decidable (Mayr);
weak regularity asks whether some finite-state process is weakly bisimilar to the given one.

What `Goal` states: the predicate "the process `p` of the BPP system `Δ` is weakly bisimilar to some
finite-state process" is a computable predicate (`ComputablePred`) of the instance `(Δ, p)`.

Formalisation choices (same BPP semantics as `Boundless.Problems.Curated.WeakBisimBPP`):
* Constants are natural numbers; an action is `Option ℕ`, with `none` the silent action `τ`.
* A BPP rule is `(X, a, β)`; a process is a list of constants read as a multiset, and a step
  removes one occurrence of `X` and appends `β`. Permuted lists are strongly bisimilar, so lists
  instead of multisets do not change weak bisimilarity.
* A finite-state process is a finite list of transitions `(s, a, s')` between natural-number
  states together with an initial state; it has finitely many states with a transition, and any
  other state is a deadlock, so this is exactly a finite labelled transition system.
* Weak transitions `==τ==>` = `τ*` and `==b==>` = `τ* b τ*` on both sides. `R` (between BPP
  processes and finite states) is a weak bisimulation when every step of either side, visible or
  `τ`, is matched by a weak transition with the same label of the other side, ending in related
  states. Weak regularity is the existence of a finite-state process and a weak bisimulation
  relating `p` with its initial state.
-/
import Mathlib.Computability.Halting
import Mathlib.Logic.Relation

namespace Boundless.Problems.Curated.BppWeakRegularityDecidable

/-- A BPP rule `X --a--> β` (action `none` is the silent action). -/
abbrev Rule := ℕ × Option ℕ × List ℕ

/-- A BPP process: a list of constants, read as a multiset. -/
abbrev Proc := List ℕ

/-- One step of a process under the rules `Δ`. -/
def Step (Δ : List Rule) (p : Proc) (a : Option ℕ) (p' : Proc) : Prop :=
  ∃ X β, (X, a, β) ∈ Δ ∧ X ∈ p ∧ p' = p.erase X ++ β

/-- Zero or more silent BPP steps. -/
def TauStar (Δ : List Rule) : Proc → Proc → Prop :=
  Relation.ReflTransGen (fun p p' => Step Δ p none p')

/-- Weak BPP transition with label `a`. -/
def WeakStep (Δ : List Rule) (p : Proc) : Option ℕ → Proc → Prop
  | none, p' => TauStar Δ p p'
  | some b, p' => ∃ p₁ p₂, TauStar Δ p p₁ ∧ Step Δ p₁ (some b) p₂ ∧ TauStar Δ p₂ p'

/-- A finite-state process: a finite list of transitions `(s, a, s')`. -/
abbrev FinLTS := List (ℕ × Option ℕ × ℕ)

/-- Zero or more silent transitions of a finite-state process. -/
def FinTauStar (T : FinLTS) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun s s' => (s, none, s') ∈ T)

/-- Weak transition with label `a` of a finite-state process. -/
def FinWeakStep (T : FinLTS) (s : ℕ) : Option ℕ → ℕ → Prop
  | none, s' => FinTauStar T s s'
  | some b, s' => ∃ s₁ s₂, FinTauStar T s s₁ ∧ (s₁, some b, s₂) ∈ T ∧ FinTauStar T s₂ s'

/-- `R` is a weak bisimulation between the BPP system `Δ` and the finite-state process `T`. -/
def IsWeakBisim (Δ : List Rule) (T : FinLTS) (R : Proc → ℕ → Prop) : Prop :=
  ∀ p s, R p s →
    (∀ a p', Step Δ p a p' → ∃ s', FinWeakStep T s a s' ∧ R p' s') ∧
    (∀ a s', (s, a, s') ∈ T → ∃ p', WeakStep Δ p a p' ∧ R p' s')

/-- `p` is weakly regular: weakly bisimilar to some finite-state process. -/
def WeaklyRegular (Δ : List Rule) (p : Proc) : Prop :=
  ∃ (T : FinLTS) (s₀ : ℕ) (R : Proc → ℕ → Prop), IsWeakBisim Δ T R ∧ R p s₀

/-- Weak regularity of BPP processes is decidable. -/
def Goal : Prop := ComputablePred (fun I : List Rule × Proc => WeaklyRegular I.1 I.2)

end Boundless.Problems.Curated.BppWeakRegularityDecidable

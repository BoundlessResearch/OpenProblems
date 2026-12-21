/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B125db-TC762): is
`(3 - √5)/2 ≈ 0.382` the best selectability of an online contention resolution scheme (OCRS) for
bipartite matchings under adversarial arrival order?

Source: M. R. Aminian, R. Niazadeh and P. Nuti, "Stationary Online Contention Resolution Schemes:
Theory and Applications to Bayesian Online Resource Allocation" (arXiv:2603.21532v3, Sections 1.2
and 5.2): the factor `(3 - √5)/2` is achieved for bipartite matchings, is optimal among stationary
OCRSs and among OCRSs with a concentration property, "and is conjectured to be optimal in general"
(conjecture of W. Ma, C. MacRury and P. Nuti, arXiv:2406.14506, who prove that no OCRS
for bipartite matchings is better than `0.390`-selectable). Known gap: `[0.382, 0.390]`.

What `Goal` states: for every `α > (3 - √5)/2` there is a finite bipartite graph and a point `x` of
its matching polytope such that every online policy fails to be `α`-selectable for some arrival
order.

Modelling choices:
* Graphs are bipartite multigraphs: edges `Fin m → Fin nL × Fin nR` may be parallel. Since `Goal`
  asks for a hard instance, allowing multigraphs makes it slightly weaker than the version restricted
  to simple bipartite graphs (a hard instance found here might need parallel edges).
* Edge `e` is active independently with probability `x e`. The adversary is oblivious: it fixes the
  arrival order (a permutation) in advance, after seeing the policy but not the coin flips. An
  impossibility against this weaker adversary is at least as strong as against an adaptive one.
* A policy is behavioural (randomised step by step): given the full history of earlier edges with
  their activation and selection bits, and the arriving active edge that is still feasible, it
  accepts with a probability in `[0, 1]`. Inactive or infeasible edges are never selected.
* `α`-selectable means `ℙ[e selected] ≥ α · x e` for every edge `e`.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic

namespace Boundless.Problems.Curated.BipartiteOCRSGoldenOptimality

/-- `x` lies in the bipartite matching polytope of the multigraph `edges`. -/
def InMatchingPolytope {nL nR m : Nat} (edges : Fin m → Fin nL × Fin nR) (x : Fin m → ℝ) :
    Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ u : Fin nL, (Finset.univ.filter fun e => (edges e).1 = u).sum x ≤ 1) ∧
  (∀ v : Fin nR, (Finset.univ.filter fun e => (edges e).2 = v).sum x ≤ 1)

/-- An online policy: history of `(edge, active, selected)` triples and the arriving edge give the
probability of accepting it. -/
abbrev Policy (m : Nat) := List (Fin m × Bool × Bool) → Fin m → ℝ

/-- All acceptance probabilities lie in `[0, 1]`. -/
def ValidPolicy {m : Nat} (pol : Policy m) : Prop :=
  ∀ hist e, 0 ≤ pol hist e ∧ pol hist e ≤ 1

/-- Probability of the activation pattern `act`. -/
def activationProb {m : Nat} (x : Fin m → ℝ) (act : Fin m → Bool) : ℝ :=
  Finset.univ.prod fun e => if act e then x e else 1 - x e

/-- History seen before step `t` under order `ord`. -/
def history {m : Nat} (ord : Equiv.Perm (Fin m)) (act sel : Fin m → Bool) (t : Nat) :
    List (Fin m × Bool × Bool) :=
  (List.finRange m).filterMap fun j =>
    if j.val < t then some (ord j, act (ord j), sel (ord j)) else none

/-- The edge arriving at step `t` is active and shares no endpoint with an earlier selected edge. -/
def eligible {nL nR m : Nat} (edges : Fin m → Fin nL × Fin nR) (ord : Equiv.Perm (Fin m))
    (act sel : Fin m → Bool) (t : Fin m) : Bool :=
  act (ord t) && (List.finRange m).all fun j =>
    if j.val < t.val && sel (ord j) then
      decide ((edges (ord j)).1 ≠ (edges (ord t)).1 ∧ (edges (ord j)).2 ≠ (edges (ord t)).2)
    else true

/-- Probability that the policy produces the selection pattern `sel` given activations `act`. -/
def selectionProb {nL nR m : Nat} (edges : Fin m → Fin nL × Fin nR) (ord : Equiv.Perm (Fin m))
    (pol : Policy m) (act sel : Fin m → Bool) : ℝ :=
  Finset.univ.prod fun t : Fin m =>
    if eligible edges ord act sel t then
      (if sel (ord t) then pol (history ord act sel t.val) (ord t)
        else 1 - pol (history ord act sel t.val) (ord t))
    else (if sel (ord t) then 0 else 1)

/-- `ℙ[e is selected]`. -/
def selectedProb {nL nR m : Nat} (edges : Fin m → Fin nL × Fin nR) (x : Fin m → ℝ)
    (ord : Equiv.Perm (Fin m)) (pol : Policy m) (e : Fin m) : ℝ :=
  Finset.univ.sum fun act : Fin m → Bool =>
    activationProb x act *
      Finset.univ.sum fun sel : Fin m → Bool =>
        if sel e then selectionProb edges ord pol act sel else 0

/-- No OCRS for bipartite matchings is better than `(3 - √5)/2`-selectable. -/
def Goal : Prop :=
  ∀ α : ℝ, (3 - Real.sqrt 5) / 2 < α →
    ¬ ∀ (nL nR m : Nat) (edges : Fin m → Fin nL × Fin nR) (x : Fin m → ℝ),
        InMatchingPolytope edges x →
        ∃ pol : Policy m, ValidPolicy pol ∧
          ∀ (ord : Equiv.Perm (Fin m)) (e : Fin m), α * x e ≤ selectedProb edges x ord pol e

end Boundless.Problems.Curated.BipartiteOCRSGoldenOptimality

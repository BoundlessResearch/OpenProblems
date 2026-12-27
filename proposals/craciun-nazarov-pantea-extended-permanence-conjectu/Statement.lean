/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170ai-AS1426): the
Craciun–Nazarov–Pantea extended permanence conjecture: are endotactic `κ`-variable mass-action
systems permanent, for any number of species?

Question: a reaction network on `n` species is a finite list of reactions `y_r → y'_r` between
complexes `y_r ≠ y'_r ∈ ℕⁿ`. A `κ`-variable mass-action system lets each rate constant vary in
time inside a fixed compact interval `[κ_min, κ_max] ⊂ (0, ∞)`:
  `ẋ = ∑_r κ_r(t) x^{y_r} (y'_r - y_r)`,  `x^y = ∏ⱼ xⱼ^{yⱼ}`.
The network is endotactic if it passes the parallel sweep test in every direction `w ≠ 0`: among
reactions not orthogonal to `w`, every one whose source minimises `⟨w, y_r⟩` points into the
half-space `⟨w, y'_r - y_r⟩ > 0`. The system is permanent if, in every stoichiometric compatibility
class, all positive trajectories eventually enter one fixed compact subset of the open orthant.
Craciun, Nazarov and Pantea proved this for two species and conjectured it for any number of
species. The conjecture implies the Persistence Conjecture and the Global Attractor Conjecture
(site entry CS-J-CB-0025).

Source: G. Craciun, F. Nazarov, C. Pantea, "Persistence and permanence of mass-action and
power-law dynamical systems", arXiv:1010.3050v2: "We conjecture that endotactic κ-variable mass
action systems are permanent for any number of species" (Extended Permanence Conjecture).

Related claim (not of this statement): OpenAI's October 2026 release (result family 149;
"Boundedness and persistence of weakly reversible mass-action systems", 25 Sep 2026, and "Uniform
Permanence in Weakly Reversible Mass-Action Systems", 5 Oct 2026) claims the boundedness,
persistence and permanence conjectures for weakly reversible networks with FIXED rate constants.
That claimed case is strictly smaller than the statement here (and arXiv:2610.11679v1 notes family
149 still awaits community validation). For the full endotactic `κ`-variable statement, Michael
Mislan posted an unrefereed, primarily AI-generated claimed Lean 4 / Comparator-verified proof in
October 2026 (PALOMAR-2026-10-09-000015 v1; companion hexagon:2610.00321v1) for finite endotactic
networks with real complexes and measurable rates. Consistent with CS-J-CB-0025, this entry remains
`open` pending independent human peer review and semantic audit of the Palomar `Challenge.lean`.

What `Goal` states: for every endotactic network with `n ≥ 1` species and `m ≥ 1` reactions,
every `0 < κ_min ≤ κ_max` and every positive `x₀`, there are `0 < δ ≤ M` such that every positive
solution `x` of any `κ`-variable mass-action system for the network with `x(0) ∈ x₀ + S`
(`S` the stoichiometric subspace) eventually satisfies `δ ≤ xᵢ(t) ≤ M` for all `i`.

Modelling choices:
* Only globally defined positive solutions are quantified. Boundedness is itself part of
  permanence, so solutions blowing up in finite time are not covered by `Goal`; this restriction
  can only make `Goal` weaker.
* Solutions are classical: `x` has a (two-sided) derivative equal to the vector field at every
  `t ≥ 0`. This covers all continuous rate functions `κ(t)`; Carathéodory solutions for merely
  measurable `κ` are not quantified (again only weakening `Goal`).
* The compact set is the box `[δ, M]ⁿ`, which is equivalent to "a compact subset of the open
  orthant"; `δ, M` depend on the network, the rate bounds and the compatibility class (through
  `x₀`), but not on the trajectory or on `κ(·)`.
* The sweep test quantifies over all reactions directly instead of taking a minimum.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.EndotacticPermanence

/-- A reaction network on `n` species with `m` reactions `src r → prod r`. -/
structure Network (n m : ℕ) where
  src : Fin m → Fin n → ℕ
  prod : Fin m → Fin n → ℕ
  nontrivial : ∀ r, src r ≠ prod r

/-- `⟨w, v⟩`. -/
def dot {n : ℕ} (w v : Fin n → ℝ) : ℝ :=
  ∑ i, w i * v i

/-- The reaction vector `y'_r - y_r`. -/
def rxnVec {n m : ℕ} (N : Network n m) (r : Fin m) : Fin n → ℝ :=
  fun i => (N.prod r i : ℝ) - (N.src r i : ℝ)

/-- The source complex `y_r` as a real vector. -/
def srcVec {n m : ℕ} (N : Network n m) (r : Fin m) : Fin n → ℝ :=
  fun i => (N.src r i : ℝ)

/-- Endotactic (parallel sweep test in every direction `w ≠ 0`). -/
def IsEndotactic {n m : ℕ} (N : Network n m) : Prop :=
  ∀ w : Fin n → ℝ, (∃ i, w i ≠ 0) →
    ∀ r, dot w (rxnVec N r) ≠ 0 →
      (∀ r', dot w (rxnVec N r') ≠ 0 → dot w (srcVec N r) ≤ dot w (srcVec N r')) →
      0 < dot w (rxnVec N r)

/-- The monomial `x^y`. -/
def monomial {n : ℕ} (y : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j, x j ^ y j

/-- `z` lies in the stoichiometric subspace `span {y'_r - y_r}`. -/
def InStoichSubspace {n m : ℕ} (N : Network n m) (z : Fin n → ℝ) : Prop :=
  ∃ c : Fin m → ℝ, ∀ i, z i = ∑ r, c r * rxnVec N r i

/-- `x` is a positive solution on `[0, ∞)` of the mass-action system with rates `κ(t)` in
`[kMin, kMax]`. -/
def IsKappaVariableSolution {n m : ℕ} (N : Network n m) (kMin kMax : ℝ)
    (κ : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ r, kMin ≤ κ t r ∧ κ t r ≤ kMax) ∧
  (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
  (∀ t, 0 ≤ t → ∀ i,
    HasDerivAt (fun s => x s i) (∑ r, κ t r * monomial (N.src r) (x t) * rxnVec N r i) t)

/-- Extended Permanence Conjecture (Craciun–Nazarov–Pantea). -/
def Goal : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
  ∀ N : Network n m, IsEndotactic N →
  ∀ kMin kMax : ℝ, 0 < kMin → kMin ≤ kMax →
  ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) →
  ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
    ∀ (κ : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsKappaVariableSolution N kMin kMax κ x →
      InStoichSubspace N (fun i => x 0 i - x₀ i) →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, δ ≤ x t i ∧ x t i ≤ M

end Boundless.Problems.Curated.EndotacticPermanence

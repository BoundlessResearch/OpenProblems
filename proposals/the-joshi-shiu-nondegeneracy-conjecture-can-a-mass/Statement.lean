/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B175ai-AS1474): the
Joshi–Shiu nondegeneracy conjecture for mass-action steady-state varieties.

Joshi and Shiu (2017, Conjecture 2.3) conjectured that if a mass-action chemical reaction
network has finitely many positive steady states for every rate vector `κ > 0` and conservation
total `b`, and attains `p` positive steady states for some `(κ, b)`, then there is a parameter
choice `(κ', b')` yielding at least `p` *nondegenerate* positive steady states. Feliu, Henriksson
and Pascual-Escudero (The generic geometry of steady state varieties, arXiv:2412.17798v3, 2026)
restate it as open: "It has been proven for small networks ... and for rk(N)=1 ..., but the
general case remains open." They prove the `ℓ = 2` (two-steady-state) case; the general case
`p ≥ 3` is open.

This is distinct from the Global Attractor Conjecture on the site (`CS-J-CB-0025`), which
concerns convergence of complex-balanced systems.

`Goal` states the conjecture for every `p ≥ 1`.

Modelling choices:
* `MassActionNetwork n r d`: `n` species, `r` reactions, with nonnegative integer reactant
  matrix `Y`, integer stoichiometric matrix `N`, and a conservation-law matrix `W` (`d × n`)
  with `W·N = 0`.
* `massActionFlux` is the polynomial flux `f_κ(x)_s = Σ_j N_{sj} κ_j Π_t x_t^{Y_{tj}}`.
* A positive steady state lies in `{x > 0 : f_κ(x) = 0, W·x = b}`.
* Nondegeneracy (minor caveat): there is a selection of `n - d` species rows making the
  augmented square Jacobian (those rows of the reaction Jacobian stacked on the `d` conservation
  rows `W`) have nonzero determinant — a proxy for nondegeneracy inside the stoichiometric
  compatibility class.
* The full conjecture is stated for all `p ≥ 1`; the proved cases (small networks, rank-1,
  `p = 2`) are included and the open content is `p ≥ 3`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.JoshiShiuNondegeneracy

/-- A mass-action network: `n` species, `r` reactions, nonnegative integer reactant-complex
matrix `Y`, integer stoichiometric matrix `N`, and a conservation-law matrix `W` (`d × n`) with
`W·N = 0`. -/
structure MassActionNetwork (n r d : ℕ) where
  reactant : Fin n → Fin r → ℕ
  stoich : Matrix (Fin n) (Fin r) ℤ
  consLaw : Matrix (Fin d) (Fin n) ℝ
  cons_orth : ∀ (i : Fin d) (j : Fin r), ∑ s : Fin n, consLaw i s * (stoich s j : ℝ) = 0

/-- Mass-action flux `f_κ(x)_s = Σ_j N_{sj} κ_j Π_t x_t^{Y_{tj}}`. -/
noncomputable def massActionFlux {n r d : ℕ} (net : MassActionNetwork n r d)
    (kappa : Fin r → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun s => ∑ j : Fin r, (net.stoich s j : ℝ) * kappa j * ∏ t : Fin n, (x t) ^ (net.reactant t j)

/-- Positive steady states in the compatibility class `W·x = b` for positive `κ`. -/
def positiveSteadyStates {n r d : ℕ} (net : MassActionNetwork n r d)
    (kappa : Fin r → ℝ) (b : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ s : Fin n, 0 < x s) ∧
    (∀ s : Fin n, massActionFlux net kappa x s = 0) ∧
    (∀ i : Fin d, ∑ s : Fin n, net.consLaw i s * x s = b i)}

/-- Augmented Jacobian: the reaction Jacobian on a selection of `n - d` species rows, stacked on
the `d` conservation rows `W`, as a square `((n-d)+d) × n` matrix. -/
noncomputable def steadyStateJacobian {n r d : ℕ} (net : MassActionNetwork n r d)
    (rows : Fin (n - d) → Fin n) (kappa : Fin r → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin ((n - d) + d)) (Fin n) ℝ :=
  fun row col =>
    if h : row.val < n - d then
      let s := rows ⟨row.val, h⟩
      ∑ j : Fin r,
        (net.stoich s j : ℝ) * kappa j * (net.reactant col j : ℝ) *
          (∏ t : Fin n,
            if t = col then (x t) ^ (net.reactant t j - 1) else (x t) ^ (net.reactant t j))
    else
      net.consLaw ⟨row.val - (n - d), by omega⟩ col

/-- `x` is a nondegenerate positive steady state if some selection of `n - d` species rows makes
the square augmented Jacobian nonsingular. -/
def IsNondegenerateSteadyState {n r d : ℕ} (hd : d ≤ n) (net : MassActionNetwork n r d)
    (kappa : Fin r → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ rows : Fin (n - d) → Fin n,
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      steadyStateJacobian net rows kappa x ⟨i.val, by omega⟩ j
    M.det ≠ 0

/-- The Joshi–Shiu nondegeneracy conjecture. -/
def Goal : Prop :=
  ∀ (n r d p : ℕ) (hd : d ≤ n), 1 ≤ n → 1 ≤ r → 1 ≤ p →
    ∀ net : MassActionNetwork n r d,
      (∀ (kappa : Fin r → ℝ) (b : Fin d → ℝ),
        (∀ j, 0 < kappa j) → Set.Finite (positiveSteadyStates net kappa b)) →
      (∃ (kappa : Fin r → ℝ) (b : Fin d → ℝ),
        (∀ j, 0 < kappa j) ∧
        ∃ S : Finset (Fin n → ℝ), S.card = p ∧
          ∀ x ∈ S, x ∈ positiveSteadyStates net kappa b) →
      ∃ (kappa' : Fin r → ℝ) (b' : Fin d → ℝ),
        (∀ j, 0 < kappa' j) ∧
        ∃ S' : Finset (Fin n → ℝ), S'.card = p ∧
          ∀ x ∈ S', x ∈ positiveSteadyStates net kappa' b' ∧
            IsNondegenerateSteadyState hd net kappa' x

end Boundless.Problems.Curated.JoshiShiuNondegeneracy

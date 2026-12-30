import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.NhdsWithin

/-!
# DB999: Limit of the Stabilisability Radius of M(θ, c, β) via Bounded-Digit Mean Digits

Primary source:
  Carl P. Dettmann,
  "Beta representations with minimal mean digit",
  arXiv:2509.08532v3 [math.DS] (November 23, 2026), Section 2, Conjecture 1 (eq. `e:rhodbar`).
  URL: https://arxiv.org/abs/2509.08532

Verbatim open quote (arXiv:2509.08532v3, Section 2, Conjecture 1):
  `\lim_{\theta\to 0}\tilde{\rho}(\mathcal{M}(\theta,c,\beta))=c^{1/(\bar{d}^{(bdd)}(\beta)+1)}`

Immediately following sentence:
  "Here, the conjecture includes the statement that the limit exists, M(θ, c, β) is defined in
   (14) with conditions β >= c^{-1} > 1, and \bar{d}^{(bdd)}(β) is given by (6), that is, the
   infimum of mean digits for beta representations of the initial value u, using bounded digits."

Formalization notes:
  - Self-contained against Mathlib `v4.36.0` over `ℝ`.
  - Re-formalized faithfully against Equations (6), (13), (14), and Conjecture 1 of
    `arXiv:2509.08532v3`, fixing five fatal defects in Batch 236 `Domain5_DatabasesDMIR.lean`:
    1. Uses the exact rotation matrix `A_1(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` (`Real.cos`,
       `Real.sin`) instead of the erroneous shear matrix `[[1, θ], [0, 1]]`.
    2. Uses the exact diagonal scaling matrix `A_2(c, β) = diag(c, β c)` instead of swapping
       `c` and `β c` to `diag(β c, c)`.
    3. Formalizes the **stabilisability radius** `rhoTilde(M)` (infimum of exponential decay rates
       over controlled switching sequences `{σ_k}`, supremum over `x ∈ ℝ² \ {0}`) rather than
       the maximal-norm joint spectral radius.
    4. Defines `dBarBdd(β)` as `sup_{u > 0} inf_{{d_j} ∈ B_0} limsup_{k→∞} (1/k) ∑_{j=0}^k d_j`
       over all real `u > 0` and bounded nonnegative integer digit sequences `d : ℕ → ℕ` with
       `∑_{j=0}^∞ d_j / β^j = u` (`B_0` yields the same supremum as any finite `J`), instead of
       restricting to `u = 1` only.
    5. States the target limit as real `Filter.Tendsto` along the punctured neighborhood
       `nhdsWithin 0 {theta : ℝ | theta ≠ 0}` to `c ^ (1 / (dBarBdd beta + 1))`, instead of
       asserting existence of a rational limit `L : QVal` (which is false for e.g. `β = 2, c = 1/2`).
  - Note on norm inequality: `‖x(k)‖₂ ≤ M * λ^k * ‖x₀‖₂` (for `M > 0, λ ≥ 0`) is stated
    equivalently in squared Euclidean norm `normSq2 (x k) ≤ (M * λ^k)^2 * normSq2 x0`.
  - Sanity theorems verify the exact values of `switchedMat1 0` and `switchedMat2 c beta`.
-/

namespace DriveCurated.Batch236.DB999

/-- Rotation matrix `A₁(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` (eq. 14). -/
noncomputable def switchedMat1 (theta : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => Real.cos theta
  | 0, 1 => Real.sin theta
  | 1, 0 => -Real.sin theta
  | 1, 1 => Real.cos theta

/-- Diagonal contracting/expanding matrix `A₂(c, β) = [[c, 0], [0, β * c]]` (eq. 14). -/
noncomputable def switchedMat2 (c beta : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => c
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => beta * c

/-- Action of a `2 × 2` real matrix on a vector in `ℝ²`. -/
noncomputable def matVec2 (A : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => A i 0 * v 0 + A i 1 * v 1

/-- Squared Euclidean norm `‖v‖₂² = v₀² + v₁²` on `ℝ²`. -/
noncomputable def normSq2 (v : Fin 2 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2

/-- Trajectory `x(k)` of the switched linear system `x(k+1) = A_{σ_k} x(k)` (`false ↦ A₁`,
    `true ↦ A₂`) starting from `x(0) = x0`. -/
noncomputable def switchedOrbit (theta c beta : ℝ) (x0 : Fin 2 → ℝ) (sig : ℕ → Bool) :
    ℕ → Fin 2 → ℝ
  | 0 => x0
  | k + 1 =>
      matVec2 (if sig k then switchedMat2 c beta else switchedMat1 theta)
        (switchedOrbit theta c beta x0 sig k)

/-- Pointwise stabilisability rate `ρ̃_x(M(θ, c, β))` at initial state `x0` (eq. 13). -/
noncomputable def rhoTildeAt (theta c beta : ℝ) (x0 : Fin 2 → ℝ) : ℝ :=
  sInf { lam : ℝ |
    0 ≤ lam ∧ ∃ M : ℝ, 0 < M ∧ ∃ sig : ℕ → Bool,
      ∀ k : ℕ, normSq2 (switchedOrbit theta c beta x0 sig k) ≤ (M * lam ^ k) ^ 2 * normSq2 x0 }

/-- Stabilisability radius `ρ̃(M(θ, c, β)) = sup_{x ∈ ℝ² \ {0}} ρ̃_x(M(θ, c, β))` (eq. 13). -/
noncomputable def rhoTilde (theta c beta : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x0 : Fin 2 → ℝ, x0 ≠ 0 ∧ r = rhoTildeAt theta c beta x0 }

/-- `d : ℕ → ℕ` is a bounded-digit beta representation of `u` in base `β` starting at `J = 0`:
    `{d_j} ∈ ℓ^∞(ℕ, ℕ)` and `u = ∑_{j=0}^∞ d_j / β^j`. -/
def hasBetaExpansion (beta u : ℝ) (d : ℕ → ℕ) : Prop :=
  (∃ B : ℕ, ∀ j : ℕ, d j ≤ B) ∧
  Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), (d j : ℝ) / beta ^ j)
    Filter.atTop (nhds u)

/-- Asymptotic upper mean digit `limsup_{k → ∞} (1 / (k + 1)) ∑_{j=0}^k d_j`.
    Because `{d_j}` is bounded, shifting `k` vs `k + 1` leaves the `limsup` unchanged. -/
noncomputable def limsupMeanDigit (d : ℕ → ℕ) : ℝ :=
  Filter.limsup (fun k : ℕ => (∑ j ∈ Finset.range (k + 1), (d j : ℝ)) / ((k : ℝ) + 1))
    Filter.atTop

/-- Infimal bounded-digit mean digit `d̄^{(bdd)}_0(β, u)` for representing `u > 0` in base `β`
    (eq. 6). -/
noncomputable def dBarBddAt (beta u : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ d : ℕ → ℕ, hasBetaExpansion beta u d ∧ v = limsupMeanDigit d }

/-- Extremal bounded-digit mean digit `d̄^{(bdd)}(β) = sup_{u > 0} d̄^{(bdd)}_0(β, u)`
    (eq. 6; shifting finite `J` merely scales `u` by `β^J`, leaving the supremum over `ℝ_{>0}`
    invariant). -/
noncomputable def dBarBdd (beta : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ u : ℝ, 0 < u ∧ v = dBarBddAt beta u }

/--
Open Problem DB999 (Dettmann, `arXiv:2509.08532v3`, Section 2, Conjecture 1):
For all real parameters `c, β` satisfying `β ≥ c⁻¹ > 1`, the limit as `θ → 0` (`θ ≠ 0`)
of the stabilisability radius `ρ̃(M(θ, c, β))` exists and equals `c^{1 / (d̄^{(bdd)}(β) + 1)}`.
-/
def BetaMinMeanDigitStabilisabilityLimit : Prop :=
  ∀ c beta : ℝ,
    0 < c → 1 < 1 / c → 1 / c ≤ beta →
    Filter.Tendsto (fun theta : ℝ => rhoTilde theta c beta)
      (nhdsWithin 0 {theta : ℝ | theta ≠ 0})
      (nhds (c ^ (1 / (dBarBdd beta + 1))))

/-- Sanity check 1: at `θ = 0`, `A₁(0)` is the `2 × 2` identity matrix on every basis vector. -/
theorem db999_sanity_rot_zero (v : Fin 2 → ℝ) (i : Fin 2) :
    matVec2 (switchedMat1 0) v i = v i := by
  fin_cases i <;> simp [matVec2, switchedMat1, Real.cos_zero, Real.sin_zero]

/-- Sanity check 2: `A₂(c, β)` scales the two coordinates by `c` and `β * c` respectively. -/
theorem db999_sanity_diag (c beta : ℝ) (v : Fin 2 → ℝ) :
    matVec2 (switchedMat2 c beta) v 0 = c * v 0 ∧
    matVec2 (switchedMat2 c beta) v 1 = beta * c * v 1 := by
  constructor <;> simp [matVec2, switchedMat2]

end DriveCurated.Batch236.DB999

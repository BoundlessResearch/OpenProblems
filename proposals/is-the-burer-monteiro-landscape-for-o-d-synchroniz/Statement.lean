/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B157ai-AS1299):
the sharp `2p/(d+1)` condition-number threshold for benign Burer–Monteiro optimization
landscapes in orthogonal group `O(d)` synchronization.

Shuyang Ling, Improved Global Landscape Guarantees for Low-rank Factorization in
Synchronization (arXiv:2601.20292v2, 15 Mar 2026, math.OC), Conjecture 2.11. For
`O(d)`-synchronization with data matrix `L ⪰ 0`, ground truth `Z` with `LZ = 0`, and
Burer–Monteiro rank `p`, Ling conjectures that the landscape of the nonconvex problem (1.3)
`min Tr(SᵀLS)` over `St(d,p)^n` is benign (every second-order stationary point is globally
optimal) whenever `λ_max(L)/λ_{d+1}(L) < 2p/(d+1)`. Proven for `d = 1` (sharp) and for
`d ≥ 2` under a roughly 4× smaller threshold; the sharp threshold is left open.

`Goal` states that every second-order stationary point `S` is globally optimal
(`Tr(SᵀLS) = 0`) under the conjectured condition-number bound.

Modelling choices:
* `IsStiefelFactor`/`IsTangent` encode the Stiefel constraint `S_i S_iᵀ = I_d` and the
  Riemannian tangent space.
* `lagrangeBlock` is the block-diagonal Lagrange multiplier; `IsSecondOrderStationary`
  combines first-order stationarity `(L - D(S))S = 0` with the curvature condition
  `Tr(Uᵀ(L - D(S))U) ≥ 0` on all tangent vectors.
* `HasSpectralCondBound` supplies `λ_max(L) ≤ bMax` (Rayleigh) and `λ_{d+1}(L) ≥ bMin` on
  `col(Z)ᗮ`, which together imply the ratio `λ_max/λ_{d+1} ≤ bMax/bMin`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

noncomputable section
open scoped Classical BigOperators

namespace Boundless.Problems.Curated.BurerMonteiroSyncLandscape

/-- Block matrix `L ∈ ℝ^{(nd)×(nd)}` indexed by `Fin n × Fin d`. -/
abbrev BlockMat (n d : ℕ) := Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ

/-- Burer–Monteiro factor `S ∈ ℝ^{(nd)×p}` with blocks `S_i ∈ ℝ^{d×p}` satisfying the
    Stiefel constraint `S_i S_iᵀ = I_d`. -/
def IsStiefelFactor {n d p : ℕ} (S : Matrix (Fin n × Fin d) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin n) (a b : Fin d),
    (∑ k : Fin p, S (i, a) k * S (i, b) k) = if a = b then 1 else 0

/-- Ground-truth orthogonal factor `Z ∈ ℝ^{(nd)×d}` with `Z_i ∈ O(d)`. -/
def IsOrthogonalFactor {n d : ℕ} (Z : Matrix (Fin n × Fin d) (Fin d) ℝ) : Prop :=
  IsStiefelFactor Z

/-- Burer–Monteiro synchronization objective `f(S) = Tr(SᵀLS)`. -/
def bmObj {n d p : ℕ} (L : BlockMat n d)
    (S : Matrix (Fin n × Fin d) (Fin p) ℝ) : ℝ :=
  (S.transpose * L * S).trace

/-- Riemannian tangent vector `U ∈ T_S`: each block satisfies `U_i S_iᵀ + S_i U_iᵀ = 0`. -/
def IsTangent {n d p : ℕ} (S U : Matrix (Fin n × Fin d) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin n) (a b : Fin d),
    (∑ k : Fin p, (U (i, a) k * S (i, b) k + S (i, a) k * U (i, b) k)) = 0

/-- Block-diagonal Lagrange multiplier `D(S)` with blocks
    `D_i(S) = (1/2)((LS)_i S_iᵀ + S_i (LS)_iᵀ)`. -/
def lagrangeBlock {n d p : ℕ} (L : BlockMat n d)
    (S : Matrix (Fin n × Fin d) (Fin p) ℝ) : BlockMat n d :=
  fun r c =>
    if r.1 = c.1 then
      ((1 : ℝ) / 2) *
        (∑ k : Fin p,
          ((L * S) (r.1, r.2) k * S (c.1, c.2) k +
           S (r.1, r.2) k * (L * S) (c.1, c.2) k))
    else 0

/-- First-order Riemannian stationarity: `(L - D(S)) S = 0`. -/
def IsFirstOrderStationary {n d p : ℕ} (L : BlockMat n d)
    (S : Matrix (Fin n × Fin d) (Fin p) ℝ) : Prop :=
  (L - lagrangeBlock L S) * S = 0

/-- Second-order Riemannian stationarity: first-order stationary and
    `Tr(Uᵀ(L - D(S))U) ≥ 0` for all tangent vectors `U`. -/
def IsSecondOrderStationary {n d p : ℕ} (L : BlockMat n d)
    (S : Matrix (Fin n × Fin d) (Fin p) ℝ) : Prop :=
  IsStiefelFactor S ∧
  IsFirstOrderStationary L S ∧
  ∀ U : Matrix (Fin n × Fin d) (Fin p) ℝ,
    IsTangent S U → (U.transpose * (L - lagrangeBlock L S) * U).trace ≥ 0

/-- Spectral bounds: `λ_max(L) ≤ bMax` (Rayleigh) and `λ_{d+1}(L) ≥ bMin` on `col(Z)ᗮ`. -/
def HasSpectralCondBound {n d : ℕ} (L : BlockMat n d)
    (Z : Matrix (Fin n × Fin d) (Fin d) ℝ) (bMax bMin : ℝ) : Prop :=
  L.IsSymm ∧
  L * Z = 0 ∧
  bMin > 0 ∧ bMax ≥ bMin ∧
  (∀ v : Fin n × Fin d → ℝ,
    0 ≤ (∑ r, ∑ c, v r * L r c * v c) ∧
    (∑ r, ∑ c, v r * L r c * v c) ≤ bMax * (∑ r, (v r) ^ 2)) ∧
  (∀ v : Fin n × Fin d → ℝ,
    (∀ a : Fin d, ∑ r, Z r a * v r = 0) →
    bMin * (∑ r, (v r) ^ 2) ≤ ∑ r, ∑ c, v r * L r c * v c)

/-- **Sharp `2p/(d+1)` threshold for benign Burer–Monteiro landscapes in `O(d)`
    synchronization** (Shuyang Ling, arXiv:2601.20292v2, Conjecture 2.11). Is every
    second-order stationary point `S ∈ St(d,p)^n` of `min Tr(SᵀLS)` globally optimal
    (`Tr(SᵀLS) = 0`) whenever `L ⪰ 0`, `LZ = 0` and `λ_max(L)/λ_{d+1}(L) < 2p/(d+1)`? -/
def Goal : Prop :=
  ∀ (n d p : ℕ), n ≥ 2 → d ≥ 1 → p ≥ d + 1 →
  ∀ (L : BlockMat n d) (Z : Matrix (Fin n × Fin d) (Fin d) ℝ) (bMax bMin : ℝ),
    IsOrthogonalFactor Z →
    HasSpectralCondBound L Z bMax bMin →
    bMax / bMin < (2 * (p : ℝ)) / ((d : ℝ) + 1) →
    ∀ S : Matrix (Fin n × Fin d) (Fin p) ℝ,
      IsSecondOrderStationary L S →
      bmObj L S = 0

end Boundless.Problems.Curated.BurerMonteiroSyncLandscape

/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B154ai-AS1269): does the
2-log-Sobolev constant of the generalized qudit depolarizing semigroup tensorize exactly?

Question (Dong, Gao, Ou, Yao and Zhou, "Dimension-Free Approximate Tensorization of Quantum
Hypercontractivity for Qudit Depolarizing Semigroups", arXiv:2606.17729, Sec. 1.4, open problem (1)):
for `L_σ(A) = A − Tr(σA) 1` on `M_d` with full-rank `σ`, is `α_2(L_σ^{(n)}) = α_2(L_σ)` for all `n`,
as in the qubit case (King; Beigi–Datta–Rouzé arXiv:1804.10100)? The best known qudit result is
tensorization up to the factor `2/(3 ln 2) ≈ 0.96`.

What `Goal` states (the yes side): for all `d ≥ 2`, `n ≥ 1`, full-rank densities `σ` on `ℂ^d` and
`X ≻ 0` on `(ℂ^d)^{⊗n}`, `α_2(L_σ) · Ent_{2,σ^{⊗n}}(X) ≤ E_{2,L_σ^{(n)}}(X)`. Since
`α_2(L_σ^{(n)}) ≤ α_2(L_σ)` always holds, this is exactly `α_2(L_σ^{(n)}) = α_2(L_σ)`.

Formalisation choices:
* `α_2(L_σ) = (1 − 2λ)/ln(1/λ − 1)` with `λ = λ_min(σ)` and value `1/2` at `λ = 1/2`
  (Beigi–Datta–Rouzé, Theorem 25), used as the single-site constant.
* KMS inner product `⟨X, Y⟩_ρ = Tr(X* ρ^{1/2} Y ρ^{1/2})`, `Γ^{1/2}_ρ(X) = ρ^{1/4} X ρ^{1/4}`,
  `Ent_{2,ρ}(X) = Tr[Y² ln Y²] − Tr[Y² ln ρ] − ‖X‖²_{ρ,2} ln ‖X‖²_{ρ,2}` with `Y = Γ^{1/2}_ρ(X)`
  (Definition 2.5 at `p = 2`), and `E_2(X) = ⟨X, L_σ^{(n)} X⟩_{σ^{⊗n}}` (Sec. 2.4 at `p = 2`).
* Matrix functions use the spectral decomposition of Hermitian matrices; `(ℂ^d)^{⊗n}` is indexed by
  `Fin n → Fin d`, and `L_σ^{(n)} = ∑_i (id − E_i)` with `E_i` the site-`i` map `A ↦ Tr(σA) 1`.
* Positivity of `σ^{⊗n}` and of `Y²` is taken as a hypothesis (it follows from `σ, X ≻ 0`).
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open BigOperators
open scoped ComplexOrder

namespace Boundless.Problems.Curated.QuditDepolarizingLSITensorization

/-- Basis indices of `(ℂ^d)^{⊗n}`. -/
abbrev QuditIdx (n d : ℕ) : Type := Fin n → Fin d

/-- `f(A)` for Hermitian `A = U diag(λ) U*`. -/
noncomputable def hermitianApply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  U * Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i))) * U.conjTranspose

/-- `A^r` for positive definite `A`. -/
noncomputable def posDefPow {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) (r : ℝ) : Matrix ι ι ℂ :=
  hermitianApply hA.isHermitian (fun x => x ^ r)

/-- `ln A` for positive definite `A`. -/
noncomputable def posDefLog {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) : Matrix ι ι ℂ :=
  hermitianApply hA.isHermitian Real.log

/-- `σ^{⊗n}` in the product basis. -/
def tensorPower (n : ℕ) {d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (QuditIdx n d) (QuditIdx n d) ℂ :=
  Matrix.of fun f g => ∏ k : Fin n, σ (f k) (g k)

/-- Site-`i` map `id ⊗ (A ↦ Tr(σA) 1_d) ⊗ id`. -/
def siteExpectation {n d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ) (i : Fin n)
    (X : Matrix (QuditIdx n d) (QuditIdx n d) ℂ) : Matrix (QuditIdx n d) (QuditIdx n d) ℂ :=
  Matrix.of fun f g =>
    if f i = g i then ∑ u : Fin d, ∑ v : Fin d, σ u v * X (Function.update f i v) (Function.update g i u)
    else 0

/-- `L_σ^{(n)} = ∑_i id ⊗ L_σ ⊗ id` with `L_σ(A) = A − Tr(σA) 1`. -/
def tensorGenerator {n d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (QuditIdx n d) (QuditIdx n d) ℂ) : Matrix (QuditIdx n d) (QuditIdx n d) ℂ :=
  ∑ i : Fin n, (X - siteExpectation σ i X)

/-- KMS inner product `Tr(X* ρ^{1/2} Y ρ^{1/2})`. -/
noncomputable def kmsInner {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosDef) (X Y : Matrix ι ι ℂ) : ℂ :=
  (X.conjTranspose * posDefPow hρ (1 / 2) * Y * posDefPow hρ (1 / 2)).trace

/-- `Γ^{1/2}_ρ(X) = ρ^{1/4} X ρ^{1/4}`. -/
noncomputable def gammaHalf {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosDef) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  posDefPow hρ (1 / 4) * X * posDefPow hρ (1 / 4)

/-- `Ent_{2,ρ}(X)` (Definition 2.5 at `p = 2`). -/
noncomputable def entropy2 {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosDef) (X : Matrix ι ι ℂ) (hY2 : (gammaHalf hρ X * gammaHalf hρ X).PosDef) : ℝ :=
  let Y2 := gammaHalf hρ X * gammaHalf hρ X
  let nsq := (kmsInner hρ X X).re
  (Y2 * posDefLog hY2).trace.re - (Y2 * posDefLog hρ).trace.re - nsq * Real.log nsq

/-- `E_2(X) = ⟨X, L_σ^{(n)} X⟩_{σ^{⊗n}}`. -/
noncomputable def dirichlet2 {n d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσn : (tensorPower n σ).PosDef) (X : Matrix (QuditIdx n d) (QuditIdx n d) ℂ) : ℝ :=
  (kmsInner hσn X (tensorGenerator σ X)).re

/-- `α_2(L_σ) = (1 − 2λ_min)/ln(1/λ_min − 1)`, `1/2` at `λ_min = 1/2`. -/
noncomputable def singleSiteAlpha2 {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.PosDef) : ℝ :=
  let lam := sInf (Set.range hσ.isHermitian.eigenvalues)
  if lam = 1 / 2 then 1 / 2 else (1 - 2 * lam) / Real.log (lam⁻¹ - 1)

/-- Exact tensorization of the 2-LSI constant for qudit depolarizing semigroups. -/
def Goal : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, 1 ≤ n →
  ∀ (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosDef), σ.trace = 1 →
  ∀ (hσn : (tensorPower n σ).PosDef) (X : Matrix (QuditIdx n d) (QuditIdx n d) ℂ), X.PosDef →
  ∀ hY2 : (gammaHalf hσn X * gammaHalf hσn X).PosDef,
    singleSiteAlpha2 hσ * entropy2 hσn X hY2 ≤ dirichlet2 hσn X

end Boundless.Problems.Curated.QuditDepolarizingLSITensorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# DB998: Uniform Degree Upper Bound for SOS Representations under Boundary Hessian Conditions

Primary source:
  Lorenzo Baldi and Michal Kočvara,
  "Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite
   Programming",
  arXiv:2612.07255v1 [math.OC] (December 4, 2026), Section 2.1, Definition 1 and Conjecture 1.
  URL: https://arxiv.org/abs/2612.07255

Verbatim open quote (arXiv:2612.07255v1, Section 2.1, Conjecture 1):
  "Fix g = (g_1,...,g_m) such that Q(g) is Archimedean and S(g) != \emptyset. There exists a
   function \Phi_g, with values in \mathbb{N} and nondecreasing in each argument, such that
   sosdeg_g(f) <= \Phi_g(d, M, N, \rho^{-1}, \gamma^{-1}, \kappa) for every polynomial f >= 0
   on S(g) satisfying the BHC and such that: deg(f) <= d; ||f||_1 <= M; #Z <= N;
   min_{z_i != z_j in Z} ||z_i - z_j||_2 >= \rho; f(\xi) >= \gamma u_Z(\xi) for all
   \xi in S(g); \kappa_{BHC}(f; g) <= \kappa."

Immediately following sentence:
  "When the polynomial f is strictly positive or has zeros in the interior of the semialgebraic
   set, this conjecture generalizes [32, Th. 31]."

Formalization notes:
  - Re-formalized faithfully over `MvPolynomial (Fin n) ℝ` (`Mathlib.Algebra.MvPolynomial.*`),
    fixing fatal defects in Batch 236 `Domain5_DatabasesDMIR.lean`:
    1. Batch 236 replaced Marshall's Boundary Hessian Conditions (LICQ, Strict Complementarity,
       Second Order Sufficiency, and slack `β_BHC = 1 / κ_BHC`) with an ad-hoc local quadratic
       growth condition `SatisfiesBHCMargin`, making the supplied formalization provably false
       (e.g., `f(x) = x` on `g = [x^3, 1 - x^2]` satisfies quadratic growth `x >= x^2` on `[0, 1]`
       with Archimedean `Q(g)`, yet `x ∉ Q(x^3, 1 - x^2)`).
    2. Uses the exact global polynomial `u_Z(x) = ∏_{z ∈ Z} ||x - z||_2^2` (`u_∅ = 1`),
       monomial `ℓ₁`-norm `||f||_1 = ∑_α |c_α|`, algebraic gradient `polyGrad`, and Hessian
       `polyHess` via `MvPolynomial.pderiv`, with Rayleigh-quotient characterization of
       `σ_min(A_J)` (`β_LICQ`) and `λ_min(H_J)` (`β_SOSC`) over `ker(A_J^T)`.
    3. Quantifies over real SOS multipliers in `ℝ[x_1, ..., x_n]` and arbitrary real zeros `Z`
       rather than restricting to `ℚ[x]` and rational zeros `ℚ^n`.
  - Sanity theorems prove `IsSOS 0`, `isSOS_eval_nonneg`, and `inTruncatedQuadMod_mono`.
-/

namespace DriveCurated.Batch236.DB998

/-- A real multivariate polynomial is a sum of squares (SOS) if it equals a finite sum of
    squares of real multivariate polynomials. -/
def IsSOS {n : Nat} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ L : List (MvPolynomial (Fin n) ℝ), p = (L.map (fun q => q * q)).sum

/-- Membership in the degree-`d` truncated quadratic module `Q_d(g)` (`deg(σ_0) <= d` and
    `deg(σ_i * g_i) <= d` for all `i`). -/
def InTruncatedQuadMod {n m : Nat} (g : Fin m → MvPolynomial (Fin n) ℝ) (d : Nat)
    (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (s0 : MvPolynomial (Fin n) ℝ) (s : Fin m → MvPolynomial (Fin n) ℝ),
    IsSOS s0 ∧ s0.totalDegree ≤ d ∧
    (∀ i : Fin m, IsSOS (s i) ∧ (s i * g i).totalDegree ≤ d) ∧
    f = s0 + ∑ i : Fin m, s i * g i

/-- Membership in the quadratic module `Q(g) = ⋃_d Q_d(g)`. -/
def InQuadMod {n m : Nat} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ d : Nat, InTruncatedQuadMod g d f

/-- `Q(g)` is Archimedean if for every `f ∈ ℝ[x]`, there exists `N : Nat` with `N - f ∈ Q(g)`. -/
def IsArchimedeanQuadMod {n m : Nat} (g : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℝ, ∃ N : Nat, InQuadMod g (MvPolynomial.C (N : ℝ) - f)

/-- Basic closed semialgebraic set `S(g) = { x ∈ ℝ^n | ∀ i, g_i(x) ≥ 0 }`. -/
def InSemialgebraicSet {n m : Nat} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, 0 ≤ MvPolynomial.eval x (g i)

/-- Monomial-basis `ℓ₁` coefficient norm `‖p‖₁ = ∑_α |coeff_α(p)|`. -/
noncomputable def polyL1Norm {n : Nat} (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ α ∈ p.support, |p.coeff α|

/-- Algebraic gradient `∇p(z) ∈ ℝ^n` via `MvPolynomial.pderiv`. -/
noncomputable def polyGrad {n : Nat} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => MvPolynomial.eval z (MvPolynomial.pderiv i p)

/-- Algebraic Hessian `(∇²p(z))_{i,j}` via iterated `MvPolynomial.pderiv`. -/
noncomputable def polyHess {n : Nat} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv j p))

/-- Global distance polynomial `u_Z(x) = ∏_{z ∈ Z} ‖x - z‖₂²` (`u_∅ = 1`). -/
noncomputable def distPolyZ {n : Nat} (Z : Finset (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∏ z ∈ Z, ∑ i : Fin n, (x i - z i) ^ 2

/--
Exact Boundary Hessian Conditions (Definition 1 of `arXiv:2612.07255v1`) with quantitative
margin `β_BHC(f; g) >= 1 / κ` (i.e., `κ_BHC(f; g) <= κ`), zero set `Z` of size `<= N`,
pairwise zero separation `>= ρ`, and global `u_Z` lower bound `f(x) >= γ * u_Z(x)` on `S(g)`.
Here `σ_min(A_J) >= β` and `λ_min(H_J) / ‖f‖₁ >= β` are expressed equivalently via
Rayleigh quotients on `ℝ^J` and `ker(A_J^T)`.
-/
def SatisfiesBHCWithBounds {n m : Nat} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) (Z : Finset (Fin n → ℝ))
    (N : Nat) (M rho gamma kappa : ℝ) : Prop :=
  0 < rho ∧ 0 < gamma ∧ 1 ≤ kappa ∧
  polyL1Norm f ≤ M ∧
  Z.card ≤ N ∧
  (∀ x : Fin n → ℝ, (InSemialgebraicSet g x ∧ MvPolynomial.eval x f = 0) ↔ x ∈ Z) ∧
  (∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 ≠ z2 → rho ^ 2 ≤ ∑ i : Fin n, (z1 i - z2 i) ^ 2) ∧
  (∀ x : Fin n → ℝ, InSemialgebraicSet g x → gamma * distPolyZ Z x ≤ MvPolynomial.eval x f) ∧
  (let beta : ℝ := 1 / kappa
   ∀ z ∈ Z,
     ∃ (J : Finset (Fin m)) (lam : Fin m → ℝ),
       (∀ j ∈ J, MvPolynomial.eval z (g j) = 0) ∧
       (∀ i : Fin m, MvPolynomial.eval z (g i) = 0 ∨ beta ≤ MvPolynomial.eval z (g i)) ∧
       LinearIndependent ℝ (fun j : {x : Fin m // x ∈ J} => polyGrad (g j.1) z) ∧
       (∀ u : Fin m → ℝ,
         beta ^ 2 * (∑ j ∈ J, (u j) ^ 2) ≤
           ∑ i : Fin n, (∑ j ∈ J, u j * polyGrad (g j) z i) ^ 2) ∧
       (∀ j ∈ J, beta * polyL1Norm f ≤ lam j) ∧
       (∀ i : Fin n, polyGrad f z i = ∑ j ∈ J, lam j * polyGrad (g j) z i) ∧
       (let lagrangian := f - ∑ j ∈ J, MvPolynomial.C (lam j) * g j
        ∀ v : Fin n → ℝ,
          (∀ j ∈ J, ∑ i : Fin n, v i * polyGrad (g j) z i = 0) →
          beta * polyL1Norm f * (∑ i : Fin n, (v i) ^ 2) ≤
            ∑ i : Fin n, ∑ k : Fin n, v i * v k * polyHess lagrangian z i k))

/-- Coordinatewise nondecreasing function `Φ_g(d, M, N, ρ⁻¹, γ⁻¹, κ)`. -/
def NonDecreasing6 (Phi : Nat → ℝ → Nat → ℝ → ℝ → ℝ → Nat) : Prop :=
  ∀ d1 d2 M1 M2 N1 N2 r1 r2 g1 g2 k1 k2,
    d1 ≤ d2 → M1 ≤ M2 → N1 ≤ N2 → r1 ≤ r2 → g1 ≤ g2 → k1 ≤ k2 →
    Phi d1 M1 N1 r1 g1 k1 ≤ Phi d2 M2 N2 r2 g2 k2

/--
Open Problem DB998 (Baldi and Kočvara, `arXiv:2612.07255v1`, Section 2.1, Conjecture 1):
For every `g = (g_1, ..., g_m)` with Archimedean quadratic module `Q(g)` and nonempty `S(g)`,
there exists a coordinatewise nondecreasing function `Φ_g` such that every nonzero polynomial
`f >= 0` on `S(g)` satisfying the BHC with parameters `(d, M, N, ρ⁻¹, γ⁻¹, κ)` lies in
the truncated quadratic module `Q_{Φ_g(d, M, N, ρ⁻¹, γ⁻¹, κ)}(g)`.
-/
def UniformSOSDegreeBoundBHC : Prop :=
  ∀ (n m : Nat) (g : Fin m → MvPolynomial (Fin n) ℝ),
    n ≥ 1 →
    IsArchimedeanQuadMod g →
    (∃ x0 : Fin n → ℝ, InSemialgebraicSet g x0) →
    ∃ Phi : Nat → ℝ → Nat → ℝ → ℝ → ℝ → Nat,
      NonDecreasing6 Phi ∧
      ∀ (f : MvPolynomial (Fin n) ℝ) (Z : Finset (Fin n → ℝ))
        (d N : Nat) (M rho gamma kappa : ℝ),
        f ≠ 0 →
        f.totalDegree ≤ d →
        (∀ x : Fin n → ℝ, InSemialgebraicSet g x → 0 ≤ MvPolynomial.eval x f) →
        SatisfiesBHCWithBounds g f Z N M rho gamma kappa →
        InTruncatedQuadMod g (Phi d M N (1 / rho) (1 / gamma) kappa) f

/-- Sanity check 1: the zero polynomial is a sum of squares. -/
theorem db998_isSOS_zero {n : Nat} : IsSOS (0 : MvPolynomial (Fin n) ℝ) :=
  ⟨[], rfl⟩

/-- Sanity check 2: every sum-of-squares polynomial evaluates to a nonnegative real everywhere. -/
theorem db998_isSOS_eval_nonneg {n : Nat} {p : MvPolynomial (Fin n) ℝ} (hp : IsSOS p)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x p := by
  rcases hp with ⟨L, rfl⟩
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

/-- Sanity check 3: the truncated quadratic modules are monotone in the degree bound. -/
theorem db998_inTruncatedQuadMod_mono {n m : Nat} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {d1 d2 : Nat} {f : MvPolynomial (Fin n) ℝ} (hd : d1 ≤ d2)
    (hf : InTruncatedQuadMod g d1 f) : InTruncatedQuadMod g d2 f := by
  rcases hf with ⟨s0, s, hs0, hdeg0, hs, hEq⟩
  exact ⟨s0, s, hs0, le_trans hdeg0 hd,
    fun i => ⟨(hs i).1, le_trans (hs i).2 hd⟩, hEq⟩

end DriveCurated.Batch236.DB998

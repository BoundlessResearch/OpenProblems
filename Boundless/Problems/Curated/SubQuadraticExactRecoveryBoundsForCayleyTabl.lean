import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# DB993: Sub-Quadratic Exact Recovery Bounds for Cayley-Table Completion Under Flatness Priors

Primary source:
  Dongsung Huh,
  "Open Problem: Separating Geometric and Algorithmic Compression via Cayley-Table Completion",
  COLT 2026 Open Problem, arXiv:2605.29885v1 (May 28, 2026), Sections 3–4, Open Problem 2;
  and companion foundation: Dongsung Huh, Lior Horesh, and Halyun Jeong,
  "Functional Compression as Occam's Razor: Algebraic Complexity from Sensitivity Minimization",
  arXiv:2511.23152v5 (Nov 16, 2026).
  URL: https://arxiv.org/abs/2605.29885

Verbatim open quote (arXiv:2605.29885v1, Section 4, Open Problem 2):
  "Can we formally establish an exact recovery guarantee showing that the global
   minimizer of the flatness-regularized empirical loss perfectly completes the
   group table with high probability given only $\mathcal{O}(n \log n)$ uniformly
   sampled entries?"

Formalization notes:
  - Re-formalized faithfully against arXiv:2605.29885v1 (§3–4) and arXiv:2511.23152v5 (§2 eq. 2),
    fixing the fatal defects in Batch 234 `Domain5_DatabasesDMIR.lean`:
    1. Replaces the Frobenius weight-decay energy `factorEnergy` (which Huh explicitly
       contrasts as the failing geometric prior) with the actual Hessian-trace flatness
       objective `hessianFlatness` over observed supported entries `(a, b, a * b)`:
       since `T_{abc}(Θ) = (1/n) Tr(A_a B_b C_c)` is multilinear, its diagonal second
       derivatives vanish identically and `Tr(∇^2 (T_{abc} - δ_{abc})^2)` at exact fit
       equals `(2 / n^2) * (||B_b C_c||_F^2 + ||C_c A_a||_F^2 + ||A_a B_b||_F^2)`.
    2. Replaces arbitrary row/column-covering masks (which allow omitted output symbols)
       with uniform random `m`-subset sampling over `Fin n × Fin n` with `m = O(n log n)`.
  - Sanity theorem constructs the left-regular representation of `Z/2Z` on `Fin 2` and proves
    exact Cayley-table reconstruction `evalOpTensor z2Regular a b c = δ_{abc}`.
-/

namespace DriveCurated.Batch234.DB993

/-- Operator-valued tensor factorization `Θ = (A, B, C)` with `n × n` complex matrix slices. -/
structure OpFactorization (n : Nat) where
  A : Fin n → Matrix (Fin n) (Fin n) ℂ
  B : Fin n → Matrix (Fin n) (Fin n) ℂ
  C : Fin n → Matrix (Fin n) (Fin n) ℂ

/-- Tensor readout `T_{abc}(Θ) = (1 / n) * Tr(A_a B_b C_c)`. -/
noncomputable def evalOpTensor {n : Nat} (fac : OpFactorization n) (a b c : Fin n) : ℂ :=
  (1 / (n : ℂ)) * Matrix.trace (fac.A a * fac.B b * fac.C c)

/-- Squared Frobenius norm `||M||_F^2 = ∑_{i, j} (Re(M_{ij})^2 + Im(M_{ij})^2)`. -/
def frobNormSq {n : Nat} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ((M i j).re * (M i j).re + (M i j).im * (M i j).im)

/-- Supported-triple parameter-sensitivity Hessian trace objective (scaled by `n^2 / 2 > 0`):
    `∑_{(a,b) ∈ Ω} (||B_b C_{ab}||_F^2 + ||C_{ab} A_a||_F^2 + ||A_a B_b||_F^2)`. -/
def hessianFlatness {n : Nat} (op : Fin n → Fin n → Fin n)
    (Ω : Finset (Fin n × Fin n)) (fac : OpFactorization n) : ℝ :=
  ∑ p ∈ Ω,
    let c := op p.1 p.2
    frobNormSq (fac.B p.2 * fac.C c) +
    frobNormSq (fac.C c * fac.A p.1) +
    frobNormSq (fac.A p.1 * fac.B p.2)

/-- Exact empirical interpolation on observed Cayley-table pairs `Ω`. -/
noncomputable def AgreesOnMask {n : Nat} (op : Fin n → Fin n → Fin n)
    (Ω : Finset (Fin n × Fin n)) (fac : OpFactorization n) : Prop :=
  ∀ p ∈ Ω, ∀ c : Fin n, evalOpTensor fac p.1 p.2 c = if op p.1 p.2 = c then 1 else 0

/-- Exact completion of the full group multiplication table on all `n^3` triples. -/
noncomputable def RecoversFullTable {n : Nat} (op : Fin n → Fin n → Fin n)
    (fac : OpFactorization n) : Prop :=
  ∀ a b c : Fin n, evalOpTensor fac a b c = if op a b = c then 1 else 0

/-- Global flatness minimizer among factorizations interpolating the observed mask `Ω`. -/
noncomputable def IsGlobalFlatnessMinimizer {n : Nat} (op : Fin n → Fin n → Fin n)
    (Ω : Finset (Fin n × Fin n)) (fac : OpFactorization n) : Prop :=
  AgreesOnMask op Ω fac ∧
    ∀ fac' : OpFactorization n,
      AgreesOnMask op Ω fac' → hessianFlatness op Ω fac ≤ hessianFlatness op Ω fac'

/-- Observation mask `Ω` yields exact recovery iff every global flatness minimizer recovers
    the entire Cayley table `op`. -/
noncomputable def GoodMask {n : Nat} (op : Fin n → Fin n → Fin n)
    (Ω : Finset (Fin n × Fin n)) : Prop :=
  ∀ fac : OpFactorization n, IsGlobalFlatnessMinimizer op Ω fac → RecoversFullTable op fac

/-- Uniform sample space of all subsets `Ω ⊆ Fin n × Fin n` of exact cardinality `m`. -/
def masksOfSize (n m : Nat) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).powersetCard m

/--
**Open Problem 2 of Huh (`arXiv:2605.29885v1`, COLT 2026)**:
There exists a constant `C > 0` such that for any finite group of sufficiently large order `n`,
given `m = O(n log n)` uniformly sampled entries `Ω ⊆ G × G`, with high probability (`≥ 1 - ε`)
every global minimizer of the flatness objective over exact observed-entry interpolants
perfectly recovers the complete group Cayley table.
-/
noncomputable def CayleyTableFlatnessRecoveryConjecture : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : Nat, 2 ≤ N₀ ∧
        ∀ (n : Nat), N₀ ≤ n →
          ∀ (inst : Group (Fin n)),
            ∃ m : Nat,
              (m : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) ∧
              m ≤ n * n ∧
              let op : Fin n → Fin n → Fin n := fun a b => inst.mul a b
              let allM := masksOfSize n m
              let goodM := allM.filter (GoodMask op)
              (1 - ε) * (allM.card : ℝ) ≤ (goodM.card : ℝ)

/-- Addition mod `2` on `Fin 2`. -/
private def add2 (a b : Fin 2) : Fin 2 :=
  ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Left-regular permutation matrix for `x : Fin 2` in `Z/2Z`. -/
private def permMat2 (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => if add2 x j = i then 1 else 0)

/-- Regular-representation tensor factorization of `Z/2Z` (in `Z/2Z`, `-c = c`). -/
private noncomputable def z2Regular : OpFactorization 2 where
  A := permMat2
  B := permMat2
  C := permMat2

theorem db993_sanity_z2_regular_recovers :
    RecoversFullTable add2 z2Regular := by
  intro a b c
  simp only [evalOpTensor, z2Regular, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    permMat2, Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [add2] <;> norm_num

end DriveCurated.Batch234.DB993

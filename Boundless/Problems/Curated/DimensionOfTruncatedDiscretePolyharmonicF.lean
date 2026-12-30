import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Truncated Discrete Polyharmonic Functions for Reparametrization-Commuting Functionals

Primary source:
  Pierre-Emmanuel Chaput, David Dos Santos Ferreira, and Valentin Féray,
  "Functionals commuting with reparametrizations",
  `arXiv:2611.30506v1` [math.AG / math.CO] (23 Nov 2026),
  Abstract, Section 1.4.2 (`ssec:intro_TruncatedCase`), and Section 5
  (`sec:truncated`, Conjecture 5.1 / `conj:truncated_solutions`).
  URL: https://arxiv.org/abs/2611.30506

Verbatim open quote (Abstract):
  "We also provide a generalization connected to colored permutations, and discuss the
   analogue problems where E = C[T]_0/(T^l) for some l > 0, and where E consists of
   infinitely differentiable functions. Finding a complete description of algebraic
   solutions in these settings is still open."

Mathematical statement (Section 5, Conjecture 5.1):
  By polarization, algebraic functionals `(C[T]_0/(T^l))^n → C[T]_0/(T^l)` commuting with
  reparametrizations reduce to multilinear functionals `φ`, which satisfy
  `φ(T^{x₁}, …, T^{xₙ}) = c(x₁, …, xₙ) T^{x₁ + ⋯ + xₙ}` for a function `c` on positive integer
  tuples satisfying the truncated discrete polyharmonic recurrence:
    `(∑ i, xᵢ) c(x₁, …, xₙ) = ∑ i, xᵢ c(x₁, …, xᵢ + k, …, xₙ)`
  for all `k ≥ 1` with shifted total degree in range. Conjecture 5.1 predicts that for every
  `n ≥ 1` and `ℓ ≥ Nat.choose (n + 1) 2`, the complex vector space `S^n_ℓ` of such functions has
  dimension `n!`.

Formalization notes:
  - Sections 1.4.2 and 5 print `< ℓ` in the display definition of `Ω^n_ℓ`, whereas footnote 2, the
    recurrence condition `x₁ + ⋯ + xₙ ≤ ℓ - k`, Proposition 5.1 (`n = 2, ℓ = 3`, variables
    `c(1,1), c(1,2), c(2,1)`), Proposition 5.2 (`n = 3, ℓ = 6`, 20 variables and 14 equations),
    Section 5.1.3 (`n = 4, ℓ = 10`, 210 variables), and the Corollary on p. 25 all use the closed
    simplex `∑ i, xᵢ ≤ ℓ` (matching the quotient `ℂ[T]₀/(T^(ℓ+1))`). Using strict `< ℓ` would make
    Conjecture 5.1 false at the stated threshold `ℓ = Nat.choose (n + 1) 2` (e.g., at `n = 2, ℓ = 3`,
    strict `< 3` has only `(1, 1)` and dimension `1 ≠ 2!`). Accordingly, `TruncatedOrthant` uses
    `∑ i, x i ≤ ℓ`.
  - Replaces the defective supplied stub `Batch202Deep10.Mod05.OpenProblem_FM601`, which misstated
    the target on `TruncSeries 2` as `Φ f k = α * f k` (refuted by `Φ(a₁ T + a₂ T²) = a₁² T²`).
-/

namespace DriveCurated.Batch202.FM601

/-- The truncated positive discrete orthant
    `Ω^n_ℓ = {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ ∑ i, x i ≤ ℓ}`
    governing the recurrence `x₁ + ⋯ + xₙ + k ≤ ℓ` in Section 5 of `arXiv:2611.30506v1`. -/
def TruncatedOrthant (n ℓ : ℕ) : Type :=
  { x : Fin n → ℕ // (∀ i, 0 < x i) ∧ ∑ i, x i ≤ ℓ }

/-- Shifting the `i`-th coordinate of `x ∈ Ω^n_ℓ` upward by `k` when `∑ j, x j + k ≤ ℓ`. -/
def shiftCoord {n ℓ : ℕ} (x : TruncatedOrthant n ℓ) (i : Fin n) (k : ℕ)
    (hxk : ∑ j, x.1 j + k ≤ ℓ) : TruncatedOrthant n ℓ where
  val := fun j => if j = i then x.1 j + k else x.1 j
  property := by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp
      split_ifs
      · have hj := x.2.1 j; omega
      · exact x.2.1 j
    · have hfn :
          (fun j : Fin n => if j = i then x.1 j + k else x.1 j) =
            fun j => x.1 j + if j = i then k else 0 := by
        funext j
        by_cases h : j = i
        · simp [h]
        · simp [h]
      rw [hfn, Finset.sum_add_distrib, Fintype.sum_ite_eq' i (fun _ => k)]
      exact hxk

/-- A function `c : Ω^n_ℓ → ℂ` is truncated discrete polyharmonic if for every `x ∈ Ω^n_ℓ`
    and every `k ≥ 1` with `∑ j, x j + k ≤ ℓ`,
    `(∑ i, xᵢ) * c(x) = ∑ i, xᵢ * c(x + k eᵢ)`. -/
def IsTruncatedPolyharmonic (n ℓ : ℕ) (c : TruncatedOrthant n ℓ → ℂ) : Prop :=
  ∀ (x : TruncatedOrthant n ℓ) (k : ℕ), 1 ≤ k →
    ∀ hxk : ∑ j, x.1 j + k ≤ ℓ,
      ((∑ i, x.1 i : ℕ) : ℂ) * c x =
        ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * c (shiftCoord x i k hxk)

/-- The `ℂ`-vector space `S^n_ℓ` of truncated discrete polyharmonic functions on `Ω^n_ℓ`. -/
def TruncatedPolyharmonicSpace (n ℓ : ℕ) : Submodule ℂ (TruncatedOrthant n ℓ → ℂ) where
  carrier := { c | IsTruncatedPolyharmonic n ℓ c }
  zero_mem' := by
    intro x k _ _
    change ((∑ i, x.1 i : ℕ) : ℂ) * 0 = ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * 0
    rw [mul_zero]
    symm
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  add_mem' := by
    intro a b ha hb x k hk hxk
    have ha' : IsTruncatedPolyharmonic n ℓ a := ha
    have hb' : IsTruncatedPolyharmonic n ℓ b := hb
    change ((∑ i, x.1 i : ℕ) : ℂ) * (a x + b x) =
      ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * (a (shiftCoord x i k hxk) + b (shiftCoord x i k hxk))
    rw [mul_add, ha' x k hk hxk, hb' x k hk hxk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  smul_mem' := by
    intro r a ha x k hk hxk
    have ha' : IsTruncatedPolyharmonic n ℓ a := ha
    change ((∑ i, x.1 i : ℕ) : ℂ) * (r * a x) =
      ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * (r * a (shiftCoord x i k hxk))
    calc
      ((∑ i, x.1 i : ℕ) : ℂ) * (r * a x)
          = r * (((∑ i, x.1 i : ℕ) : ℂ) * a x) := by ring
      _ = r * ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * a (shiftCoord x i k hxk) := by
          rw [ha' x k hk hxk]
      _ = ∑ i : Fin n, r * (((x.1 i : ℕ) : ℂ) * a (shiftCoord x i k hxk)) := by
          rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ((x.1 i : ℕ) : ℂ) * (r * a (shiftCoord x i k hxk)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/--
**Conjecture 5.1** (`arXiv:2611.30506v1`, Section 5, `conj:truncated_solutions`):
For every integer `n ≥ 1` and every truncation bound `ℓ ≥ Nat.choose (n + 1) 2`,
the complex vector space `S^n_ℓ` of truncated discrete polyharmonic functions on `Ω^n_ℓ`
has dimension `n!`.
-/
def TruncatedPolyharmonicDimConjecture : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → Nat.choose (n + 1) 2 ≤ ℓ →
    Module.finrank ℂ (TruncatedPolyharmonicSpace n ℓ) = Nat.factorial n

/-! ### Sanity checks: explicit `n = 2` iterated semi-product basis solutions -/

/-- The `n = 2` identity-permutation solution `c_id(x₀, x₁) = x₀ / (x₀ + x₁)`. -/
noncomputable def cId2 (ℓ : ℕ) (x : TruncatedOrthant 2 ℓ) : ℂ :=
  ((x.1 0 : ℕ) : ℂ) / (((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ))

/-- The `n = 2` transposition solution `c_{(0 1)}(x₀, x₁) = x₁ / (x₀ + x₁)`. -/
noncomputable def cSwap2 (ℓ : ℕ) (x : TruncatedOrthant 2 ℓ) : ℂ :=
  ((x.1 1 : ℕ) : ℂ) / (((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ))

/-- Sanity check 1: `cId2 ℓ` satisfies the truncated polyharmonic recurrence for all `ℓ`. -/
theorem cId2_mem (ℓ : ℕ) : cId2 ℓ ∈ TruncatedPolyharmonicSpace 2 ℓ := by
  intro x k _ hxk
  have hx0pos := x.2.1 0
  have hden1 : ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hden2 : ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [cId2]
  have hs00 : (shiftCoord x 0 k hxk).1 0 = x.1 0 + k := by simp [shiftCoord]
  have hs01 : (shiftCoord x 0 k hxk).1 1 = x.1 1 := by simp [shiftCoord]
  have hs10 : (shiftCoord x 1 k hxk).1 0 = x.1 0 := by simp [shiftCoord]
  have hs11 : (shiftCoord x 1 k hxk).1 1 = x.1 1 + k := by simp [shiftCoord]
  rw [hs00, hs01, hs10, hs11]
  simp_rw [Nat.cast_add]
  have hd0 : ((x.1 0 : ℕ) : ℂ) + (k : ℂ) + ((x.1 1 : ℕ) : ℂ) =
      ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) := by ring
  have hd1 : ((x.1 0 : ℕ) : ℂ) + (((x.1 1 : ℕ) : ℂ) + (k : ℂ)) =
      ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) := by ring
  rw [hd0, hd1]
  field_simp
  ring

/-- Sanity check 2: `cSwap2 ℓ` satisfies the truncated polyharmonic recurrence for all `ℓ`. -/
theorem cSwap2_mem (ℓ : ℕ) : cSwap2 ℓ ∈ TruncatedPolyharmonicSpace 2 ℓ := by
  intro x k _ hxk
  have hx0pos := x.2.1 0
  have hden1 : ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hden2 : ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [cSwap2]
  have hs00 : (shiftCoord x 0 k hxk).1 0 = x.1 0 + k := by simp [shiftCoord]
  have hs01 : (shiftCoord x 0 k hxk).1 1 = x.1 1 := by simp [shiftCoord]
  have hs10 : (shiftCoord x 1 k hxk).1 0 = x.1 0 := by simp [shiftCoord]
  have hs11 : (shiftCoord x 1 k hxk).1 1 = x.1 1 + k := by simp [shiftCoord]
  rw [hs00, hs01, hs10, hs11]
  simp_rw [Nat.cast_add]
  have hd0 : ((x.1 0 : ℕ) : ℂ) + (k : ℂ) + ((x.1 1 : ℕ) : ℂ) =
      ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) := by ring
  have hd1 : ((x.1 0 : ℕ) : ℂ) + (((x.1 1 : ℕ) : ℂ) + (k : ℂ)) =
      ((x.1 0 : ℕ) : ℂ) + ((x.1 1 : ℕ) : ℂ) + (k : ℂ) := by ring
  rw [hd0, hd1]
  field_simp
  ring

/-- Sample point `(1, 2) ∈ Ω^2_3`. -/
def samplePt23 : TruncatedOrthant 2 3 where
  val := fun i => if i = 0 then 1 else 2
  property := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h : i = 0
      · simp [h]
      · simp [h]
    · rw [Fin.sum_univ_two]
      decide

/-- Sanity check 3: `cId2 3` and `cSwap2 3` are distinct elements of `TruncatedPolyharmonicSpace 2 3`. -/
theorem cId2_ne_cSwap2 : cId2 3 ≠ cSwap2 3 := by
  intro h
  have hval := congrArg (fun f => (f samplePt23).re) h
  have hs0 : samplePt23.1 0 = 1 := rfl
  have hs1 : samplePt23.1 1 = 2 := rfl
  dsimp [cId2, cSwap2] at hval
  rw [hs0, hs1] at hval
  have h12 : (((1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ)) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h12, Complex.div_natCast_re, Complex.div_natCast_re, Complex.natCast_re,
      Complex.natCast_re] at hval
  norm_num at hval

end DriveCurated.Batch202.FM601

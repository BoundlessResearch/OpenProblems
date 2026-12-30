import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Open Problem DB988: Dimension-Independent Subdeterminant-Only Proximity for Mixed-Integer Linear Programs

Primary source: Joseph Paat, Robert Weismantel, and Stefan Weltge,
"Distances of optimal solutions of mixed-integer programs",
`arXiv:1801.08751v1` [math.OC] (26 Jan 2018; published in *Mathematical Programming*, 2020),
Abstract and Conjecture 1.

Consider a mixed-integer linear program `(I-MIP)`:
  `max { cᵀ x : A x ≤ b, xⱼ ∈ ℤ for all j ∈ I }`
defined by an integral matrix `A ∈ ℤ^{m × n}`, an **integral** right-hand side `b ∈ ℤ^m`,
an objective vector `c ∈ ℝ^n`, and an integrality index set `I ⊆ [n]`. Note that integrality
of `b` is essential (by Schrijver §17.2, fractional `b` permits `Ω(n)` proximity even when
`A` is totally unimodular, `Δ = 1`). Let `Δ(A)` denote the maximum absolute determinant of
any square submatrix of `A`.

While Cook, Gerards, Schrijver, and Tardos (1986) proved proximity `O(n Δ)` and Paat,
Weismantel, and Weltge improved this to depend only on `Δ` and `|I|` (and proved `f(Δ)`
for `Δ ≤ 2` when `{I, J} = {∅, [n]}`), Conjecture 1 asserts that in general, for integral `b`,
the `ℓ_∞`-distance between any optimal solution of `(I-MIP)` and a nearest optimal solution
of `(J-MIP)` is bounded by a function `f(Δ)` independent of dimension `n` and `|I|`.
-/

namespace DriveCurated.Batch232.DB988

open BigOperators Matrix

/-- Every `r × r` submatrix of `A : Matrix (Fin m) (Fin n) ℤ` has absolute determinant `≤ Δ`. -/
def MaxSubdetLe {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) : Prop :=
  ∀ (r : ℕ) (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
    |(A.submatrix rows cols).det| ≤ (Δ : ℤ)

/-- Feasibility for `(I-MIP)`: `A x ≤ b` and `x j ∈ ℤ` for all `j ∈ I`. -/
def IsFeasibleMIP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (I : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧
  (∀ j ∈ I, ∃ k : ℤ, x j = (k : ℝ))

/-- Optimality of `x` for `max { cᵀ y : (I-MIP) }`. -/
def IsOptimalMIP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ)
    (I : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  IsFeasibleMIP A b I x ∧
  ∀ y : Fin n → ℝ, IsFeasibleMIP A b I y → ∑ j : Fin n, c j * y j ≤ ∑ j : Fin n, c j * x j

/-- **DB988 (`arXiv:1801.08751v1`, Abstract & Conjecture 1 — Paat–Weismantel–Weltge Proximity Conjecture)**:
    There exists a function `f : ℕ → ℝ` depending solely on `Δ` such that for all `Δ ≥ 1`,
    all integral `A ∈ ℤ^{m×n}` with subdeterminants bounded by `Δ`, all integral `b ∈ ℤ^m`,
    all `c ∈ ℝ^n`, all subsets `I, J ⊆ Fin n` with `(J-MIP)` admitting an optimum, and every
    optimal solution `w` of `(I-MIP)`, there exists an optimal solution `z` of `(J-MIP)` with
    `‖w - z‖_∞ ≤ f Δ`. -/
def SubdeterminantOnlyProximityConjecture : Prop :=
  ∃ f : ℕ → ℝ,
    ∀ (Δ : ℕ), 1 ≤ Δ →
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ)
        (I J : Finset (Fin n)) (w : Fin n → ℝ),
        MaxSubdetLe A Δ →
        IsOptimalMIP A b c I w →
        (∃ z₀ : Fin n → ℝ, IsOptimalMIP A b c J z₀) →
        ∃ z : Fin n → ℝ, IsOptimalMIP A b c J z ∧ ∀ j : Fin n, |w j - z j| ≤ f Δ

/-- Sanity check: for 1D `2x ≤ 1`, `max x`, with `Δ = 2`, the LP optimum `w = 1/2` (`I = ∅`)
    and IP optimum `z = 0` (`J = {0}`) are optimal and satisfy `|w 0 - z 0| = 1/2`. -/
theorem db988_1d_sanity :
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of (fun _ _ => 2)
    let b : Fin 1 → ℤ := fun _ => 1
    let c : Fin 1 → ℝ := fun _ => 1
    let w : Fin 1 → ℝ := fun _ => 1 / 2
    let z : Fin 1 → ℝ := fun _ => 0
    MaxSubdetLe A 2 ∧
      IsOptimalMIP A b c ∅ w ∧
      IsOptimalMIP A b c Finset.univ z ∧
      |w 0 - z 0| = 1 / 2 := by
  intro A b c w z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r rows cols
    match r with
    | 0 => simp
    | 1 => simp [A]
    | r + 2 =>
      exfalso
      have hle := Fintype.card_le_of_embedding rows
      simp at hle
  · refine ⟨⟨fun _ => by norm_num [A, b, w], fun _ h => by simp at h⟩, ?_⟩
    intro y ⟨hy, _⟩
    have hy0 := hy 0
    simp [A, b] at hy0
    simp [c, w]
    linarith
  · refine ⟨⟨fun _ => by norm_num [A, b, z], fun j _ => ⟨0, by simp [z]⟩⟩, ?_⟩
    intro y ⟨hy, hyInt⟩
    obtain ⟨k, hk⟩ := hyInt 0 (Finset.mem_univ 0)
    have hy0 := hy 0
    simp [A, b, hk] at hy0
    have hk_le : k ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      linarith
    simp [c, z, hk]
    exact hk_le
  · simp [w, z]

end DriveCurated.Batch232.DB988

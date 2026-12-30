import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DB1003: Lezanski-Polyak-Lojasiewicz Exponent Dichotomy on Quadric Surfaces

Primary source:
  M. V. Balashov, B. T. Polyak, and A. A. Tremba,
  "Gradient projection and conditional gradient methods for constrained nonconvex
   minimization", Numer. Funct. Anal. Optim. 41(11):1344-1369 (2020) /
  arXiv:1906.11580v1 [math.OC] (June 2019), Section 2.1, Definition 1 and Conjecture 1.
  URL: https://arxiv.org/abs/1906.11580

Verbatim open quote (arXiv:1906.11580v1, `min_on_surface4a.tex` L622-629):
  "Let A_i in R^{n x n} be a symmetric matrix, b_i in R^n, i = 1, 2 and c in R. Suppose
   that the set Q is a quadric nonempty surface, i.e. Q = { x in R^n | (x, A_1 x) +
   (b_1, x) + c = 0 }, f(x) = (x, A_2 x) + (b_2, x) and there exists a unique point of
   the global minimum for the problem min_Q f. Then the exponent alpha in the LPL
   condition near the global minimum equals 2 or 4/3."
Immediately following sentence (`min_on_surface4a.tex` L633):
  "Next we consider a special case when Q = S_1."

Formalization notes:
  - Self-contained formalization over Mathlib reals `ℝ` (no local batch imports).
  - Re-formalized faithfully against `min_on_surface4a.tex` Definition 1 (`PL-general`)
    and Conjecture 1, fixing three defects in Batch 237 `Domain5_DatabasesDMIR.lean`:
    1. Works over exact real vectors `Fin n → ℝ` and real symmetric matrices rather than `ℚ`.
    2. Includes smoothness `‖∇q1(x*)‖² > 0` (`n ≥ 2`) matching Definition 1 (`Q` is a C^1
       manifold near `x*`), excluding degenerate singleton or conical singular points.
    3. Captures the *sharp* (supremum) LPL exponent `α* ∈ {2, 4/3}`: `IsSharpLPLExponent`
       requires `HoldsLPLExponent p q` AND `¬ HoldsLPLExponent p' q'` for every rational
       exponent `p' / q' > p / q` (avoiding Batch 237's bug that accepted intermediate
       exponents such as `α* = 3/2` whenever `LPL(4/3)` holds and `LPL(2)` fails).
-/

namespace DriveCurated.Batch237.DB1003

/-- Euclidean inner product `⟨u, v⟩` on `ℝ^n`. -/
def vecDot : {n : Nat} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | _n + 1, a, b => a 0 * b 0 + vecDot (fun i => a i.succ) (fun i => b i.succ)

private lemma vecDot_two (a b : Fin 2 → ℝ) : vecDot a b = a 0 * b 0 + a 1 * b 1 := by
  change a 0 * b 0 + (a 1 * b 1 + 0) = a 0 * b 0 + a 1 * b 1
  ring

/-- Squared Euclidean norm `‖v‖² = ⟨v, v⟩` on `ℝ^n`. -/
def vecNormSq {n : Nat} (v : Fin n → ℝ) : ℝ := vecDot v v

/-- Matrix-vector product `(A x)_i = ∑_j A_{i,j} x_j`. -/
def matVec {n : Nat} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => vecDot (A i) x

/-- Symmetric real matrix predicate `A_{i,j} = A_{j,i}`. -/
def IsSymmetricMat {n : Nat} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, A i j = A j i

/-- Real quadratic function `q(x) = ⟨x, A x⟩ + ⟨b, x⟩ + c` with symmetric `A`. -/
structure QuadForm (n : Nat) where
  A : Fin n → Fin n → ℝ
  symm : IsSymmetricMat A
  b : Fin n → ℝ
  c : ℝ

/-- Value `q(x) = ⟨x, A x⟩ + ⟨b, x⟩ + c`. -/
def QuadForm.eval {n : Nat} (qf : QuadForm n) (x : Fin n → ℝ) : ℝ :=
  vecDot x (matVec qf.A x) + vecDot qf.b x + qf.c

/-- Gradient `∇q(x) = 2 A x + b`. -/
def QuadForm.grad {n : Nat} (qf : QuadForm n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 2 * vecDot (qf.A i) x + qf.b i

/-- Numerator `‖g‖² ‖n‖² - ⟨g, n⟩²` of the squared tangential projection norm
`‖P_{T_x Q} g‖² = (‖g‖² ‖n‖² - ⟨g, n⟩²) / ‖n‖²` at normal `n = ∇q1(x) ≠ 0`. -/
def projGradNormSqNum {n : Nat} (g normal : Fin n → ℝ) : ℝ :=
  vecNormSq g * vecNormSq normal - (vecDot g normal) ^ 2

/-- LPL condition (Definition 1 of Balashov, Polyak, Tremba, `arXiv:1906.11580v1`)
for rational exponent `α = p / q` (`p ≥ q ≥ 1`) near `x*`:
there exist `μ > 0, δ > 0` such that on `{x ∈ Q : ‖x - x*‖² ≤ δ ∧ ∇q1(x) ≠ 0}`,
`‖P_{T_x Q} ∇f(x)‖^{p/q} ≥ μ (f(x) - f(x*))`, cleared of roots and denominators as
`μ^{2q} · (‖∇q1(x)‖²)^p · (f(x) - f(x*))^{2q} ≤ (‖P_{T_x Q} ∇f(x)‖² · ‖∇q1(x)‖²)^p`. -/
def HoldsLPLExponent {n : Nat} (q1 f : QuadForm n) (xStar : Fin n → ℝ)
    (p q : Nat) : Prop :=
  ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧
    ∀ x : Fin n → ℝ,
      q1.eval x = 0 →
      vecNormSq (fun i => x i - xStar i) ≤ δ →
      0 < vecNormSq (q1.grad x) →
      μ ^ (2 * q) * (vecNormSq (q1.grad x)) ^ p * (f.eval x - f.eval xStar) ^ (2 * q) ≤
        (projGradNormSqNum (f.grad x) (q1.grad x)) ^ p

/-- Sharp LPL exponent `α* = p / q` near `x*`: holds at `(p, q)` and fails at every
strictly larger rational exponent `p' / q' > p / q` (equivalently for all real `α > p/q`
by monotonicity of `u^α` near zero). -/
def IsSharpLPLExponent {n : Nat} (q1 f : QuadForm n) (xStar : Fin n → ℝ)
    (p q : Nat) : Prop :=
  q ≥ 1 ∧ p ≥ q ∧
  HoldsLPLExponent q1 f xStar p q ∧
  ∀ p' q' : Nat, q' ≥ 1 → p' * q > p * q' → ¬ HoldsLPLExponent q1 f xStar p' q'

/-- `x*` is the unique global minimizer of `f` on the quadric surface `Q = {q1 = 0}`. -/
def IsUniqueQuadricMin {n : Nat} (q1 f : QuadForm n) (xStar : Fin n → ℝ) : Prop :=
  q1.eval xStar = 0 ∧
  ∀ x : Fin n → ℝ, q1.eval x = 0 → x = xStar ∨ f.eval xStar < f.eval x

/-- DB1003 Conjecture 1 (Balashov, Polyak, Tremba, `arXiv:1906.11580v1`):
Whenever `x*` is the unique global minimizer of a quadratic `f` on a smooth nonempty quadric
surface `Q = {q1 = 0}` in `ℝ^n` (`n ≥ 2`, `∇q1(x*) ≠ 0`), the sharp LPL exponent near `x*`
equals either `2` or `4/3`. -/
def QuadricLPLExponentDichotomy : Prop :=
  ∀ (n : Nat), n ≥ 2 → ∀ (q1 f : QuadForm n) (xStar : Fin n → ℝ),
    IsUniqueQuadricMin q1 f xStar →
    0 < vecNormSq (q1.grad xStar) →
    IsSharpLPLExponent q1 f xStar 2 1 ∨ IsSharpLPLExponent q1 f xStar 4 3

/-- Sanity witness for DB1003 (based on Example 2 `LPL2D` of `arXiv:1906.11580v1`):
minimizing `f(x, y) = y` on the circle `q1(x, y) = x² + y² - y = 0` has unique smooth
global minimizer `x* = (0, 0)` with `‖∇q1(0, 0)‖² = 1 > 0` and satisfies LPL(`2`). -/
theorem db1003_sanity_witness :
    ∃ (q1 f : QuadForm 2) (xStar : Fin 2 → ℝ),
      IsUniqueQuadricMin q1 f xStar ∧
      0 < vecNormSq (q1.grad xStar) ∧
      HoldsLPLExponent q1 f xStar 2 1 := by
  let q1 : QuadForm 2 :=
    { A := fun i j => if i.val = j.val then 1 else 0
      symm := fun i j => by simp [eq_comm]
      b := fun i => if i.val = 0 then 0 else -1
      c := 0 }
  let f : QuadForm 2 :=
    { A := fun _ _ => 0
      symm := fun _ _ => rfl
      b := fun i => if i.val = 0 then 0 else 1
      c := 0 }
  let xStar : Fin 2 → ℝ := fun _ => 0
  have hq1_eval : ∀ x : Fin 2 → ℝ, q1.eval x = x 0 ^ 2 + x 1 ^ 2 - x 1 := by
    intro x
    simp [q1, QuadForm.eval, vecDot_two, matVec]
    ring
  have hq1_grad0 : ∀ x : Fin 2 → ℝ, q1.grad x 0 = 2 * x 0 := by
    intro x
    simp [q1, QuadForm.grad, vecDot_two]
  have hq1_grad1 : ∀ x : Fin 2 → ℝ, q1.grad x 1 = 2 * x 1 - 1 := by
    intro x
    simp [q1, QuadForm.grad, vecDot_two]
    ring
  have hf_eval : ∀ x : Fin 2 → ℝ, f.eval x = x 1 := by
    intro x
    simp [f, QuadForm.eval, vecDot_two, matVec]
  have hf_grad0 : ∀ x : Fin 2 → ℝ, f.grad x 0 = 0 := by
    intro x
    simp [f, QuadForm.grad, vecDot_two]
  have hf_grad1 : ∀ x : Fin 2 → ℝ, f.grad x 1 = 1 := by
    intro x
    simp [f, QuadForm.grad, vecDot_two]
  refine ⟨q1, f, xStar, ?_, ?_, ?_⟩
  · refine ⟨by rw [hq1_eval]; simp [xStar], ?_⟩
    intro x hx
    rw [hq1_eval] at hx
    rcases lt_or_ge 0 (x 1) with hy | hy
    · right; rw [hf_eval, hf_eval]; simp [xStar]; exact hy
    · left
      have hx0sq : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
      have hx1sq : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
      have hsq0 : x 0 ^ 2 = x 0 * x 0 := by ring
      have hsq1 : x 1 ^ 2 = x 1 * x 1 := by ring
      have hz0 : x 0 * x 0 = 0 := by linarith
      have hz1 : x 1 * x 1 = 0 := by linarith
      have hx0 : x 0 = 0 := mul_self_eq_zero.mp hz0
      have hx1 : x 1 = 0 := mul_self_eq_zero.mp hz1
      exact funext (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩)
  · rw [vecNormSq, vecDot_two, hq1_grad0, hq1_grad1]
    simp [xStar]
  · refine ⟨3, 1 / 4, by norm_num, by norm_num, ?_⟩
    intro x hq hdelta _
    rw [hq1_eval] at hq
    rw [vecNormSq, vecDot_two] at hdelta
    have hdelta' : x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 := by
      have : (x 0 - xStar 0) * (x 0 - xStar 0) + (x 1 - xStar 1) * (x 1 - xStar 1) =
          x 0 ^ 2 + x 1 ^ 2 := by simp [xStar]; ring
      linarith
    have hy0 : 0 ≤ x 1 := by
      have hsq0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
      have hsq1 : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
      have h0 : x 0 ^ 2 = x 0 * x 0 := by ring
      have h1 : x 1 ^ 2 = x 1 * x 1 := by ring
      linarith
    have hy1 : x 1 ≤ 1 / 4 := by linarith
    have hgnorm : vecNormSq (q1.grad x) = 1 := by
      rw [vecNormSq, vecDot_two, hq1_grad0, hq1_grad1]
      calc (2 * x 0) * (2 * x 0) + (2 * x 1 - 1) * (2 * x 1 - 1)
          = 4 * (x 0 ^ 2 + x 1 ^ 2 - x 1) + 1 := by ring
        _ = 1 := by rw [hq]; ring
    have hproj : projGradNormSqNum (f.grad x) (q1.grad x) = 4 * x 1 * (1 - x 1) := by
      rw [projGradNormSqNum, hgnorm, vecNormSq, vecDot_two, vecDot_two,
          hf_grad0, hf_grad1, hq1_grad0, hq1_grad1]
      ring
    have hdiff : 0 ≤ 4 * x 1 * (1 - x 1) - 3 * x 1 := by
      have hfac : 4 * x 1 * (1 - x 1) - 3 * x 1 = x 1 * (1 - 4 * x 1) := by ring
      rw [hfac]
      exact mul_nonneg hy0 (by linarith)
    have hsum : 0 ≤ 4 * x 1 * (1 - x 1) + 3 * x 1 := by linarith
    have hsq : 0 ≤ (4 * x 1 * (1 - x 1) - 3 * x 1) * (4 * x 1 * (1 - x 1) + 3 * x 1) :=
      mul_nonneg hdiff hsum
    have hlhs : (3 : ℝ) ^ (2 * 1) * (vecNormSq (q1.grad x)) ^ 2 *
        (f.eval x - f.eval xStar) ^ (2 * 1) = (3 * x 1) ^ 2 := by
      rw [hgnorm, hf_eval, hf_eval]
      simp [xStar]
      ring
    rw [hlhs, hproj]
    linarith [show (4 * x 1 * (1 - x 1)) ^ 2 - (3 * x 1) ^ 2 =
      (4 * x 1 * (1 - x 1) - 3 * x 1) * (4 * x 1 * (1 - x 1) + 3 * x 1) by ring]

end DriveCurated.Batch237.DB1003

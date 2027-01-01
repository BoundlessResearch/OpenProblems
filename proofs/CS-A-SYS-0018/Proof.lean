import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Boundless.Problems.Curated.SymmetricStorageAllocation
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
theorem reduce {n r : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hr : 1 ≤ r) (hn : r ≤ n) (low : r*T < n)
    (hx : Feasible T x) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ (∃ i, y i = 0) ∧ recovery r y = recovery r x ∧
      ((∀ i, 0 < x i) → ∑ i, y i < ∑ i, x i) := by
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ x ⟨⟨0,by omega⟩,mem_univ _⟩
  have mn (j) : x i ≤ x j := hi j (mem_univ _)
  have a : (n:ℝ)*x i ≤ ∑ j, x j := by
    simpa using sum_le_sum (s := univ) fun j _ => mn j
  have b : (r:ℝ)*(∑ j, x j) < n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 (by positivity)) low
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have d : 0 < 1 - r*x i := by
    apply pos_of_mul_pos_right _ np.le
    nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) r)]
  let y := fun j => (x j - x i)/(1 - r*x i)
  have eq (s : Finset (Fin n)) :
      ∑ j ∈ s, y j = ((∑ j ∈ s, x j) - s.card*x i)/(1 - r*x i) := by
    simp [y,div_eq_mul_inv,← sum_mul,sum_sub_distrib]
  have total : ∑ j, y j ≤ ∑ j, x j := by
    rw [eq,card_univ,Fintype.card_fin,div_le_iff₀ d]
    nlinarith [mul_le_mul_of_nonneg_right b.le (hx.1 i)]
  refine ⟨y,⟨fun j => div_nonneg (sub_nonneg.mpr (mn j)) d.le,total.trans hx.2⟩,
    ⟨i,by simp [y]⟩,?_,?_⟩
  · unfold recovery
    congr 3
    ext S
    simp only [mem_filter]
    by_cases e : S.card = r
    · rw [eq,e,le_div_iff₀ d]
      simp
    · simp [e]
  · intro h
    rw [eq,card_univ,Fintype.card_fin,div_lt_iff₀ d]
    nlinarith [mul_lt_mul_of_pos_right b (h i)]
end Storage

namespace Storage
open Matrix
theorem complement {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : ∀ i, ∑ j, A i j * x j = 1) :
    (A - Matrix.of (fun _ _ => (1:ℝ))).det = A.det * (1 - ∑ i, x i) := by
  let U := replicateCol Unit x
  let V := replicateRow Unit (fun _ : Fin k => (1:ℝ))
  have prod : A * U = Matrix.of (fun _ _ => (1:ℝ)) := by
    ext i j
    simpa [U,Matrix.mul_apply] using hx i
  have eq : A * (1 - U * V) = A - Matrix.of (fun _ _ => (1:ℝ)) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,prod]
    congr 1
    ext i j
    simp [V,Matrix.mul_apply]
  rw [← eq,Matrix.det_mul,Matrix.det_one_sub_mul_comm,Matrix.det_unique (1 - V * U)]
  simp [U,V,Matrix.mul_apply]
end Storage

namespace Storage
open Matrix
theorem massBound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : ∀ i, ∑ j, A i j * x j = 1)
    (M : ℝ) (ha : |A.det| ≤ M)
    (hb : |(A - Matrix.of (fun _ _ => (1:ℝ))).det| ≤ M) :
    |A.det| * (∑ i, x i) ≤ 2*M := by
  rw [complement A x hx,abs_mul] at hb
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (1 - ∑ i, x i)) (abs_nonneg A.det)
  linarith
end Storage

namespace Storage
open Finset
theorem prefixCut {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℝ) (g : J → ℝ) (c : I → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hc : ∀ i, 0 ≤ c i) (somePos : ∃ i, 0 < c i)
    (cut : ∀ j, ∑ i, c i * a i j ≤ 0) :
    ¬ ∀ i, 0 < c i → 0 < ∑ j, a i j * g j := by
  intro wins
  have pos : 0 < ∑ i, c i * (∑ j, a i j * g j) := by
    apply sum_pos'
    · intro i _
      rcases (hc i).eq_or_lt with h|h
      · simp [← h]
      exact (mul_pos h (wins i h)).le
    · obtain ⟨i,h⟩ := somePos
      exact ⟨i,mem_univ _,mul_pos h (wins i h)⟩
  simp_rw [mul_sum,← mul_assoc] at pos
  rw [sum_comm] at pos
  simp_rw [← sum_mul] at pos
  exact pos.not_ge (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (cut j) (hg j))

theorem expansion {n : ℕ} (g : Fin n → ℝ) (s : Finset (Fin n)) (q : ℝ) :
    (∑ i ∈ s, ∑ j : Fin n, if i ≤ j then g j else 0) -
    q * (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then g j else 0) =
    ∑ j, (((s.filter fun i => i ≤ j).card : ℝ) -
      q * ((univ.filter fun i => i ≤ j).card : ℝ)) * g j := by
  rw [sum_comm,sum_comm (s := univ) (t := univ),mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul]
  ring
end Storage

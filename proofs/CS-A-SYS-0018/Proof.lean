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

namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
open Classical in
noncomputable def hits {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (a : ℝ) :=
  (univ.filter fun S : Finset (Fin n) => S.card = r ∧ a ≤ ∑ i ∈ S, x i).card

open Classical in
noncomputable def above {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (q : ℝ) :=
  (univ.filter fun S : Finset (Fin n) =>
    S.card = r ∧ q * (∑ i, x i) < ∑ i ∈ S, x i).card

theorem thresholdReduction {n r : ℕ}
    (envelope : ∀ j : ℕ, 1 ≤ j → j ≤ n.choose r →
      ∃ (q : ℝ) (z : Fin n → ℝ), 0 ≤ q ∧ Feasible 1 z ∧ Symmetric z ∧
        j ≤ hits r z q ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → above r x q < j)
    {T : ℝ} (ht : 0 ≤ T) (x : Fin n → ℝ) (hx : Feasible T x) :
    ∃ y : Fin n → ℝ, Feasible T y ∧ Symmetric y ∧ recovery r x ≤ recovery r y := by
  classical
  have mono (y : Fin n → ℝ) (h : hits r x 1 ≤ hits r y 1) :
      recovery r x ≤ recovery r y := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  by_cases h : hits r x 1 = 0
  · exact ⟨fun _ => 0,⟨fun _ => le_rfl,by simpa⟩,⟨0,fun _ => Or.inl rfl⟩,
      mono _ (h ▸ Nat.zero_le _)⟩
  obtain ⟨q,z,hq,hz,⟨c,hc⟩,hj,upper⟩ :=
    envelope (hits r x 1) (by omega) (by
      have sub : (univ.filter fun S : Finset (Fin n) => S.card = r ∧ 1 ≤ ∑ i ∈ S, x i) ⊆
          powersetCard r (univ : Finset (Fin n)) := by
        intro S hS
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hS).2.1⟩
      simpa [hits,card_powersetCard] using card_le_card sub)
  have tq : 1 ≤ T*q := by
    by_contra! bad
    have lt : q * (∑ i, x i) < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hq]
    apply (upper x hx.1).not_ge
    apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    exact ⟨hS.1,hS.2.1,lt.trans_le hS.2.2⟩
  refine ⟨fun i => T*z i,⟨fun i => mul_nonneg ht (hz.1 i),?_⟩,⟨T*c,?_⟩,mono _ (hj.trans ?_)⟩
  · rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left hz.2 ht
  · intro i
    rcases hc i with e|e <;> simp [e]
  · apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    refine ⟨hS.1,hS.2.1,?_⟩
    rw [← mul_sum]
    exact tq.trans (mul_le_mul_of_nonneg_left hS.2.2 ht)
end Storage

namespace Storage
open Finset Boundless.Problems.Curated.SymmetricStorageAllocation
theorem fourteen (cut : ∀ x : Fin 14 → ℝ, (∀ i, 0 ≤ x i) → above 5 x (4/11) < 1317)
    (x : Fin 14 → ℝ) (hx : Feasible (8/3) x) : recovery 5 x ≤ 94/143 := by
  classical
  have le : hits 5 x 1 ≤ above 5 x (4/11) := by
    apply card_le_card
    intro S hS
    simp only [mem_filter] at hS ⊢
    exact ⟨hS.1,hS.2.1,by linarith [hS.2.2,hx.2]⟩
  have b : hits 5 x 1 ≤ 1316 := Nat.lt_succ_iff.mp (le.trans_lt (cut x hx.1))
  have c : (hits 5 x 1 : ℝ) ≤ 1316 := by exact_mod_cast b
  change (hits 5 x 1 : ℝ) / (Nat.choose 14 5 : ℝ) ≤ _
  rw [show Nat.choose 14 5 = 2002 by decide]
  linarith
end Storage

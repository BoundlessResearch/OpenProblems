import Boundless.Problems.Curated.SevenModularHadamard
import Mathlib


namespace SMH

section GenSection

open Matrix

def IsMH {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℤ) (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, (H * Hᵀ) i j ≡ (if i = j then n else 0) [ZMOD 7]

theorem IsMH.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℤ} {H : Matrix ι ι ℤ} (h : IsMH n H) (e : ι ≃ κ) :
    IsMH n (Matrix.reindex e e H) := by
  refine ⟨fun i j => h.1 _ _, fun i j => ?_⟩
  have key : (Matrix.reindex e e H * (Matrix.reindex e e H)ᵀ) i j
      = (H * Hᵀ) (e.symm i) (e.symm j) := by
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply]
    exact Equiv.sum_comp e.symm (fun l => H (e.symm i) l * H (e.symm j) l)
  rw [key]
  have h2 := h.2 (e.symm i) (e.symm j)
  simpa [e.symm.injective.eq_iff] using h2

def H2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

def kron2 {ι : Type*} (H : Matrix ι ι ℤ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℤ :=
  Matrix.of fun p q => H2 p.1 q.1 * H p.2 q.2

theorem IsMH.kron {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℤ} {H : Matrix ι ι ℤ}
    (h : IsMH n H) : IsMH (2 * n) (kron2 H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩
    simp only [kron2, Matrix.of_apply]
    rcases h.1 i j with h1 | h1 <;> fin_cases a <;> fin_cases b <;> simp [H2, h1]
  · rintro ⟨a, i⟩ ⟨b, j⟩
    have key : (kron2 H * (kron2 H)ᵀ) (a, i) (b, j)
        = (∑ c, H2 a c * H2 b c) * (H * Hᵀ) i j := by
      simp only [kron2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => by ring
    rw [key]
    have h2 := h.2 i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true] at h2
      fin_cases a <;> fin_cases b <;> simp [H2, Fin.sum_univ_two] <;>
        exact (h2.mul_left 2)
    · simp only [hij, ite_false] at h2
      have h3 : (∑ c, H2 a c * H2 b c) * (H * Hᵀ) i j ≡ (∑ c, H2 a c * H2 b c) * 0 [ZMOD 7] :=
        h2.mul_left _
      simp only [mul_zero] at h3
      have hne : ¬ ((a, i) = (b, j)) := fun hh => hij (Prod.mk.inj hh).2
      simpa [hne] using h3

/-- inner sum over the blow-up coordinate -/
theorem inner_sum (m : ℕ) (x y : Fin m) (a b c d : ℤ) :
    ∑ z : Fin m, (if x = z then a else b) * (if y = z then c else d)
      = (if x = y then (a - b) * (c - d) else 0) + ((a - b) * d + b * (c - d) + (m : ℤ) * (b * d)) := by
  have hz : ∀ z : Fin m, (if x = z then a else b) * (if y = z then c else d)
      = (if x = z then (a - b) * (if y = z then (c - d) else 0) else 0)
        + (if x = z then (a - b) * d else 0) + (if y = z then b * (c - d) else 0) + b * d := by
    intro z
    by_cases h1 : x = z <;> by_cases h2 : y = z <;> simp [h1, h2] <;> ring
  simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · simp [hxy, Ne.symm hxy]

def blk (r m s : ℕ) (M N : Matrix (Fin r) (Fin r) ℤ) (U : Matrix (Fin r) (Fin s) ℤ)
    (V : Matrix (Fin s) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ) :
    Matrix ((Fin r × Fin m) ⊕ Fin s) ((Fin r × Fin m) ⊕ Fin s) ℤ :=
  Matrix.of fun p q => match p, q with
  | Sum.inl (i, x), Sum.inl (j, y) => if x = y then M i j else N i j
  | Sum.inl (i, _), Sum.inr b => U i b
  | Sum.inr a, Sum.inl (j, _) => V a j
  | Sum.inr a, Sum.inr b => W a b

theorem zmod_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD 7]) : (a : ZMod 7) = b :=
  (ZMod.intCast_eq_intCast_iff a b 7).mpr h

theorem modEq_of_zmod {a b : ℤ} (h : (a : ZMod 7) = b) : a ≡ b [ZMOD 7] :=
  (ZMod.intCast_eq_intCast_iff a b 7).mp h

theorem blk_isMH (r m s : ℕ) (c : ℤ) (hm : (m : ℤ) ≡ c [ZMOD 7])
    (M N : Matrix (Fin r) (Fin r) ℤ) (U : Matrix (Fin r) (Fin s) ℤ)
    (V : Matrix (Fin s) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ)
    (hM : ∀ i j, M i j = 1 ∨ M i j = -1) (hN : ∀ i j, N i j = 1 ∨ N i j = -1)
    (hU : ∀ i j, U i j = 1 ∨ U i j = -1) (hV : ∀ i j, V i j = 1 ∨ V i j = -1)
    (hW : ∀ i j, W i j = 1 ∨ W i j = -1)
    (h1 : ∀ i j, ∑ l, (M i l - N i l) * (M j l - N j l)
      ≡ (if i = j then r * c + s else 0) [ZMOD 7])
    (h2 : ∀ i j, ∑ l, ((M i l - N i l) * N j l + N i l * (M j l - N j l))
      + c * ∑ l, N i l * N j l + ∑ b, U i b * U j b ≡ 0 [ZMOD 7])
    (h3 : ∀ i a, ∑ l, (M i l - N i l) * V a l + c * ∑ l, N i l * V a l
      + ∑ b, U i b * W a b ≡ 0 [ZMOD 7])
    (h4 : ∀ a b, c * ∑ l, V a l * V b l + ∑ e, W a e * W b e
      ≡ (if a = b then r * c + s else 0) [ZMOD 7]) :
    IsMH ((r * m + s : ℕ) : ℤ) (blk r m s M N U V W) := by
  have hmz : ((m : ℕ) : ZMod 7) = (c : ZMod 7) := by
    have := zmod_of_modEq hm
    push_cast at this
    exact this
  refine ⟨?_, ?_⟩
  · rintro (⟨i, x⟩ | a) (⟨j, y⟩ | b)
    · simp only [blk, Matrix.of_apply]
      split_ifs
      · exact hM i j
      · exact hN i j
    · exact hU i b
    · exact hV a j
    · exact hW a b
  · rintro (⟨i, x⟩ | a) (⟨j, y⟩ | b)
    · have key : (blk r m s M N U V W * (blk r m s M N U V W)ᵀ) (Sum.inl (i, x)) (Sum.inl (j, y))
          = (if x = y then ∑ l, (M i l - N i l) * (M j l - N j l) else 0)
            + (∑ l, ((M i l - N i l) * N j l + N i l * (M j l - N j l))
              + (m : ℤ) * ∑ l, N i l * N j l + ∑ b, U i b * U j b) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, blk, Matrix.of_apply, inner_sum]
        by_cases hxy : x = y
        · simp only [hxy, ite_true, Finset.sum_add_distrib, Finset.mul_sum]
          ring
        · simp only [hxy, ite_false, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_const_zero]
          ring
      rw [key]
      have e2 := zmod_of_modEq (h2 i j)
      push_cast at e2
      by_cases hxy : x = y
      · by_cases hij : i = j
        · subst hxy; subst hij
          have e1 := zmod_of_modEq (h1 i i)
          simp only [ite_true] at e1 ⊢
          apply modEq_of_zmod
          push_cast at e1 ⊢
          rw [hmz]
          linear_combination e1 + e2
        · subst hxy
          have e1 := zmod_of_modEq (h1 i j)
          have hne : ¬ (Sum.inl (i, x) : (Fin r × Fin m) ⊕ Fin s) = Sum.inl (j, x) := by
            simp [hij]
          simp only [hij, ite_true, ite_false, hne] at e1 ⊢
          apply modEq_of_zmod
          push_cast at e1 ⊢
          rw [hmz]
          linear_combination e1 + e2
      · have hne : ¬ (Sum.inl (i, x) : (Fin r × Fin m) ⊕ Fin s) = Sum.inl (j, y) := by
          simp [hxy]
        simp only [hxy, ite_false, hne]
        apply modEq_of_zmod
        push_cast
        rw [hmz]
        linear_combination e2
    · have key : (blk r m s M N U V W * (blk r m s M N U V W)ᵀ) (Sum.inl (i, x)) (Sum.inr b)
          = ∑ l, (M i l - N i l) * V b l + (m : ℤ) * ∑ l, N i l * V b l
            + ∑ e, U i e * W b e := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, blk, Matrix.of_apply]
        have : ∀ l, ∑ z : Fin m, (if x = z then M i l else N i l) * V b l
            = (M i l - N i l) * V b l + (m : ℤ) * (N i l * V b l) := by
          intro l
          have hz : ∀ z : Fin m, (if x = z then M i l else N i l) * V b l
              = (if x = z then (M i l - N i l) * V b l else 0) + N i l * V b l := by
            intro z; split_ifs <;> ring
          simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [this, Finset.sum_add_distrib, Finset.mul_sum]
      rw [key]
      have e3 := zmod_of_modEq (h3 i b)
      have hne : ¬ (Sum.inl (i, x) : (Fin r × Fin m) ⊕ Fin s) = Sum.inr b := by simp
      simp only [hne, ite_false]
      apply modEq_of_zmod
      push_cast at e3 ⊢
      rw [hmz]
      linear_combination e3
    · have key : (blk r m s M N U V W * (blk r m s M N U V W)ᵀ) (Sum.inr a) (Sum.inl (j, y))
          = ∑ l, (M j l - N j l) * V a l + (m : ℤ) * ∑ l, N j l * V a l
            + ∑ e, U j e * W a e := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, blk, Matrix.of_apply]
        have : ∀ l, ∑ z : Fin m, V a l * (if y = z then M j l else N j l)
            = (M j l - N j l) * V a l + (m : ℤ) * (N j l * V a l) := by
          intro l
          have hz : ∀ z : Fin m, V a l * (if y = z then M j l else N j l)
              = (if y = z then (M j l - N j l) * V a l else 0) + N j l * V a l := by
            intro z; split_ifs <;> ring
          simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [this, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
      rw [key]
      have e3 := zmod_of_modEq (h3 j a)
      have hne : ¬ (Sum.inr a : (Fin r × Fin m) ⊕ Fin s) = Sum.inl (j, y) := by simp
      simp only [hne, ite_false]
      apply modEq_of_zmod
      push_cast at e3 ⊢
      rw [hmz]
      linear_combination e3
    · have key : (blk r m s M N U V W * (blk r m s M N U V W)ᵀ) (Sum.inr a) (Sum.inr b)
          = (m : ℤ) * ∑ l, V a l * V b l + ∑ e, W a e * W b e := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, blk, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      rw [key]
      have e4 := zmod_of_modEq (h4 a b)
      by_cases hab : a = b
      · subst hab
        simp only [ite_true] at e4 ⊢
        apply modEq_of_zmod
        push_cast at e4 ⊢
        rw [hmz]
        linear_combination e4
      · have hne : ¬ (Sum.inr a : (Fin r × Fin m) ⊕ Fin s) = Sum.inr b := by simp [hab]
        simp only [hab, hne, ite_false] at e4 ⊢
        apply modEq_of_zmod
        push_cast at e4 ⊢
        rw [hmz]
        linear_combination e4

end GenSection

def Mc0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, -1, 1, 1, -1; 1, 1, -1, 1, -1, -1, -1, -1; -1, 1, 1, -1, -1, 1, 1, -1; -1, -1, 1, 1, -1, 1, -1, -1; 1, 1, 1, 1, 1, 1, -1, -1; 1, -1, -1, -1, -1, 1, 1, -1; -1, 1, 1, 1, 1, -1, 1, -1; 1, 1, 1, -1, 1, 1, 1, 1]

theorem sqMc0 : ∀ i j, Mc0 i j * Mc0 i j = 1 := by
  decide +kernel

theorem pmMc0 : ∀ i j, Mc0 i j = 1 ∨ Mc0 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc0 i j)

def Nc0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 1, 1, 1, -1, 1, 1, -1; 1, -1, -1, 1, -1, -1, -1, -1; -1, 1, -1, -1, -1, 1, 1, -1; -1, -1, 1, -1, -1, 1, -1, -1; 1, 1, 1, 1, -1, 1, -1, -1; 1, -1, -1, -1, -1, -1, 1, -1; -1, 1, 1, 1, 1, -1, -1, -1; 1, 1, 1, -1, 1, 1, 1, -1]

theorem sqNc0 : ∀ i j, Nc0 i j * Nc0 i j = 1 := by
  decide +kernel

theorem pmNc0 : ∀ i j, Nc0 i j = 1 ∨ Nc0 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc0 i j)

def Uc0 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![1, -1, -1, 1; -1, 1, 1, -1; -1, 1, -1, 1; 1, 1, -1, -1; 1, 1, 1, 1; -1, 1, 1, -1; 1, -1, 1, -1; 1, 1, -1, -1]

theorem sqUc0 : ∀ i j, Uc0 i j * Uc0 i j = 1 := by
  decide +kernel

theorem pmUc0 : ∀ i j, Uc0 i j = 1 ∨ Uc0 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc0 i j)

def Vc0 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![1, -1, -1, 1, -1, -1, 1, 1; 1, -1, 1, -1, -1, -1, -1, -1; 1, -1, -1, -1, 1, -1, 1, -1; -1, 1, -1, -1, -1, 1, 1, -1]

theorem sqVc0 : ∀ i j, Vc0 i j * Vc0 i j = 1 := by
  decide +kernel

theorem pmVc0 : ∀ i j, Vc0 i j = 1 ∨ Vc0 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc0 i j)

def Wc0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 1, 1; 1, 1, 1, -1; -1, 1, -1, -1; 1, 1, -1, 1]

theorem sqWc0 : ∀ i j, Wc0 i j * Wc0 i j = 1 := by
  decide +kernel

theorem pmWc0 : ∀ i j, Wc0 i j = 1 ∨ Wc0 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc0 i j)

theorem h1c0 : ∀ i j, ∑ l, (Mc0 i l - Nc0 i l) * (Mc0 j l - Nc0 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (0 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c0 : ∀ i j, ∑ l, ((Mc0 i l - Nc0 i l) * Nc0 j l + Nc0 i l * (Mc0 j l - Nc0 j l))
    + (0 : ℤ) * ∑ l, Nc0 i l * Nc0 j l + ∑ b, Uc0 i b * Uc0 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c0 : ∀ i a, ∑ l, (Mc0 i l - Nc0 i l) * Vc0 a l + (0 : ℤ) * ∑ l, Nc0 i l * Vc0 a l
    + ∑ b, Uc0 i b * Wc0 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c0 : ∀ a b, (0 : ℤ) * ∑ l, Vc0 a l * Vc0 b l + ∑ e, Wc0 a e * Wc0 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (0 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc0 (m : ℕ) (hm : (m : ℤ) ≡ 0 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc0 Nc0 Uc0 Vc0 Wc0) :=
  blk_isMH 8 m 4 0 hm Mc0 Nc0 Uc0 Vc0 Wc0 pmMc0 pmNc0 pmUc0 pmVc0 pmWc0
    h1c0 h2c0 h3c0 h4c0

def Mc1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, -1, 1, -1, -1, -1; 1, -1, -1, 1, 1, 1, -1, 1; 1, -1, -1, -1, 1, 1, -1, -1; -1, 1, -1, -1, -1, 1, -1, -1; -1, -1, 1, -1, 1, 1, 1, -1; -1, 1, 1, 1, 1, 1, -1, 1; -1, 1, -1, 1, 1, -1, -1, -1; -1, -1, 1, 1, -1, 1, -1, -1]

theorem sqMc1 : ∀ i j, Mc1 i j * Mc1 i j = 1 := by
  decide +kernel

theorem pmMc1 : ∀ i j, Mc1 i j = 1 ∨ Mc1 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc1 i j)

def Nc1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, 1, -1, -1, -1; -1, -1, 1, -1, 1, 1, -1, 1; -1, 1, -1, 1, 1, 1, -1, -1; -1, -1, 1, 1, -1, 1, -1, -1; -1, -1, 1, -1, -1, -1, -1, -1; -1, 1, 1, 1, -1, 1, 1, -1; -1, 1, -1, 1, -1, 1, -1, 1; -1, -1, 1, 1, -1, -1, 1, 1]

theorem sqNc1 : ∀ i j, Nc1 i j * Nc1 i j = 1 := by
  decide +kernel

theorem pmNc1 : ∀ i j, Nc1 i j = 1 ∨ Nc1 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc1 i j)

def Uc1 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![1, 1, -1, 1; 1, 1, -1, -1; -1, -1, 1, 1; 1, -1, -1, -1; -1, 1, -1, -1; -1, -1, -1, 1; -1, 1, 1, -1; 1, 1, 1, 1]

theorem sqUc1 : ∀ i j, Uc1 i j * Uc1 i j = 1 := by
  decide +kernel

theorem pmUc1 : ∀ i j, Uc1 i j = 1 ∨ Uc1 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc1 i j)

def Vc1 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![-1, -1, -1, 1, 1, -1, 1, -1; -1, -1, 1, -1, 1, -1, -1, 1; 1, -1, 1, 1, -1, -1, -1, -1; -1, -1, -1, -1, -1, -1, -1, 1]

theorem sqVc1 : ∀ i j, Vc1 i j * Vc1 i j = 1 := by
  decide +kernel

theorem pmVc1 : ∀ i j, Vc1 i j = 1 ∨ Vc1 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc1 i j)

def Wc1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, -1, 1; 1, -1, 1, -1; -1, -1, -1, -1; -1, 1, -1, 1]

theorem sqWc1 : ∀ i j, Wc1 i j * Wc1 i j = 1 := by
  decide +kernel

theorem pmWc1 : ∀ i j, Wc1 i j = 1 ∨ Wc1 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc1 i j)

theorem h1c1 : ∀ i j, ∑ l, (Mc1 i l - Nc1 i l) * (Mc1 j l - Nc1 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (1 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c1 : ∀ i j, ∑ l, ((Mc1 i l - Nc1 i l) * Nc1 j l + Nc1 i l * (Mc1 j l - Nc1 j l))
    + (1 : ℤ) * ∑ l, Nc1 i l * Nc1 j l + ∑ b, Uc1 i b * Uc1 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c1 : ∀ i a, ∑ l, (Mc1 i l - Nc1 i l) * Vc1 a l + (1 : ℤ) * ∑ l, Nc1 i l * Vc1 a l
    + ∑ b, Uc1 i b * Wc1 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c1 : ∀ a b, (1 : ℤ) * ∑ l, Vc1 a l * Vc1 b l + ∑ e, Wc1 a e * Wc1 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (1 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc1 (m : ℕ) (hm : (m : ℤ) ≡ 1 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc1 Nc1 Uc1 Vc1 Wc1) :=
  blk_isMH 8 m 4 1 hm Mc1 Nc1 Uc1 Vc1 Wc1 pmMc1 pmNc1 pmUc1 pmVc1 pmWc1
    h1c1 h2c1 h3c1 h4c1

def Mc2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, -1, -1; 1, 1, -1, -1, -1, 1, 1, 1; 1, -1, -1, 1, 1, -1, 1, 1; 1, -1, 1, 1, -1, 1, 1, -1; 1, -1, 1, -1, 1, 1, -1, 1; 1, 1, -1, -1, 1, -1, -1, -1; -1, 1, 1, 1, -1, -1, -1, 1; 1, 1, 1, -1, -1, -1, 1, -1]

theorem sqMc2 : ∀ i j, Mc2 i j * Mc2 i j = 1 := by
  decide +kernel

theorem pmMc2 : ∀ i j, Mc2 i j = 1 ∨ Mc2 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc2 i j)

def Nc2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, -1, 1, -1, -1; -1, -1, -1, 1, 1, -1, 1, 1; -1, -1, 1, 1, 1, 1, -1, -1; -1, 1, 1, -1, 1, 1, 1, 1; -1, 1, 1, 1, -1, 1, 1, 1; 1, -1, 1, -1, 1, 1, 1, 1; -1, 1, -1, 1, 1, 1, 1, -1; 1, 1, -1, 1, -1, 1, -1, 1]

theorem sqNc2 : ∀ i j, Nc2 i j * Nc2 i j = 1 := by
  decide +kernel

theorem pmNc2 : ∀ i j, Nc2 i j = 1 ∨ Nc2 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc2 i j)

def Uc2 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, 1, 1; -1, 1, 1, -1; 1, 1, -1, -1; -1, -1, 1, 1; 1, -1, 1, -1; 1, -1, 1, -1; -1, 1, 1, -1]

theorem sqUc2 : ∀ i j, Uc2 i j * Uc2 i j = 1 := by
  decide +kernel

theorem pmUc2 : ∀ i j, Uc2 i j = 1 ∨ Uc2 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc2 i j)

def Vc2 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![1, -1, -1, 1, -1, 1, -1, 1; -1, -1, -1, -1, -1, 1, 1, -1; 1, -1, 1, 1, -1, -1, 1, -1; -1, -1, 1, -1, -1, -1, -1, 1]

theorem sqVc2 : ∀ i j, Vc2 i j * Vc2 i j = 1 := by
  decide +kernel

theorem pmVc2 : ∀ i j, Vc2 i j = 1 ∨ Vc2 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc2 i j)

def Wc2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, -1, -1; -1, -1, 1, -1; 1, -1, 1, 1; 1, 1, 1, -1]

theorem sqWc2 : ∀ i j, Wc2 i j * Wc2 i j = 1 := by
  decide +kernel

theorem pmWc2 : ∀ i j, Wc2 i j = 1 ∨ Wc2 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc2 i j)

theorem h1c2 : ∀ i j, ∑ l, (Mc2 i l - Nc2 i l) * (Mc2 j l - Nc2 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (2 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c2 : ∀ i j, ∑ l, ((Mc2 i l - Nc2 i l) * Nc2 j l + Nc2 i l * (Mc2 j l - Nc2 j l))
    + (2 : ℤ) * ∑ l, Nc2 i l * Nc2 j l + ∑ b, Uc2 i b * Uc2 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c2 : ∀ i a, ∑ l, (Mc2 i l - Nc2 i l) * Vc2 a l + (2 : ℤ) * ∑ l, Nc2 i l * Vc2 a l
    + ∑ b, Uc2 i b * Wc2 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c2 : ∀ a b, (2 : ℤ) * ∑ l, Vc2 a l * Vc2 b l + ∑ e, Wc2 a e * Wc2 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (2 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc2 (m : ℕ) (hm : (m : ℤ) ≡ 2 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc2 Nc2 Uc2 Vc2 Wc2) :=
  blk_isMH 8 m 4 2 hm Mc2 Nc2 Uc2 Vc2 Wc2 pmMc2 pmNc2 pmUc2 pmVc2 pmWc2
    h1c2 h2c2 h3c2 h4c2

def Mc3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -1, 1, -1, 1, -1, 1; 1, 1, -1, 1, -1, -1, -1, -1; -1, -1, -1, 1, -1, 1, -1, 1; 1, 1, 1, -1, -1, -1, -1, -1; -1, -1, -1, 1, 1, -1, 1, -1; -1, -1, -1, 1, 1, -1, 1, -1; 1, 1, -1, 1, -1, 1, -1, 1; 1, 1, -1, 1, 1, -1, 1, -1]

theorem sqMc3 : ∀ i j, Mc3 i j * Mc3 i j = 1 := by
  decide +kernel

theorem pmMc3 : ∀ i j, Mc3 i j = 1 ∨ Mc3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc3 i j)

def Nc3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -1, 1, -1, 1, -1, 1; 1, 1, -1, 1, -1, -1, -1, -1; -1, -1, -1, 1, -1, 1, -1, 1; 1, 1, 1, -1, -1, -1, -1, -1; -1, -1, -1, 1, 1, -1, 1, -1; -1, -1, -1, 1, 1, -1, 1, -1; 1, 1, -1, 1, -1, 1, -1, 1; 1, 1, -1, 1, 1, -1, 1, -1]

theorem sqNc3 : ∀ i j, Nc3 i j * Nc3 i j = 1 := by
  decide +kernel

theorem pmNc3 : ∀ i j, Nc3 i j = 1 ∨ Nc3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc3 i j)

def Uc3 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![-1, 1, 1, -1; -1, 1, -1, -1; -1, -1, 1, -1; 1, 1, -1, -1; -1, -1, -1, 1; -1, -1, -1, 1; -1, 1, 1, -1; -1, 1, -1, 1]

theorem sqUc3 : ∀ i j, Uc3 i j * Uc3 i j = 1 := by
  decide +kernel

theorem pmUc3 : ∀ i j, Uc3 i j = 1 ∨ Uc3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc3 i j)

def Vc3 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![1, 1, -1, 1, 1, -1, 1, -1; 1, 1, -1, 1, 1, -1, 1, -1; 1, 1, -1, 1, 1, -1, 1, -1; 1, 1, -1, 1, 1, -1, 1, -1]

theorem sqVc3 : ∀ i j, Vc3 i j * Vc3 i j = 1 := by
  decide +kernel

theorem pmVc3 : ∀ i j, Vc3 i j = 1 ∨ Vc3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc3 i j)

def Wc3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, -1, 1; -1, 1, -1, 1; -1, 1, -1, 1; -1, 1, -1, 1]

theorem sqWc3 : ∀ i j, Wc3 i j * Wc3 i j = 1 := by
  decide +kernel

theorem pmWc3 : ∀ i j, Wc3 i j = 1 ∨ Wc3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc3 i j)

theorem h1c3 : ∀ i j, ∑ l, (Mc3 i l - Nc3 i l) * (Mc3 j l - Nc3 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (3 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c3 : ∀ i j, ∑ l, ((Mc3 i l - Nc3 i l) * Nc3 j l + Nc3 i l * (Mc3 j l - Nc3 j l))
    + (3 : ℤ) * ∑ l, Nc3 i l * Nc3 j l + ∑ b, Uc3 i b * Uc3 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c3 : ∀ i a, ∑ l, (Mc3 i l - Nc3 i l) * Vc3 a l + (3 : ℤ) * ∑ l, Nc3 i l * Vc3 a l
    + ∑ b, Uc3 i b * Wc3 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c3 : ∀ a b, (3 : ℤ) * ∑ l, Vc3 a l * Vc3 b l + ∑ e, Wc3 a e * Wc3 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (3 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc3 (m : ℕ) (hm : (m : ℤ) ≡ 3 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc3 Nc3 Uc3 Vc3 Wc3) :=
  blk_isMH 8 m 4 3 hm Mc3 Nc3 Uc3 Vc3 Wc3 pmMc3 pmNc3 pmUc3 pmVc3 pmWc3
    h1c3 h2c3 h3c3 h4c3

def Mc4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -1, -1, 1, 1, 1, 1; 1, -1, -1, 1, 1, -1, -1, 1; 1, 1, 1, 1, 1, 1, -1, -1; -1, 1, 1, -1, 1, -1, -1, 1; -1, -1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, 1, -1, 1, -1; 1, 1, 1, 1, -1, -1, 1, 1; 1, -1, 1, -1, 1, -1, 1, -1]

theorem sqMc4 : ∀ i j, Mc4 i j * Mc4 i j = 1 := by
  decide +kernel

theorem pmMc4 : ∀ i j, Mc4 i j = 1 ∨ Mc4 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc4 i j)

def Nc4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, 1, 1, 1, 1; -1, 1, -1, 1, 1, -1, -1, 1; 1, 1, -1, -1, 1, 1, -1, -1; -1, 1, -1, 1, 1, -1, -1, 1; -1, -1, 1, 1, -1, -1, 1, 1; -1, 1, -1, 1, -1, 1, 1, -1; 1, 1, 1, 1, -1, -1, -1, -1; 1, -1, 1, -1, 1, -1, -1, 1]

theorem sqNc4 : ∀ i j, Nc4 i j * Nc4 i j = 1 := by
  decide +kernel

theorem pmNc4 : ∀ i j, Nc4 i j = 1 ∨ Nc4 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc4 i j)

def Uc4 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![-1, -1, -1, 1; -1, -1, 1, -1; -1, 1, 1, 1; -1, -1, 1, -1; 1, -1, -1, -1; -1, 1, -1, -1; 1, 1, 1, -1; 1, -1, 1, 1]

theorem sqUc4 : ∀ i j, Uc4 i j * Uc4 i j = 1 := by
  decide +kernel

theorem pmUc4 : ∀ i j, Uc4 i j = 1 ∨ Uc4 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc4 i j)

def Vc4 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![1, 1, 1, 1, -1, -1, -1, -1; -1, -1, 1, 1, -1, -1, 1, 1; 1, -1, 1, -1, -1, 1, 1, -1; -1, 1, -1, 1, -1, 1, 1, -1]

theorem sqVc4 : ∀ i j, Vc4 i j * Vc4 i j = 1 := by
  decide +kernel

theorem pmVc4 : ∀ i j, Vc4 i j = 1 ∨ Vc4 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc4 i j)

def Wc4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, -1, -1; -1, -1, -1, 1; -1, 1, -1, -1; -1, -1, 1, -1]

theorem sqWc4 : ∀ i j, Wc4 i j * Wc4 i j = 1 := by
  decide +kernel

theorem pmWc4 : ∀ i j, Wc4 i j = 1 ∨ Wc4 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc4 i j)

theorem h1c4 : ∀ i j, ∑ l, (Mc4 i l - Nc4 i l) * (Mc4 j l - Nc4 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (4 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c4 : ∀ i j, ∑ l, ((Mc4 i l - Nc4 i l) * Nc4 j l + Nc4 i l * (Mc4 j l - Nc4 j l))
    + (4 : ℤ) * ∑ l, Nc4 i l * Nc4 j l + ∑ b, Uc4 i b * Uc4 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c4 : ∀ i a, ∑ l, (Mc4 i l - Nc4 i l) * Vc4 a l + (4 : ℤ) * ∑ l, Nc4 i l * Vc4 a l
    + ∑ b, Uc4 i b * Wc4 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c4 : ∀ a b, (4 : ℤ) * ∑ l, Vc4 a l * Vc4 b l + ∑ e, Wc4 a e * Wc4 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (4 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc4 (m : ℕ) (hm : (m : ℤ) ≡ 4 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc4 Nc4 Uc4 Vc4 Wc4) :=
  blk_isMH 8 m 4 4 hm Mc4 Nc4 Uc4 Vc4 Wc4 pmMc4 pmNc4 pmUc4 pmVc4 pmWc4
    h1c4 h2c4 h3c4 h4c4

def Mc5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; 1, 1, -1, -1, 1, 1, -1, -1; 1, -1, 1, -1, -1, 1, -1, 1; 1, -1, -1, 1, 1, -1, -1, 1; 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, -1, -1, 1, 1, -1, -1; -1, 1, -1, 1, 1, -1, 1, -1; 1, -1, -1, 1, 1, -1, -1, 1]

theorem sqMc5 : ∀ i j, Mc5 i j * Mc5 i j = 1 := by
  decide +kernel

theorem pmMc5 : ∀ i j, Mc5 i j = 1 ∨ Mc5 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMc5 i j)

def Nc5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, -1, -1, 1, 1, 1, 1; -1, -1, 1, 1, 1, 1, -1, -1; -1, 1, -1, 1, -1, 1, -1, 1; -1, 1, 1, -1, 1, -1, -1, 1; 1, 1, 1, 1, -1, -1, -1, -1; 1, 1, -1, -1, -1, -1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 1, -1, -1, 1, -1, 1, 1, -1]

theorem sqNc5 : ∀ i j, Nc5 i j * Nc5 i j = 1 := by
  decide +kernel

theorem pmNc5 : ∀ i j, Nc5 i j = 1 ∨ Nc5 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNc5 i j)

def Uc5 : Matrix (Fin 8) (Fin 4) ℤ :=
  !![1, 1, 1, -1; 1, -1, -1, -1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1; -1, 1, 1, 1; -1, 1, -1, -1; 1, 1, -1, 1]

theorem sqUc5 : ∀ i j, Uc5 i j * Uc5 i j = 1 := by
  decide +kernel

theorem pmUc5 : ∀ i j, Uc5 i j = 1 ∨ Uc5 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUc5 i j)

def Vc5 : Matrix (Fin 4) (Fin 8) ℤ :=
  !![-1, -1, 1, 1, 1, 1, -1, -1; 1, -1, 1, -1, 1, -1, 1, -1; 1, -1, -1, 1, -1, 1, 1, -1; -1, -1, -1, -1, 1, 1, 1, 1]

theorem sqVc5 : ∀ i j, Vc5 i j * Vc5 i j = 1 := by
  decide +kernel

theorem pmVc5 : ∀ i j, Vc5 i j = 1 ∨ Vc5 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVc5 i j)

def Wc5 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 1, 1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1]

theorem sqWc5 : ∀ i j, Wc5 i j * Wc5 i j = 1 := by
  decide +kernel

theorem pmWc5 : ∀ i j, Wc5 i j = 1 ∨ Wc5 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWc5 i j)

theorem h1c5 : ∀ i j, ∑ l, (Mc5 i l - Nc5 i l) * (Mc5 j l - Nc5 j l)
    ≡ (if i = j then ((8 : ℕ) : ℤ) * (5 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2c5 : ∀ i j, ∑ l, ((Mc5 i l - Nc5 i l) * Nc5 j l + Nc5 i l * (Mc5 j l - Nc5 j l))
    + (5 : ℤ) * ∑ l, Nc5 i l * Nc5 j l + ∑ b, Uc5 i b * Uc5 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3c5 : ∀ i a, ∑ l, (Mc5 i l - Nc5 i l) * Vc5 a l + (5 : ℤ) * ∑ l, Nc5 i l * Vc5 a l
    + ∑ b, Uc5 i b * Wc5 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4c5 : ∀ a b, (5 : ℤ) * ∑ l, Vc5 a l * Vc5 b l + ∑ e, Wc5 a e * Wc5 b e
    ≡ (if a = b then ((8 : ℕ) : ℤ) * (5 : ℤ) + ((4 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkc5 (m : ℕ) (hm : (m : ℤ) ≡ 5 [ZMOD 7]) :
    IsMH ((8 * m + 4 : ℕ) : ℤ) (blk 8 m 4 Mc5 Nc5 Uc5 Vc5 Wc5) :=
  blk_isMH 8 m 4 5 hm Mc5 Nc5 Uc5 Vc5 Wc5 pmMc5 pmNc5 pmUc5 pmVc5 pmWc5
    h1c5 h2c5 h3c5 h4c5

def Md3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, -1, -1, 1; 1, -1, 1, -1; -1, 1, -1, -1]

theorem sqMd3 : ∀ i j, Md3 i j * Md3 i j = 1 := by
  decide +kernel

theorem pmMd3 : ∀ i j, Md3 i j = 1 ∨ Md3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqMd3 i j)

def Nd3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -1, -1, 1; -1, -1, 1, -1; -1, 1, 1, 1; -1, -1, 1, 1]

theorem sqNd3 : ∀ i j, Nd3 i j * Nd3 i j = 1 := by
  decide +kernel

theorem pmNd3 : ∀ i j, Nd3 i j = 1 ∨ Nd3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqNd3 i j)

def Ud3 : Matrix (Fin 4) (Fin 14) ℤ :=
  !![1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem sqUd3 : ∀ i j, Ud3 i j * Ud3 i j = 1 := by
  decide +kernel

theorem pmUd3 : ∀ i j, Ud3 i j = 1 ∨ Ud3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqUd3 i j)

def Vd3 : Matrix (Fin 14) (Fin 4) ℤ :=
  !![1, -1, 1, 1; -1, -1, 1, 1; 1, 1, -1, -1; 1, 1, -1, -1; -1, -1, 1, 1; 1, 1, -1, -1; 1, 1, -1, -1; 1, 1, -1, -1; 1, 1, -1, -1; 1, 1, -1, -1; -1, -1, 1, 1; -1, -1, 1, 1; 1, 1, -1, -1; 1, 1, -1, -1]

theorem sqVd3 : ∀ i j, Vd3 i j * Vd3 i j = 1 := by
  decide +kernel

theorem pmVd3 : ∀ i j, Vd3 i j = 1 ∨ Vd3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqVd3 i j)

def Wd3 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1; 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1; 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1; 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1; 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1; 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1; -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1; 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1; -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1; 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1; 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1; 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1]

theorem sqWd3 : ∀ i j, Wd3 i j * Wd3 i j = 1 := by
  decide +kernel

theorem pmWd3 : ∀ i j, Wd3 i j = 1 ∨ Wd3 i j = -1 :=
  fun i j => mul_self_eq_one_iff.mp (sqWd3 i j)

theorem h1d3 : ∀ i j, ∑ l, (Md3 i l - Nd3 i l) * (Md3 j l - Nd3 j l)
    ≡ (if i = j then ((4 : ℕ) : ℤ) * (3 : ℤ) + ((14 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem h2d3 : ∀ i j, ∑ l, ((Md3 i l - Nd3 i l) * Nd3 j l + Nd3 i l * (Md3 j l - Nd3 j l))
    + (3 : ℤ) * ∑ l, Nd3 i l * Nd3 j l + ∑ b, Ud3 i b * Ud3 j b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h3d3 : ∀ i a, ∑ l, (Md3 i l - Nd3 i l) * Vd3 a l + (3 : ℤ) * ∑ l, Nd3 i l * Vd3 a l
    + ∑ b, Ud3 i b * Wd3 a b ≡ 0 [ZMOD 7] := by
  decide +kernel

theorem h4d3 : ∀ a b, (3 : ℤ) * ∑ l, Vd3 a l * Vd3 b l + ∑ e, Wd3 a e * Wd3 b e
    ≡ (if a = b then ((4 : ℕ) : ℤ) * (3 : ℤ) + ((14 : ℕ) : ℤ) else 0) [ZMOD 7] := by
  decide +kernel

theorem blkd3 (m : ℕ) (hm : (m : ℤ) ≡ 3 [ZMOD 7]) :
    IsMH ((4 * m + 14 : ℕ) : ℤ) (blk 4 m 14 Md3 Nd3 Ud3 Vd3 Wd3) :=
  blk_isMH 4 m 14 3 hm Md3 Nd3 Ud3 Vd3 Wd3 pmMd3 pmNd3 pmUd3 pmVd3 pmWd3
    h1d3 h2d3 h3d3 h4d3

theorem ex_of {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (H : Matrix ι ι ℤ)
    (h : IsMH (N : ℤ) H) (hc : Fintype.card ι = N) :
    ∃ H' : Matrix (Fin N) (Fin N) ℤ, IsMH (N : ℤ) H' :=
  ⟨_, h.reindex (Fintype.equivFinOfCardEq hc)⟩

theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsMH ((4 * k : ℕ) : ℤ) H := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
    · obtain ⟨H, hH⟩ := ih j (by omega) (by omega)
      have h2 := hH.kron
      have hN : (2 : ℤ) * ((4 * j : ℕ) : ℤ) = ((4 * k : ℕ) : ℤ) := by subst hj; push_cast; ring
      rw [hN] at h2
      exact ex_of (4 * k) _ h2 (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    · obtain hc | hc | hc | hc | hc | hc | hc :
          j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        omega
      · have hm : ((j : ℕ) : ℤ) ≡ 0 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc0 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j : ℕ) : ℤ) ≡ 1 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc1 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j : ℕ) : ℤ) ≡ 2 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc2 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j : ℕ) : ℤ) ≡ 3 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc3 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j : ℕ) : ℤ) ≡ 4 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc4 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j : ℕ) : ℤ) ≡ 5 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkc5 j hm
        have e : 8 * j + 4 = 4 * k := by omega
        rw [e] at hB
        exact ex_of (4 * k) _ hB
          (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
      · have hm : ((j - 3 : ℕ) : ℤ) ≡ 3 [ZMOD 7] := by unfold Int.ModEq; omega
        have hB := blkd3 (j - 3) hm
        have e : 4 * (j - 3) + 14 = 2 * k := by omega
        rw [e] at hB
        have h2 := hB.kron
        have hN : (2 : ℤ) * ((2 * k : ℕ) : ℤ) = ((4 * k : ℕ) : ℤ) := by push_cast; ring
        rw [hN] at h2
        exact ex_of (4 * k) _ h2
          (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; omega)

end SMH

theorem BR.solution : Boundless.Problems.Curated.SevenModularHadamard.Goal := by
  intro k hk
  obtain ⟨H, hH⟩ := SMH.main k hk
  exact ⟨H, hH.1, hH.2⟩

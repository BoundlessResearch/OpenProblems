import Boundless.Problems.Curated.MubDimensionSix
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MubDimensionSixProof

open scoped ComplexConjugate InnerProductSpace
open Boundless.Problems.Curated.MubDimensionSix

noncomputable def s2 : ℝ := Real.sqrt 2
noncomputable def s3 : ℝ := Real.sqrt 3
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s2_ne : s2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
lemma s3_ne : s3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)

lemma om_conj : star om = om ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := s3_sq
  apply Complex.ext
  · simp [om, pow_two]
    ring_nf
    nlinarith [h3]
  · simp [om, pow_two]
    ring

lemma om_cube : om ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := s3_sq
  have h3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  rw [pow_three]
  apply Complex.ext
  · simp [om]
    ring_nf
    nlinarith [h3]
  · simp [om]
    ring_nf
    rw [h3_cube]
    ring

lemma om_sum : 1 + om + om ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := s3_sq
  apply Complex.ext
  · simp [om, pow_two]
    ring_nf
    nlinarith [h3]
  · simp [om, pow_two]
    ring

lemma om_sq : om ^ 2 = -1 - om := by
  linear_combination om_sum

lemma om_pow_mod (n : ℕ) : om ^ n = om ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, om_cube, one_pow, one_mul]

lemma om_pow_eq (n : ℕ) :
    om ^ n = if n % 3 = 0 then 1 else if n % 3 = 1 then om else -1 - om := by
  rw [om_pow_mod]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h
  · simp [h]
  · simp [h]
  · simp [h, om_sq]

lemma om_normSq : Complex.normSq om = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := s3_sq
  simp [om, Complex.normSq_apply]
  ring_nf
  nlinarith [h3]

noncomputable def aMat (m : Fin 3) (a a' : Fin 2) : ℂ :=
  match m with
  | ⟨0, _⟩ => if a = a' then 1 else 0
  | ⟨1, _⟩ => ((-1 : ℂ) ^ (a.val * a'.val)) / (s2 : ℂ)
  | ⟨2, _⟩ => (Complex.I ^ a.val * (-1 : ℂ) ^ (a.val * a'.val)) / (s2 : ℂ)

noncomputable def bMat (m : Fin 3) (b b' : Fin 3) : ℂ :=
  match m with
  | ⟨0, _⟩ => if b = b' then 1 else 0
  | ⟨1, _⟩ => (om ^ (b.val * b'.val)) / (s3 : ℂ)
  | ⟨2, _⟩ => (om ^ (b.val * b.val + b.val * b'.val)) / (s3 : ℂ)

def aIdx (k : Fin 6) : Fin 2 := ⟨k.val / 3, by omega⟩
def bIdx (k : Fin 6) : Fin 3 := ⟨k.val % 3, by omega⟩

noncomputable def mVec (m : Fin 3) (j : Fin 6) : H6 :=
  WithLp.toLp 2 (fun k : Fin 6 => aMat m (aIdx k) (aIdx j) * bMat m (bIdx k) (bIdx j))

lemma sum_fin6_prod (f : Fin 2 → ℂ) (g : Fin 3 → ℂ) :
    (∑ k : Fin 6, f (aIdx k) * g (bIdx k)) = (∑ x : Fin 2, f x) * (∑ y : Fin 3, g y) := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_three, aIdx, bIdx]
  norm_num
  ring

lemma inner_mVec (m m' : Fin 3) (i j : Fin 6) :
    ⟪mVec m i, mVec m' j⟫_ℂ =
      (∑ x : Fin 2, star (aMat m x (aIdx i)) * aMat m' x (aIdx j)) *
      (∑ y : Fin 3, star (bMat m y (bIdx i)) * bMat m' y (bIdx j)) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin 6,
      ⟪(mVec m i).ofLp k, (mVec m' j).ofLp k⟫_ℂ =
        (star (aMat m (aIdx k) (aIdx i)) * aMat m' (aIdx k) (aIdx j)) *
        (star (bMat m (bIdx k) (bIdx i)) * bMat m' (bIdx k) (bIdx j)) := by
    intro k
    rw [RCLike.inner_apply]
    simp only [mVec, WithLp.ofLp_toLp, starRingEnd_apply, star_mul']
    ring
  simp_rw [hterm]
  exact sum_fin6_prod
    (fun x => star (aMat m x (aIdx i)) * aMat m' x (aIdx j))
    (fun y => star (bMat m y (bIdx i)) * bMat m' y (bIdx j))

lemma aMat_ortho (m : Fin 3) (u v : Fin 2) :
    (∑ x : Fin 2, star (aMat m x u) * aMat m x v) = if u = v then 1 else 0 := by
  have hs2 : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast s2_sq
  have hcs2 : star (s2 : ℂ) = (s2 : ℂ) := by simp [s2]
  have hs2ne : (s2 : ℂ) ≠ 0 := by exact_mod_cast s2_ne
  have hI : star Complex.I * Complex.I = 1 := by simp
  fin_cases m
  · fin_cases u <;> fin_cases v <;> simp [aMat]
  · fin_cases u <;> fin_cases v <;>
      (simp only [aMat, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, star_div₀,
          hcs2, star_one, star_pow, star_neg, mul_zero, pow_zero, mul_one, pow_one];
        field_simp [hs2ne];
        simp only [hs2];
        norm_num)
  · fin_cases u <;> fin_cases v <;>
      (simp only [aMat, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, star_div₀,
          hcs2, star_mul', star_pow, star_neg, star_one, mul_zero, pow_zero, mul_one, pow_one];
        field_simp [hs2ne];
        simp only [hs2, hI];
        norm_num)

lemma bMat_ortho (m : Fin 3) (u v : Fin 3) :
    (∑ y : Fin 3, star (bMat m y u) * bMat m y v) = if u = v then 1 else 0 := by
  have hs3 : (s3 : ℂ) ^ 2 = 3 := by exact_mod_cast s3_sq
  have hs3m : (s3 : ℂ) * (s3 : ℂ) = 3 := by rw [← sq]; exact hs3
  have hcs3 : star (s3 : ℂ) = (s3 : ℂ) := by simp [s3]
  fin_cases m
  · fin_cases u <;> fin_cases v <;> simp [bMat]
  · change (∑ y : Fin 3, star (bMat 1 y u) * bMat 1 y v) = if u = v then 1 else 0
    have hsum : (∑ y : Fin 3, star (bMat 1 y u) * bMat 1 y v) =
        (∑ y : Fin 3, om ^ (2 * (y.val * u.val) + y.val * v.val)) / 3 := by
      rw [← hs3m, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [bMat, star_div₀, hcs3, star_pow, om_conj, div_mul_div_comm, ← pow_mul, ← pow_add]
    rw [hsum, div_eq_iff (by norm_num)]
    fin_cases u <;> fin_cases v <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          om_pow_eq];
        norm_num)
    all_goals ring
  · change (∑ y : Fin 3, star (bMat 2 y u) * bMat 2 y v) = if u = v then 1 else 0
    have hsum : (∑ y : Fin 3, star (bMat 2 y u) * bMat 2 y v) =
        (∑ y : Fin 3, om ^ (2 * (y.val * y.val + y.val * u.val) +
            (y.val * y.val + y.val * v.val))) /
          3 := by
      rw [← hs3m, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [bMat, star_div₀, hcs3, star_pow, om_conj, div_mul_div_comm, ← pow_mul, ← pow_add]
    rw [hsum, div_eq_iff (by norm_num)]
    fin_cases u <;> fin_cases v <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          om_pow_eq];
        norm_num)
    all_goals ring

lemma idx_eq_iff (i j : Fin 6) : aIdx i = aIdx j ∧ bIdx i = bIdx j ↔ i = j := by
  constructor
  · rintro ⟨ha, hb⟩
    ext
    have ha' : i.val / 3 = j.val / 3 := congrArg Fin.val ha
    have hb' : i.val % 3 = j.val % 3 := congrArg Fin.val hb
    omega
  · rintro rfl
    exact ⟨rfl, rfl⟩

lemma mVec_orthonormal (m : Fin 3) : Orthonormal ℂ (mVec m) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_mVec, aMat_ortho, bMat_ortho]
  by_cases hij : i = j
  · subst hij
    simp
  · have hnot : ¬ (aIdx i = aIdx j ∧ bIdx i = bIdx j) := by
      rwa [idx_eq_iff]
    by_cases ha : aIdx i = aIdx j
    · have hb : bIdx i ≠ bIdx j := fun h => hnot ⟨ha, h⟩
      simp [ha, hb, hij]
    · simp [ha, hij]

lemma normSq_div_s2 (z : ℂ) :
    Complex.normSq (z / (s2 : ℂ)) = Complex.normSq z / 2 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, ← sq, s2_sq]

lemma normSq_div_s3 (z : ℂ) :
    Complex.normSq (z / (s3 : ℂ)) = Complex.normSq z / 3 := by
  rw [Complex.normSq_div, Complex.normSq_ofReal, ← sq, s3_sq]

lemma aMat_mub_aux_01 (m' : Fin 3) (hm' : m' = 1 ∨ m' = 2) (u v : Fin 2) :
    Complex.normSq (∑ x : Fin 2, star (aMat 0 x u) * aMat m' x v) = 1 / 2 := by
  have hsum : (∑ x : Fin 2, star (aMat 0 x u) * aMat m' x v) = aMat m' u v := by
    rw [Finset.sum_eq_single u]
    · simp [aMat]
    · intro x _ hxu
      simp [aMat, hxu]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  rw [hsum]
  rcases hm' with rfl | rfl
  · simp only [aMat, normSq_div_s2, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow]
  · simp only [aMat, normSq_div_s2, map_mul, map_pow, Complex.normSq_I, Complex.normSq_neg,
      Complex.normSq_one, one_pow, mul_one]

lemma aMat_mub_aux_12 (u v : Fin 2) :
    Complex.normSq (∑ x : Fin 2, star (aMat 1 x u) * aMat 2 x v) = 1 / 2 := by
  have hcs2 : star (s2 : ℂ) = (s2 : ℂ) := by simp [s2]
  have hs2sq : s2 ^ 2 = 2 := s2_sq
  have hdiv : ∀ z : ℂ, Complex.normSq (z / ((s2 : ℂ) * (s2 : ℂ))) = Complex.normSq z / 4 := by
    intro z
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, ← sq s2, hs2sq]
    norm_num
  fin_cases u <;> fin_cases v <;>
    (simp only [aMat, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, star_div₀, hcs2,
        star_one, star_pow, star_neg, mul_zero, pow_zero, one_mul, mul_one, pow_one,
        div_mul_div_comm, ← add_div];
      rw [hdiv];
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im];
      norm_num)

lemma aMat_mub (m m' : Fin 3) (hm : m ≠ m') (u v : Fin 2) :
    ‖∑ x : Fin 2, star (aMat m x u) * aMat m' x v‖ ^ 2 = 1 / 2 := by
  have hsymm : ∀ a b : Fin 3,
      ‖∑ x : Fin 2, star (aMat a x u) * aMat b x v‖ ^ 2 =
      ‖∑ x : Fin 2, star (aMat b x v) * aMat a x u‖ ^ 2 := by
    intro a b
    have hconj : star (∑ x : Fin 2, star (aMat a x u) * aMat b x v) =
        ∑ x : Fin 2, star (aMat b x v) * aMat a x u := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul', star_star, mul_comm]
    rw [← norm_star (∑ x : Fin 2, star (aMat a x u) * aMat b x v), hconj]
  fin_cases m <;> fin_cases m'
  · exact absurd rfl hm
  · rw [← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_01 1 (Or.inl rfl) u v
  · rw [← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_01 2 (Or.inr rfl) u v
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_01 1 (Or.inl rfl) v u
  · exact absurd rfl hm
  · rw [← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_12 u v
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_01 2 (Or.inr rfl) v u
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact aMat_mub_aux_12 v u
  · exact absurd rfl hm

lemma bMat_mub_aux_01 (m' : Fin 3) (hm' : m' = 1 ∨ m' = 2) (u v : Fin 3) :
    Complex.normSq (∑ y : Fin 3, star (bMat 0 y u) * bMat m' y v) = 1 / 3 := by
  have hsum : (∑ y : Fin 3, star (bMat 0 y u) * bMat m' y v) = bMat m' u v := by
    rw [Finset.sum_eq_single u]
    · simp [bMat]
    · intro y _ hyu
      simp [bMat, hyu]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  rw [hsum]
  rcases hm' with rfl | rfl
  · simp only [bMat, normSq_div_s3, map_pow, om_normSq, one_pow]
  · simp only [bMat, normSq_div_s3, map_pow, om_normSq, one_pow]

lemma bMat_mub_aux_12 (u v : Fin 3) :
    Complex.normSq (∑ y : Fin 3, star (bMat 1 y u) * bMat 2 y v) = 1 / 3 := by
  have hcs3 : star (s3 : ℂ) = (s3 : ℂ) := by simp [s3]
  have hs3sq : s3 ^ 2 = 3 := s3_sq
  have hdiv : ∀ z : ℂ, Complex.normSq (z / ((s3 : ℂ) * (s3 : ℂ))) = Complex.normSq z / 9 := by
    intro z
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, ← sq s3, hs3sq]
    norm_num
  have hsum : (∑ y : Fin 3, star (bMat 1 y u) * bMat 2 y v) =
      (∑ y : Fin 3, om ^ (2 * (y.val * u.val) + (y.val * y.val + y.val * v.val))) /
        ((s3 : ℂ) * (s3 : ℂ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [bMat, star_div₀, hcs3, star_pow, om_conj, div_mul_div_comm, ← pow_mul, ← pow_add]
  rw [hsum, hdiv]
  fin_cases u <;> fin_cases v <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, om_pow_eq];
      norm_num;
      simp only [om, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im];
      ring_nf;
      simp only [show Real.sqrt 3 ^ 2 = 3 from hs3sq];
      norm_num)

lemma bMat_mub (m m' : Fin 3) (hm : m ≠ m') (u v : Fin 3) :
    ‖∑ y : Fin 3, star (bMat m y u) * bMat m' y v‖ ^ 2 = 1 / 3 := by
  have hsymm : ∀ a b : Fin 3,
      ‖∑ y : Fin 3, star (bMat a y u) * bMat b y v‖ ^ 2 =
      ‖∑ y : Fin 3, star (bMat b y v) * bMat a y u‖ ^ 2 := by
    intro a b
    have hconj : star (∑ y : Fin 3, star (bMat a y u) * bMat b y v) =
        ∑ y : Fin 3, star (bMat b y v) * bMat a y u := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', star_star, mul_comm]
    rw [← norm_star (∑ y : Fin 3, star (bMat a y u) * bMat b y v), hconj]
  fin_cases m <;> fin_cases m'
  · exact absurd rfl hm
  · rw [← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_01 1 (Or.inl rfl) u v
  · rw [← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_01 2 (Or.inr rfl) u v
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_01 1 (Or.inl rfl) v u
  · exact absurd rfl hm
  · rw [← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_12 u v
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_01 2 (Or.inr rfl) v u
  · rw [hsymm, ← Complex.normSq_eq_norm_sq]; exact bMat_mub_aux_12 v u
  · exact absurd rfl hm

noncomputable def mBasis (m : Fin 3) : OrthonormalBasis (Fin 6) ℂ H6 :=
  OrthonormalBasis.mk (mVec_orthonormal m)
    ((mVec_orthonormal m).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp)).ge

end MubDimensionSixProof

theorem BR.solution : Boundless.Problems.Curated.MubDimensionSix.Lower := by
  refine ⟨MubDimensionSixProof.mBasis, ?_⟩
  intro k l hkl i j
  simp only [MubDimensionSixProof.mBasis, OrthonormalBasis.coe_mk]
  rw [MubDimensionSixProof.inner_mVec, norm_mul, mul_pow]
  rw [MubDimensionSixProof.aMat_mub k l hkl, MubDimensionSixProof.bMat_mub k l hkl]
  norm_num

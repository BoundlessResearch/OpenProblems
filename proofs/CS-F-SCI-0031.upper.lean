import Boundless.Problems.Curated.CompletePivotingPolynomialGrowth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Boundless.Problems.Curated.CompletePivotingPolynomialGrowth

namespace CompletePivotingUpper

open Classical

private lemma am_gm_finset {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ s.card := by
  by_cases hs : s = ∅
  · subst hs; simp
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    let A : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ)
    have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg ha) (le_of_lt hcard_pos)
    by_cases hA0 : A = 0
    · have hsum0 : ∑ i ∈ s, a i = 0 := by
        have := mul_eq_zero_of_left hA0 (s.card : ℝ)
        rwa [div_mul_cancel₀ _ (ne_of_gt hcard_pos)] at this
      rcases Finset.nonempty_iff_ne_empty.mpr hs with ⟨i0, hi0⟩
      have ha0 : a i0 = 0 := by
        have hle : a i0 ≤ ∑ i ∈ s, a i := Finset.single_le_sum ha hi0
        linarith [ha i0 hi0]
      have hprod0 : ∏ i ∈ s, a i = 0 := Finset.prod_eq_zero hi0 ha0
      rw [hprod0]
      exact pow_nonneg hA_nn _
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hterm : ∀ i ∈ s, a i / A ≤ Real.exp (a i / A - 1) := by
        intro i _
        have := Real.add_one_le_exp (a i / A - 1)
        linarith
      have hprod_le : ∏ i ∈ s, (a i / A) ≤ ∏ i ∈ s, Real.exp (a i / A - 1) :=
        Finset.prod_le_prod₀ (fun i hi => div_nonneg (ha i hi) (le_of_lt hA_pos)) hterm
      have hexp_eq : ∏ i ∈ s, Real.exp (a i / A - 1) = 1 := by
        rw [← Real.exp_sum]
        have hsum_zero : ∑ i ∈ s, (a i / A - 1) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsumA : ∑ i ∈ s, a i = (s.card : ℝ) * A := by
            simp only [A]
            field_simp [ne_of_gt hcard_pos]
          rw [hsumA, mul_div_cancel_right₀ _ (ne_of_gt hA_pos), sub_self]
        rw [hsum_zero, Real.exp_zero]
      have hdiv_eq : ∏ i ∈ s, (a i / A) = (∏ i ∈ s, a i) / A ^ s.card := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
      rw [hexp_eq, hdiv_eq] at hprod_le
      exact (div_le_one (pow_pos hA_pos _)).mp hprod_le

private def vecDot {k : ℕ} (x y : Fin k → ℝ) : ℝ := ∑ i : Fin k, x i * y i

private def vecNormSq {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i : Fin k, (x i) ^ 2

private lemma vecDot_comm {k : ℕ} (x y : Fin k → ℝ) : vecDot x y = vecDot y x := by
  unfold vecDot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma vecDot_self {k : ℕ} (x : Fin k → ℝ) : vecDot x x = vecNormSq x := by
  unfold vecDot vecNormSq
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

private lemma vecNormSq_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecNormSq_eq_zero_iff {k : ℕ} (x : Fin k → ℝ) : vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : (x i) ^ 2 ≤ vecNormSq x :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (h ▸ hle) (sq_nonneg _))
  · rintro rfl; simp [vecNormSq]

private lemma vecDot_add_left {k : ℕ} (x y z : Fin k → ℝ) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

private lemma vecDot_sub_left {k : ℕ} (x y z : Fin k → ℝ) :
    vecDot (x - y) z = vecDot x z - vecDot y z := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private lemma vecDot_smul_left {k : ℕ} (c : ℝ) (x y : Fin k → ℝ) :
    vecDot (c • x) y = c * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma vecDot_sum_left {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin k → ℝ))
    (y : Fin k → ℝ) : vecDot (∑ i ∈ s, f i) y = ∑ i ∈ s, vecDot (f i) y := by
  induction s using Finset.induction with
  | empty => simp [vecDot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, vecDot_add_left, ih, Finset.sum_insert ha]

private lemma vecNormSq_add_orth {k : ℕ} (x y : Fin k → ℝ) (h : vecDot x y = 0) :
    vecNormSq (x + y) = vecNormSq x + vecNormSq y := by
  have hexp : vecNormSq (x + y) = vecNormSq x + 2 * vecDot x y + vecNormSq y := by
    unfold vecNormSq vecDot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  linarith

private lemma hadamard_sq {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    (X.det) ^ 2 ≤ ∏ j : Fin k, ∑ i : Fin k, (X i j) ^ 2 := by
  have hrec : ∀ m : ℕ, (hm : m ≤ k) →
      ∃ (u : Fin m → (Fin k → ℝ)) (c : Fin m → Fin m → ℝ),
        (∀ a b : Fin m, a ≠ b → vecDot (u a) (u b) = 0) ∧
        (∀ a : Fin m, c a a = 1) ∧
        (∀ a b : Fin m, b.1 < a.1 → c a b = 0) ∧
        (∀ b : Fin m, (fun i => X i ⟨b.1, by omega⟩) = ∑ a : Fin m, c a b • u a) ∧
        (∀ b : Fin m, vecNormSq (u b) ≤ ∑ i : Fin k, (X i ⟨b.1, by omega⟩) ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hmk
      rcases ih (by omega) with ⟨u, c, horth, hdiag, hzero, hcol, hnorm⟩
      let xnew : Fin k → ℝ := fun i => X i ⟨m, hmk⟩
      let coeff : Fin m → ℝ := fun a =>
        if vecNormSq (u a) = 0 then 0 else vecDot xnew (u a) / vecNormSq (u a)
      let unew : Fin k → ℝ := xnew - ∑ a : Fin m, coeff a • u a
      have hunew_orth : ∀ a : Fin m, vecDot unew (u a) = 0 := by
        intro a
        simp only [unew, vecDot_sub_left, vecDot_sum_left, vecDot_smul_left]
        have hsum_single : ∑ b : Fin m, coeff b * vecDot (u b) (u a) =
            coeff a * vecNormSq (u a) := by
          rw [Finset.sum_eq_single a]
          · rw [vecDot_self]
          · intro b _ hba
            rw [horth b a hba, mul_zero]
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        rw [hsum_single]
        by_cases hz : vecNormSq (u a) = 0
        · have hua0 : u a = 0 := (vecNormSq_eq_zero_iff (u a)).mp hz
          rw [hz, mul_zero, hua0]
          simp [vecDot]
        · simp only [coeff, hz, ite_false]
          field_simp [hz]
          ring
      have hunew_norm : vecNormSq unew ≤ vecNormSq xnew := by
        have hx_eq : xnew = unew + ∑ a : Fin m, coeff a • u a := by simp [unew]
        have hdot0 : vecDot unew (∑ a : Fin m, coeff a • u a) = 0 := by
          rw [vecDot_comm, vecDot_sum_left]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [vecDot_smul_left, vecDot_comm, hunew_orth a, mul_zero]
        rw [hx_eq, vecNormSq_add_orth _ _ hdot0]
        linarith [vecNormSq_nonneg (∑ a : Fin m, coeff a • u a)]
      let u' : Fin (m + 1) → (Fin k → ℝ) := fun a =>
        if ha : a.1 < m then u ⟨a.1, ha⟩ else unew
      let c' : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b =>
        if ha : a.1 < m then
          if hb : b.1 < m then c ⟨a.1, ha⟩ ⟨b.1, hb⟩ else coeff ⟨a.1, ha⟩
        else
          if b.1 < m then 0 else 1
      refine ⟨u', c', ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · simp only [u', ha, hb, dite_true]
          exact horth ⟨a.1, ha⟩ ⟨b.1, hb⟩
            (fun h => hab (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
        · simp only [u', ha, hb, dite_true, dite_false]
          rw [vecDot_comm]
          exact hunew_orth ⟨a.1, ha⟩
        · simp only [u', ha, hb, dite_true, dite_false]
          exact hunew_orth ⟨b.1, hb⟩
        · exact False.elim (hab (Fin.ext (by omega)))
      · intro a
        by_cases ha : a.1 < m
        · simp [c', ha, hdiag]
        · simp [c', ha]
      · intro a b hlt
        by_cases ha : a.1 < m
        · have hb : b.1 < m := by omega
          simp only [c', ha, hb, dite_true]
          exact hzero ⟨a.1, ha⟩ ⟨b.1, hb⟩ hlt
        · have hb : b.1 < m := by omega
          simp [c', ha, hb]
      · intro b
        by_cases hb : b.1 < m
        · rw [Fin.sum_univ_castSucc]
          have hlast : c' (Fin.last m) b • u' (Fin.last m) = 0 := by
            simp [c', hb]
          rw [hlast, add_zero]
          have hsub : (∑ i : Fin m, c' i.castSucc b • u' i.castSucc) =
              ∑ i : Fin m, c i ⟨b.1, hb⟩ • u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [c', u', i.2, hb]
          rw [hsub]
          exact hcol ⟨b.1, hb⟩
        · have hbm : b.1 = m := by omega
          rw [Fin.sum_univ_castSucc]
          have hlast : c' (Fin.last m) b • u' (Fin.last m) = unew := by
            simp [c', u', hb]
          rw [hlast]
          have hsub : (∑ i : Fin m, c' i.castSucc b • u' i.castSucc) =
              ∑ i : Fin m, coeff i • u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [c', u', i.2, hb]
          rw [hsub]
          have heq : (fun i => X i ⟨b.1, by omega⟩) = xnew := by
            funext i; simp only [xnew]; congr 1; exact Fin.ext hbm
          rw [heq]
          simp [unew]
      · intro b
        by_cases hb : b.1 < m
        · simp only [u', hb, dite_true]
          exact hnorm ⟨b.1, hb⟩
        · have hbm : b.1 = m := by omega
          simp only [u', hb, dite_false]
          have heq : (fun i => X i ⟨b.1, by omega⟩) = xnew := by
            funext i; simp only [xnew]; congr 1; exact Fin.ext hbm
          rw [show (∑ i : Fin k, (X i ⟨b.1, by omega⟩) ^ 2) = vecNormSq xnew by
            unfold vecNormSq; refine Finset.sum_congr rfl fun i _ => ?_;
            exact congrArg (· ^ 2) (congrFun heq i)]
          exact hunew_norm
  rcases hrec k le_rfl with ⟨u, c, horth, hdiag, hzero, hcol, hnorm⟩
  let U : Matrix (Fin k) (Fin k) ℝ := fun i j => u j i
  let S : Matrix (Fin k) (Fin k) ℝ := fun i j => c i j
  have hXeq : X = U * S := by
    ext i j
    rw [Matrix.mul_apply]
    have hc := congrFun (hcol j) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [hc]
    refine Finset.sum_congr rfl fun r _ => by simp only [U, S]; ring
  have hS_tri : S.IsUpperTriangular := by
    intro i j hij
    exact hzero i j hij
  have hS_det : S.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hS_tri]
    exact Finset.prod_eq_one fun i _ => hdiag i
  have hU_det : X.det = U.det := by
    rw [hXeq, Matrix.det_mul, hS_det, mul_one]
  have hUtU : U.transpose * U = Matrix.diagonal (fun j => vecNormSq (u j)) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, U]
      unfold vecNormSq
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    · simp only [hab, ite_false, U]
      exact horth a b hab
  have hdet_sq : (X.det) ^ 2 = ∏ j : Fin k, vecNormSq (u j) := by
    calc
      (X.det) ^ 2 = U.det * U.det := by rw [hU_det, sq]
      _ = U.transpose.det * U.det := by rw [Matrix.det_transpose]
      _ = (U.transpose * U).det := (Matrix.det_mul _ _).symm
      _ = (Matrix.diagonal (fun j => vecNormSq (u j))).det := by rw [hUtU]
      _ = ∏ j : Fin k, vecNormSq (u j) := Matrix.det_diagonal
  rw [hdet_sq]
  exact Finset.prod_le_prod₀ (fun j _ => vecNormSq_nonneg (u j)) (fun j _ => hnorm j)

private lemma exists_orth_basis_from_subspace {k ℓ : ℕ} (hℓ : ℓ < k)
    (N12 : Matrix (Fin ℓ) (Fin k) ℝ) :
    ∃ Q : Matrix (Fin k) (Fin k) ℝ,
      Q.transpose * Q = 1 ∧
      (∀ j : Fin k, j.1 < k - ℓ → N12.mulVec (fun i => Q i j) = 0) := by
  let Lmap : (Fin k → ℝ) →ₗ[ℝ] (Fin ℓ → ℝ) := Matrix.mulVecLin N12
  have hdim : k - ℓ ≤ Module.finrank ℝ (LinearMap.ker Lmap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
    have hdom : Module.finrank ℝ (Fin k → ℝ) = k := by simp
    have hcod : Module.finrank ℝ (LinearMap.range Lmap) ≤ ℓ := by
      have h1 := Submodule.finrank_le (LinearMap.range Lmap)
      have h2 : Module.finrank ℝ (Fin ℓ → ℝ) = ℓ := by simp
      omega
    omega
  let d : ℕ := Module.finrank ℝ (LinearMap.ker Lmap)
  let bk : Module.Basis (Fin d) ℝ (LinearMap.ker Lmap) :=
    Module.finBasis ℝ (LinearMap.ker Lmap)
  have hd_ge : k - ℓ ≤ d := hdim
  let w : Fin (k - ℓ) → (Fin k → ℝ) := fun j => (bk ⟨j.1, by omega⟩).1
  have hw_ker : ∀ j : Fin (k - ℓ), N12.mulVec (w j) = 0 := fun j =>
    (bk ⟨j.1, by omega⟩).2
  have hw_lin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let a' : Fin d → ℝ := fun r => if hr : r.1 < k - ℓ then a ⟨r.1, hr⟩ else 0
    have hsum0 : ∑ r : Fin d, a' r • bk r = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      let S1 : Finset (Fin d) := Finset.univ.filter (fun r : Fin d => r.1 < k - ℓ)
      have hrest : ∀ r : Fin d, r ∉ S1 → a' r • (bk r).1 = 0 := by
        intro r hr
        have hnot : ¬ (r.1 < k - ℓ) := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
        simp [a', hnot]
      rw [← Finset.sum_subset (Finset.subset_univ S1) (fun r _ hr => hrest r hr)]
      have hbij : ∑ r ∈ S1, a' r • (bk r).1 = ∑ j : Fin (k - ℓ), a j • w j := by
        refine Finset.sum_bij (fun (r : Fin d) (hr : r ∈ S1) =>
            (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (k - ℓ)))
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ _ r₂ _ h => Fin.ext (congrArg (Fin.val : Fin (k - ℓ) → ℕ) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, by simp [S1, j.2], rfl⟩)
          (fun r hr => ?_)
        have hlt : r.1 < k - ℓ := (Finset.mem_filter.mp hr).2
        simp [a', w, hlt]
      rw [hbij, ha]
    have ha'0 := (Fintype.linearIndependent_iff.mp bk.linearIndependent) a' hsum0
    intro j
    have := ha'0 ⟨j.1, by omega⟩
    simpa [a', j.2] using this
  have hgs_ker : ∀ m : ℕ, (hm : m ≤ k - ℓ) →
      ∃ v : Fin m → (Fin k → ℝ),
        (∀ a b, vecDot (v a) (v b) = if a = b then 1 else 0) ∧
        (∀ a, N12.mulVec (v a) = 0) ∧
        (∀ a : Fin m, w ⟨a.1, by omega⟩ ∈ Submodule.span ℝ (Set.range v)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨v, hv_orth, hv_ker, hw_span⟩
      let f : Fin k → ℝ := w ⟨m, hm⟩
      let u : Fin k → ℝ := f - ∑ i : Fin m, vecDot f (v i) • v i
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hf_eq : f = ∑ i : Fin m, vecDot f (v i) • v i := sub_eq_zero.mp hu0
        have hmem_span : f ∈ Submodule.span ℝ (Set.range v) := by
          rw [hf_eq]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hspan_sub : Submodule.span ℝ (Set.range v) ≤
            Submodule.span ℝ (Set.range (fun i : Fin m => w ⟨i.1, by omega⟩)) := by
          have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ m := by
            calc
              Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ (Set.range v).toFinset.card :=
                finrank_span_le_card (Set.range v)
              _ ≤ Fintype.card (Fin m) := by
                rw [Set.toFinset_range]
                exact Finset.card_image_le
              _ = m := Fintype.card_fin m
          have hw_sub : Submodule.span ℝ (Set.range (fun i : Fin m => w ⟨i.1, by omega⟩)) ≤
              Submodule.span ℝ (Set.range v) := by
            rw [Submodule.span_le]
            rintro x ⟨i, rfl⟩
            exact hw_span i
          have hw_lin_m : LinearIndependent ℝ (fun i : Fin m => w ⟨i.1, by omega⟩) :=
            hw_lin.comp (fun i : Fin m => ⟨i.1, by omega⟩)
              (fun a b h => Fin.ext (congrArg (Fin.val : Fin (k - ℓ) → ℕ) h))
          have hfin_w : m ≤ Module.finrank ℝ
              (Submodule.span ℝ (Set.range (fun i : Fin m => w ⟨i.1, by omega⟩))) := by
            rw [finrank_span_eq_card hw_lin_m, Fintype.card_fin]
          have heq := Submodule.eq_of_le_of_finrank_le hw_sub (le_trans hfin hfin_w)
          exact heq.symm.le
        have hf_mem := hspan_sub hmem_span
        rw [Submodule.mem_span_range_iff_exists_fun] at hf_mem
        rcases hf_mem with ⟨c, hc⟩
        let a : Fin (k - ℓ) → ℝ := fun r =>
          if hr : r.1 < m then c ⟨r.1, hr⟩ else if r.1 = m then -1 else 0
        have hsum0 : ∑ r : Fin (k - ℓ), a r • w r = 0 := by
          let S1 : Finset (Fin (k - ℓ)) := Finset.univ.filter (fun r => r.1 < m)
          let p : Fin (k - ℓ) := ⟨m, hm⟩
          have hp_not : p ∉ S1 := by simp [S1, p]
          have hrest : ∀ r : Fin (k - ℓ), r ∉ insert p S1 → a r • w r = 0 := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, S1, p] at hr
            have hne : r.1 ≠ m := fun h => hr.1 (Fin.ext h)
            simp [a, hr.2, hne]
          rw [← Finset.sum_subset (Finset.subset_univ (insert p S1)) (fun r _ hr => hrest r hr)]
          rw [Finset.sum_insert hp_not]
          have hbij : ∑ r ∈ S1, a r • w r = ∑ j : Fin m, c j • w ⟨j.1, by omega⟩ := by
            refine Finset.sum_bij (fun (r : Fin (k - ℓ)) (hr : r ∈ S1) =>
                (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin m))
              (fun _ _ => Finset.mem_univ _)
              (fun r₁ _ r₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [S1, j.2], rfl⟩)
              (fun r hr => by simp [a, (Finset.mem_filter.mp hr).2])
          rw [hbij, hc]
          have hap : a p = -1 := by simp [a, p]
          rw [hap]
          simp [f, p]
        have ha0 := (Fintype.linearIndependent_iff.mp hw_lin) a hsum0
        have hneg : a ⟨m, hm⟩ = -1 := by simp [a]
        linarith [ha0 ⟨m, hm⟩]
      have hu_pos : 0 < vecNormSq u :=
        lt_of_le_of_ne (vecNormSq_nonneg u)
          (Ne.symm (fun h => hu_ne ((vecNormSq_eq_zero_iff u).mp h)))
      let s : ℝ := Real.sqrt (vecNormSq u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      let vnew : Fin k → ℝ := s⁻¹ • u
      have hu_orth : ∀ i : Fin m, vecDot u (v i) = 0 := by
        intro i
        simp only [u, vecDot_sub_left, vecDot_sum_left, vecDot_smul_left, hv_orth]
        simp
      have hvnew_self : vecDot vnew vnew = 1 := by
        rw [show vnew = s⁻¹ • u from rfl, vecDot_smul_left, vecDot_comm,
          vecDot_smul_left, vecDot_self]
        have hsq : s * s = vecNormSq u := Real.mul_self_sqrt (le_of_lt hu_pos)
        field_simp [ne_of_gt hs_pos]
        linarith
      have hvnew_ker : N12.mulVec vnew = 0 := by
        have h1 : Lmap u = 0 := by
          simp only [u, map_sub, map_sum, map_smul]
          have hf0 : Lmap f = 0 := hw_ker ⟨m, hm⟩
          have hv0 : ∀ i : Fin m, Lmap (v i) = 0 := fun i => hv_ker i
          simp [hf0, hv0]
        change Lmap (s⁻¹ • u) = 0
        rw [map_smul, h1, smul_zero]
      let v' : Fin (m + 1) → (Fin k → ℝ) := fun i =>
        if hi : i.1 < m then v ⟨i.1, hi⟩ else vnew
      refine ⟨v', ?_, ?_, ?_⟩
      · intro a b
        by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
        · simp only [v', ha, hb, dite_true, hv_orth]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨a.1, ha⟩ : Fin m) ≠ ⟨b.1, hb⟩ :=
              fun h => hab (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
            simp [hab, hne]
        · have hne : a ≠ b := fun h => hb (h ▸ ha)
          simp only [v', ha, hb, dite_true, dite_false, hne, ite_false]
          rw [vecDot_comm, show vnew = s⁻¹ • u from rfl, vecDot_smul_left, hu_orth, mul_zero]
        · have hne : a ≠ b := fun h => ha (h ▸ hb)
          simp only [v', ha, hb, dite_true, dite_false, hne, ite_false]
          rw [show vnew = s⁻¹ • u from rfl, vecDot_smul_left, hu_orth, mul_zero]
        · have hab : a = b := Fin.ext (by omega)
          simp only [v', hb, dite_false, hab, ite_true]
          exact hvnew_self
      · intro a
        by_cases ha : a.1 < m
        · simp only [v', ha, dite_true]; exact hv_ker ⟨a.1, ha⟩
        · simp only [v', ha, dite_false]; exact hvnew_ker
      · intro j
        have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range v') := by
          refine Submodule.span_mono ?_
          rintro x ⟨i, rfl⟩
          exact ⟨⟨i.1, by omega⟩, by simp [v', i.2]⟩
        by_cases hj : j.1 < m
        · exact hsub (hw_span ⟨j.1, hj⟩)
        · have hjm : j.1 = m := by omega
          have hfeq : w ⟨j.1, by omega⟩ = s • vnew + ∑ i : Fin m, vecDot f (v i) • v i := by
            have h1 : s • vnew = u := by
              simp [vnew, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos)]
            rw [h1]
            have h2 : w ⟨j.1, by omega⟩ = f := by congr 1; exact Fin.ext hjm
            rw [h2]
            simp [u]
          rw [hfeq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
          · exact Submodule.subset_span ⟨⟨m, by omega⟩, by simp [v']⟩
          · exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨i, rfl⟩))
  rcases hgs_ker (k - ℓ) le_rfl with ⟨v0, hv0_orth, hv0_ker, _⟩
  have hext : ∀ r : ℕ, (hr : r ≤ ℓ) →
      ∃ v : Fin (k - ℓ + r) → (Fin k → ℝ),
        (∀ a b, vecDot (v a) (v b) = if a = b then 1 else 0) ∧
        (∀ j : Fin (k - ℓ), v ⟨j.1, by omega⟩ = v0 j) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i => v0 i, hv0_orth, fun j => rfl⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨v, hv_orth, hv_keep⟩
      let cur : ℕ := k - ℓ + r
      have hcur_lt : cur < k := by omega
      have hex_out : ∃ x : Fin k → ℝ, x ∉ Submodule.span ℝ (Set.range v) := by
        by_contra hall
        push Not at hall
        have htop : Submodule.span ℝ (Set.range v) = ⊤ := eq_top_iff.mpr fun x _ => hall x
        have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ cur := by
          calc
            Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ (Set.range v).toFinset.card :=
              finrank_span_le_card (Set.range v)
            _ ≤ Fintype.card (Fin cur) := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le
            _ = cur := Fintype.card_fin cur
        rw [htop, finrank_top] at hfin
        have hkfin : Module.finrank ℝ (Fin k → ℝ) = k := by simp
        omega
      rcases hex_out with ⟨x, hx_not⟩
      let u : Fin k → ℝ := x - ∑ i : Fin cur, vecDot x (v i) • v i
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hx_not
        rw [sub_eq_zero.mp hu0]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hu_pos : 0 < vecNormSq u :=
        lt_of_le_of_ne (vecNormSq_nonneg u)
          (Ne.symm (fun h => hu_ne ((vecNormSq_eq_zero_iff u).mp h)))
      let s : ℝ := Real.sqrt (vecNormSq u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      let vnew : Fin k → ℝ := s⁻¹ • u
      have hu_orth : ∀ i : Fin cur, vecDot u (v i) = 0 := by
        intro i
        simp only [u, vecDot_sub_left, vecDot_sum_left, vecDot_smul_left, hv_orth]
        simp
      have hvnew_self : vecDot vnew vnew = 1 := by
        rw [show vnew = s⁻¹ • u from rfl, vecDot_smul_left, vecDot_comm,
          vecDot_smul_left, vecDot_self]
        have hsq : s * s = vecNormSq u := Real.mul_self_sqrt (le_of_lt hu_pos)
        field_simp [ne_of_gt hs_pos]
        linarith
      let v' : Fin (k - ℓ + (r + 1)) → (Fin k → ℝ) := fun i =>
        if hi : i.1 < cur then v ⟨i.1, hi⟩ else vnew
      refine ⟨v', ?_, ?_⟩
      · intro a b
        by_cases ha : a.1 < cur <;> by_cases hb : b.1 < cur
        · simp only [v', ha, hb, dite_true, hv_orth]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨a.1, ha⟩ : Fin cur) ≠ ⟨b.1, hb⟩ :=
              fun h => hab (Fin.ext (congrArg (Fin.val : Fin cur → ℕ) h))
            simp [hab, hne]
        · have hne : a ≠ b := fun h => hb (h ▸ ha)
          simp only [v', ha, hb, dite_true, dite_false, hne, ite_false]
          rw [vecDot_comm, show vnew = s⁻¹ • u from rfl, vecDot_smul_left, hu_orth, mul_zero]
        · have hne : a ≠ b := fun h => ha (h ▸ hb)
          simp only [v', ha, hb, dite_true, dite_false, hne, ite_false]
          rw [show vnew = s⁻¹ • u from rfl, vecDot_smul_left, hu_orth, mul_zero]
        · have hab : a = b := Fin.ext (by omega)
          simp only [v', hb, dite_false, hab, ite_true]
          exact hvnew_self
      · intro j
        have hj : j.1 < cur := by omega
        simp only [v', hj, dite_true]
        exact hv_keep j
  rcases hext ℓ le_rfl with ⟨vfull, hvfull_orth, hvfull_keep⟩
  have hkeq : k - ℓ + ℓ = k := by omega
  let e : Fin k ≃ Fin (k - ℓ + ℓ) := finCongr hkeq.symm
  let Q : Matrix (Fin k) (Fin k) ℝ := fun i j => vfull (e j) i
  refine ⟨Q, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    change vecDot (vfull (e a)) (vfull (e b)) = if a = b then 1 else 0
    rw [hvfull_orth]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : e a ≠ e b := fun h => hab (e.injective h)
      simp [hab, hne]
  · intro j hj
    have heq : vfull (e j) = v0 ⟨j.1, hj⟩ := by
      have h1 : e j = ⟨j.1, by omega⟩ := Fin.ext rfl
      rw [h1]
      exact hvfull_keep ⟨j.1, hj⟩
    change N12.mulVec (vfull (e j)) = 0
    rw [heq]
    exact hv0_ker ⟨j.1, hj⟩

private def frobNormSq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, (M i j) ^ 2

private lemma frobNormSq_mul_orth {k : ℕ} (M Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Q.transpose * Q = 1) :
    frobNormSq (M * Q) = frobNormSq M := by
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0
    have h1 : (Q.transpose * Q).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hQ, Matrix.det_one] at h1
    exact one_ne_zero h1
  have : Invertible Q := Matrix.invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hQ_det_ne)
  have hQt_eq : Q.transpose = ⅟Q := by
    calc
      Q.transpose = Q.transpose * (Q * ⅟Q) := by rw [mul_invOf_self, Matrix.mul_one]
      _ = (Q.transpose * Q) * ⅟Q := by rw [Matrix.mul_assoc]
      _ = ⅟Q := by rw [hQ, Matrix.one_mul]
  have hQQt : Q * Q.transpose = 1 := by rw [hQt_eq, mul_invOf_self]
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ j : Fin k, ((M * Q) i j) ^ 2
      = ∑ j : Fin k, ∑ a : Fin k, ∑ b : Fin k, M i a * Q a j * (M i b * Q b j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = ∑ a : Fin k, ∑ b : Fin k, M i a * M i b * (∑ j : Fin k, Q a j * Q b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a : Fin k, ∑ b : Fin k, M i a * M i b * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hab : (∑ j : Fin k, Q a j * Q b j) = (Q * Q.transpose) a b := by
          rw [Matrix.mul_apply]
          rfl
        rw [hab, hQQt, Matrix.one_apply]
    _ = ∑ a : Fin k, (M i a) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => by simp [sq]

private lemma generalized_hadamard {k ℓ : ℕ} (hℓ0 : 0 < ℓ) (hℓk : ℓ < k)
    (M : Matrix (Fin k) (Fin k) ℝ)
    (N21 : Matrix (Fin k) (Fin ℓ) ℝ) (N12 : Matrix (Fin ℓ) (Fin k) ℝ)
    (s : ℝ) (cM cB : ℝ) (hcM : 0 ≤ cM) (hcB : 0 ≤ cB)
    (hMf : frobNormSq M ≤ (cM * (k : ℝ)) ^ 2)
    (hBf : frobNormSq (s • (N21 * N12)) ≤ (cB * (k : ℝ)) ^ 2) :
    |(M + s • (N21 * N12)).det| ≤
      (k : ℝ) ^ k /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
        cM ^ (k - ℓ) * (cM + cB) ^ ℓ := by
  let B : Matrix (Fin k) (Fin k) ℝ := s • (N21 * N12)
  rcases exists_orth_basis_from_subspace hℓk N12 with ⟨Q, hQ, hQker⟩
  have hQdet_sq : (Q.det) ^ 2 = 1 := by
    calc
      (Q.det) ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
      _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hQ, Matrix.det_one]
  have hdet_eq : ((M + B).det) ^ 2 = (((M + B) * Q).det) ^ 2 := by
    rw [Matrix.det_mul, mul_pow, hQdet_sq, mul_one]
  have hhad := hadamard_sq ((M + B) * Q)
  rw [← hdet_eq] at hhad
  let S1 : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.1 < k - ℓ)
  let S2 : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => ¬ (j.1 < k - ℓ))
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext j; simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em _)
  have hcard1 : S1.card = k - ℓ := by
    have hbij : S1.card = (Finset.univ : Finset (Fin (k - ℓ))).card := by
      refine Finset.card_bij (fun (j : Fin k) (hj : j ∈ S1) =>
          (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (k - ℓ)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (k - ℓ) → ℕ) h))
        (fun r _ => ⟨⟨r.1, by omega⟩, by simp [S1, r.2], rfl⟩)
    simpa using hbij
  have hcard2 : S2.card = ℓ := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard1] at h
    omega
  have hcol_M : ∀ j ∈ S1,
      ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 = ∑ i : Fin k, ((M * Q) i j) ^ 2 := by
    intro j hj
    refine Finset.sum_congr rfl fun i _ => ?_
    have hBQ : (B * Q) i j = 0 := by
      have h1 : (B * Q) i j = s * (N21 * (N12 * Q)) i j := by
        simp only [B, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]
      rw [h1]
      have h2 : (N12 * Q).col j = N12.mulVec (fun r => Q r j) := rfl
      have h3 : ∀ r : Fin ℓ, (N12 * Q) r j = 0 := fun r =>
        congrFun (hQker j (Finset.mem_filter.mp hj).2) r
      have h4 : (N21 * (N12 * Q)) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ => by rw [h3 r, mul_zero]
      rw [h4, mul_zero]
    have hadd : ((M + B) * Q) i j = (M * Q) i j + (B * Q) i j := by
      rw [Matrix.add_mul, Matrix.add_apply]
    rw [hadd, hBQ, add_zero]
  have hMQ_f : ∑ j : Fin k, ∑ i : Fin k, ((M * Q) i j) ^ 2 ≤ (cM * (k : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    change frobNormSq (M * Q) ≤ (cM * (k : ℝ)) ^ 2
    rw [frobNormSq_mul_orth M Q hQ]
    exact hMf
  have hBQ_f : ∑ j : Fin k, ∑ i : Fin k, ((B * Q) i j) ^ 2 ≤ (cB * (k : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    change frobNormSq (B * Q) ≤ (cB * (k : ℝ)) ^ 2
    rw [frobNormSq_mul_orth B Q hQ]
    exact hBf
  have hP1 : ∏ j ∈ S1, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 ≤
      ((cM * (k : ℝ)) ^ 2 / ((k - ℓ : ℕ) : ℝ)) ^ (k - ℓ) := by
    have heq : ∏ j ∈ S1, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 =
        ∏ j ∈ S1, ∑ i : Fin k, ((M * Q) i j) ^ 2 := Finset.prod_congr rfl hcol_M
    rw [heq]
    have ham := am_gm_finset S1 (fun j => ∑ i : Fin k, ((M * Q) i j) ^ 2)
      (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hcard1] at ham
    have hsum_le : ∑ j ∈ S1, ∑ i : Fin k, ((M * Q) i j) ^ 2 ≤ (cM * (k : ℝ)) ^ 2 :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hMQ_f
    have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
      have : 0 < k - ℓ := by omega
      exact_mod_cast this
    exact le_trans ham (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (le_of_lt hkl_pos))
      (div_le_div_of_nonneg_right hsum_le (le_of_lt hkl_pos)) _)
  let nm : Fin k → ℝ := fun j => Real.sqrt (∑ i : Fin k, ((M * Q) i j) ^ 2)
  let nb : Fin k → ℝ := fun j => Real.sqrt (∑ i : Fin k, ((B * Q) i j) ^ 2)
  have htri_col : ∀ j : Fin k,
      Real.sqrt (∑ i : Fin k, (((M + B) * Q) i j) ^ 2) ≤ nm j + nb j := by
    intro j
    have hsq : ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 ≤ (nm j + nb j) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin k => (M * Q) i j) (fun i : Fin k => (B * Q) i j)
      have hdot_le : ∑ i : Fin k, (M * Q) i j * (B * Q) i j ≤ nm j * nb j := by
        have h1 : (∑ i : Fin k, (M * Q) i j * (B * Q) i j) ^ 2 ≤ (nm j * nb j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hcs
        have hnn : 0 ≤ nm j * nb j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      have hexp : ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 =
          (nm j) ^ 2 + 2 * (∑ i : Fin k, (M * Q) i j * (B * Q) i j) + (nb j) ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.add_mul, Matrix.add_apply]
        ring
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
  have hP2_sqrt : ∏ j ∈ S2, Real.sqrt (∑ i : Fin k, (((M + B) * Q) i j) ^ 2) ≤
      ((cM + cB) * (k : ℝ) / Real.sqrt (ℓ : ℝ)) ^ ℓ := by
    have h1 : ∏ j ∈ S2, Real.sqrt (∑ i : Fin k, (((M + B) * Q) i j) ^ 2) ≤
        ∏ j ∈ S2, (nm j + nb j) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun j _ => htri_col j)
    have ham := am_gm_finset S2 (fun j => nm j + nb j)
      (fun j _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hcard2] at ham
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
    have hcs_m : ∑ j ∈ S2, nm j ≤ Real.sqrt (ℓ : ℝ) * (cM * (k : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S2 (fun _ => (1 : ℝ)) nm
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard2] at hcs
      have hnm_sq : ∑ j ∈ S2, (nm j) ^ 2 ≤ (cM * (k : ℝ)) ^ 2 := by
        have h2 : ∑ j ∈ S2, (nm j) ^ 2 = ∑ j ∈ S2, ∑ i : Fin k, ((M * Q) i j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h2]
        exact le_trans
          (Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          hMQ_f
      have hsq_le : (∑ j ∈ S2, nm j) ^ 2 ≤ (Real.sqrt (ℓ : ℝ) * (cM * (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hℓ_pos)]
        exact le_trans hcs (mul_le_mul_of_nonneg_left hnm_sq (le_of_lt hℓ_pos))
      have hnn : 0 ≤ Real.sqrt (ℓ : ℝ) * (cM * (k : ℝ)) := by positivity
      nlinarith
    have hcs_b : ∑ j ∈ S2, nb j ≤ Real.sqrt (ℓ : ℝ) * (cB * (k : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S2 (fun _ => (1 : ℝ)) nb
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard2] at hcs
      have hnb_sq : ∑ j ∈ S2, (nb j) ^ 2 ≤ (cB * (k : ℝ)) ^ 2 := by
        have h2 : ∑ j ∈ S2, (nb j) ^ 2 = ∑ j ∈ S2, ∑ i : Fin k, ((B * Q) i j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h2]
        exact le_trans
          (Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          hBQ_f
      have hsq_le : (∑ j ∈ S2, nb j) ^ 2 ≤ (Real.sqrt (ℓ : ℝ) * (cB * (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hℓ_pos)]
        exact le_trans hcs (mul_le_mul_of_nonneg_left hnb_sq (le_of_lt hℓ_pos))
      have hnn : 0 ≤ Real.sqrt (ℓ : ℝ) * (cB * (k : ℝ)) := by positivity
      nlinarith
    have havg : (∑ j ∈ S2, (nm j + nb j)) / (ℓ : ℝ) ≤ (cM + cB) * (k : ℝ) / Real.sqrt (ℓ : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hsum : ∑ j ∈ S2, nm j + ∑ j ∈ S2, nb j ≤ Real.sqrt (ℓ : ℝ) * ((cM + cB) * (k : ℝ)) := by
        linarith
      have hsq_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
      have heq : Real.sqrt (ℓ : ℝ) * ((cM + cB) * (k : ℝ)) / (ℓ : ℝ) =
          (cM + cB) * (k : ℝ) / Real.sqrt (ℓ : ℝ) := by
        have hsq : Real.sqrt (ℓ : ℝ) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (le_of_lt hℓ_pos)
        field_simp [ne_of_gt hℓ_pos, ne_of_gt hsq_pos]
        rw [hsq]; ring
      rw [← heq]
      exact div_le_div_of_nonneg_right hsum (le_of_lt hℓ_pos)
    exact le_trans h1 (le_trans ham (pow_le_pow_left₀
      (div_nonneg
        (Finset.sum_nonneg fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (le_of_lt hℓ_pos))
      havg _))
  have hP2 : ∏ j ∈ S2, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 ≤
      (((cM + cB) * (k : ℝ)) ^ 2 / (ℓ : ℝ)) ^ ℓ := by
    have hsq_eq : (∏ j ∈ S2, Real.sqrt (∑ i : Fin k, (((M + B) * Q) i j) ^ 2)) ^ 2 =
        ∏ j ∈ S2, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
    have h2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hP2_sqrt 2
    rw [hsq_eq, ← pow_mul, mul_comm ℓ 2, pow_mul, div_pow, Real.sq_sqrt (le_of_lt hℓ_pos)] at h2
    exact h2
  have htot_sq : ((M + B).det) ^ 2 ≤
      ((cM * (k : ℝ)) ^ 2 / ((k - ℓ : ℕ) : ℝ)) ^ (k - ℓ) *
      (((cM + cB) * (k : ℝ)) ^ 2 / (ℓ : ℝ)) ^ ℓ := by
    have hhad' : ((M + B).det) ^ 2 ≤
        (∏ j ∈ S1, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2) *
        (∏ j ∈ S2, ∑ i : Fin k, (((M + B) * Q) i j) ^ 2) := by
      rw [← Finset.prod_union hdisj, hunion]
      exact hhad
    exact le_trans hhad' (mul_le_mul hP1 hP2
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
    have : 0 < k - ℓ := by omega
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ0
  have hrhs_nn : 0 ≤ (k : ℝ) ^ k /
      (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
      cM ^ (k - ℓ) * (cM + cB) ^ ℓ := by positivity
  have hrhs_sq :
      ((k : ℝ) ^ k /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
        cM ^ (k - ℓ) * (cM + cB) ^ ℓ) ^ 2 =
      ((cM * (k : ℝ)) ^ 2 / ((k - ℓ : ℕ) : ℝ)) ^ (k - ℓ) *
      (((cM + cB) * (k : ℝ)) ^ 2 / (ℓ : ℝ)) ^ ℓ := by
    have hr1 : (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2)) ^ 2 =
        ((k - ℓ : ℕ) : ℝ) ^ (k - ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hkl_pos)]
      have hmul : (((k - ℓ : ℕ) : ℝ) / 2) * (2 : ℕ) = ((k - ℓ : ℕ) : ℝ) := by
        simp only [Nat.cast_ofNat]; ring
      rw [hmul, Real.rpow_natCast]
    have hr2 : ((ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) ^ 2 = (ℓ : ℝ) ^ ℓ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hℓ_pos)]
      have hmul : ((ℓ : ℝ) / 2) * (2 : ℕ) = (ℓ : ℝ) := by
        simp only [Nat.cast_ofNat]; ring
      rw [hmul, Real.rpow_natCast]
    have hk_split : (k : ℝ) ^ k = (k : ℝ) ^ (k - ℓ) * (k : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hℓk)]
    rw [mul_pow, mul_pow, div_pow, mul_pow, hr1, hr2, hk_split, mul_pow, div_pow, div_pow]
    have hp : ∀ (x : ℝ) (a : ℕ), (x ^ a) ^ 2 = (x ^ 2) ^ a := fun x a => by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hp, hp, hp, hp, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  have habs_sq : |(M + B).det| ^ 2 ≤
      ((k : ℝ) ^ k /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
        cM ^ (k - ℓ) * (cM + cB) ^ ℓ) ^ 2 := by
    rw [sq_abs, hrhs_sq]
    exact htot_sq
  nlinarith [abs_nonneg (M + B).det]

private lemma lead_congr {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n + 1) (h : a = b) :
    lead A a ha = lead A b hb := by
  subst h; rfl

private noncomputable def schurMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r k : ℕ) (hrk : r + k = n + 1) : Matrix (Fin k) (Fin k) ℝ :=
  let M11 : Matrix (Fin r) (Fin r) ℝ := A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let M12 : Matrix (Fin r) (Fin k) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (fun j => ⟨r + j.1, by omega⟩)
  let M21 : Matrix (Fin k) (Fin r) ℝ :=
    A.submatrix (fun i => ⟨r + i.1, by omega⟩) (Fin.castLE (by omega))
  let M22 : Matrix (Fin k) (Fin k) ℝ :=
    A.submatrix (fun i => ⟨r + i.1, by omega⟩) (fun j => ⟨r + j.1, by omega⟩)
  M22 - M21 * M11⁻¹ * M12

private lemma schurMat_props {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcp : CompletelyPivoted A) (r k : ℕ) (hk : 1 ≤ k) (hrk : r + k = n + 1) :
    (lead A r (by omega) * (schurMat A r k hrk).det = lead A (n + 1) le_rfl) ∧
    (∀ a b : Fin k,
      |schurMat A r k hrk a b| ≤ |lead A (r + 1) (by omega) / lead A r (by omega)|) := by
  let M11 : Matrix (Fin r) (Fin r) ℝ := A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let M12 : Matrix (Fin r) (Fin k) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (fun j => ⟨r + j.1, by omega⟩)
  let M21 : Matrix (Fin k) (Fin r) ℝ :=
    A.submatrix (fun i => ⟨r + i.1, by omega⟩) (Fin.castLE (by omega))
  let M22 : Matrix (Fin k) (Fin k) ℝ :=
    A.submatrix (fun i => ⟨r + i.1, by omega⟩) (fun j => ⟨r + j.1, by omega⟩)
  have hM11_det : M11.det = lead A r (by omega) := rfl
  have hM11_ne : M11.det ≠ 0 := hM11_det ▸ hcp.1 r (by omega)
  have : Invertible M11 := Matrix.invertibleOfIsUnitDet M11 (isUnit_iff_ne_zero.mpr hM11_ne)
  have hinv_eq : ⅟M11 = M11⁻¹ := by
    rw [Matrix.inv_eq_right_inv (mul_invOf_self M11)]
  have hschur_eq : schurMat A r k hrk = M22 - M21 * ⅟M11 * M12 := by
    simp only [schurMat, M11, M12, M21, M22, hinv_eq]
  constructor
  · let e : Fin r ⊕ Fin k ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr hrk)
    have hblk : A.submatrix e e = Matrix.fromBlocks M11 M12 M21 M22 := by
      ext x y
      cases x with
      | inl p =>
        cases y with
        | inl q =>
          rw [Matrix.fromBlocks_apply₁₁]
          simp only [Matrix.submatrix_apply, M11, e, Equiv.trans_apply,
            finSumFinEquiv_apply_left, finCongr_apply]
          exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
        | inr q =>
          rw [Matrix.fromBlocks_apply₁₂]
          simp only [Matrix.submatrix_apply, M12, e, Equiv.trans_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
          exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
      | inr p =>
        cases y with
        | inl q =>
          rw [Matrix.fromBlocks_apply₂₁]
          simp only [Matrix.submatrix_apply, M21, e, Equiv.trans_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply]
          exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
        | inr q =>
          rw [Matrix.fromBlocks_apply₂₂]
          simp only [Matrix.submatrix_apply, M22, e, Equiv.trans_apply,
            finSumFinEquiv_apply_right, finCongr_apply]
          exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
    have hdet1 : (A.submatrix e e).det = A.det := Matrix.det_submatrix_equiv_self e A
    have hdet2 : (A.submatrix e e).det = M11.det * (M22 - M21 * ⅟M11 * M12).det := by
      rw [hblk]
      exact Matrix.det_fromBlocks₁₁ M11 M12 M21 M22
    have hleadN : lead A (n + 1) le_rfl = A.det := by
      unfold lead
      have : Fin.castLE (le_rfl : n + 1 ≤ n + 1) = id := by funext i; exact Fin.ext rfl
      simp
    rw [hleadN, ← hdet1, hdet2, hM11_det, hschur_eq]
  · intro a b
    let i : Fin (n + 1) := ⟨r + a.1, by omega⟩
    let j : Fin (n + 1) := ⟨r + b.1, by omega⟩
    have hrn : r ≤ n := by omega
    let e1 : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
    let B12 : Matrix (Fin r) (Fin 1) ℝ := fun p _ => M12 p b
    let B21 : Matrix (Fin 1) (Fin r) ℝ := fun _ q => M21 a q
    let B22 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => M22 a b
    have hblk1 : (A.submatrix (border r hrn i) (border r hrn j)).submatrix e1 e1 =
        Matrix.fromBlocks M11 B12 B21 B22 := by
      ext x y
      cases x with
      | inl p =>
        cases y with
        | inl q =>
          rw [Matrix.fromBlocks_apply₁₁]
          simp only [Matrix.submatrix_apply, M11, e1, border,
            finSumFinEquiv_apply_left, Fin.val_castAdd, p.2, q.2, dite_true]
          exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
        | inr q =>
          have hnot : ¬ (r + q.1 < r) := by omega
          rw [Matrix.fromBlocks_apply₁₂]
          simp only [Matrix.submatrix_apply, B12, M12, e1, border,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
            Fin.val_natAdd, p.2, hnot, dite_true, dite_false, j]
          exact congrArg (fun t => A t _) (Fin.ext rfl)
      | inr p =>
        have hnotp : ¬ (r + p.1 < r) := by omega
        cases y with
        | inl q =>
          rw [Matrix.fromBlocks_apply₂₁]
          simp only [Matrix.submatrix_apply, B21, M21, e1, border,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
            Fin.val_natAdd, q.2, hnotp, dite_true, dite_false, i]
          exact congrArg (fun t => A _ t) (Fin.ext rfl)
        | inr q =>
          have hnotq : ¬ (r + q.1 < r) := by omega
          rw [Matrix.fromBlocks_apply₂₂]
          simp only [Matrix.submatrix_apply, B22, M22, e1, border,
            finSumFinEquiv_apply_right, Fin.val_natAdd, hnotp, hnotq, dite_false, i, j]
    have hdet_eq : bordered A r hrn i j = lead A r (by omega) * schurMat A r k hrk a b := by
      unfold bordered
      rw [← Matrix.det_submatrix_equiv_self e1, hblk1, Matrix.det_fromBlocks₁₁,
        hM11_det, Matrix.det_fin_one]
      congr 1
      rw [hschur_eq]
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      rfl
    have hcp_b := hcp.2 r hrn i j (by simp [i]) (by simp [j])
    rw [hdet_eq, abs_mul] at hcp_b
    have hlr_pos : 0 < |lead A r (by omega)| := abs_pos.mpr (hcp.1 r (by omega))
    rw [abs_div, le_div_iff₀ hlr_pos, mul_comm]
    exact hcp_b

private lemma schurMat_sub {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcp : CompletelyPivoted A) (r1 ℓ k : ℕ) (hr : r1 + ℓ + k = n + 1) :
    let S1 : Matrix (Fin (ℓ + k)) (Fin (ℓ + k)) ℝ := schurMat A r1 (ℓ + k) (by omega)
    let N11 : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      S1.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
    let N12 : Matrix (Fin ℓ) (Fin k) ℝ :=
      S1.submatrix (Fin.castLE (by omega)) (fun j => ⟨ℓ + j.1, by omega⟩)
    let N21 : Matrix (Fin k) (Fin ℓ) ℝ :=
      S1.submatrix (fun i => ⟨ℓ + i.1, by omega⟩) (Fin.castLE (by omega))
    let N22 : Matrix (Fin k) (Fin k) ℝ :=
      S1.submatrix (fun i => ⟨ℓ + i.1, by omega⟩) (fun j => ⟨ℓ + j.1, by omega⟩)
    schurMat A (r1 + ℓ) k hr = N22 - N21 * N11⁻¹ * N12 := by
  intro S1 N11 N12 N21 N22
  let P11 : Matrix (Fin r1) (Fin r1) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let P12 : Matrix (Fin r1) (Fin ℓ) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (fun j => ⟨r1 + j.1, by omega⟩)
  let P13 : Matrix (Fin r1) (Fin k) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (fun j => ⟨r1 + ℓ + j.1, by omega⟩)
  let P21 : Matrix (Fin ℓ) (Fin r1) ℝ :=
    A.submatrix (fun i => ⟨r1 + i.1, by omega⟩) (Fin.castLE (by omega))
  let P22 : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    A.submatrix (fun i => ⟨r1 + i.1, by omega⟩) (fun j => ⟨r1 + j.1, by omega⟩)
  let P23 : Matrix (Fin ℓ) (Fin k) ℝ :=
    A.submatrix (fun i => ⟨r1 + i.1, by omega⟩) (fun j => ⟨r1 + ℓ + j.1, by omega⟩)
  let P31 : Matrix (Fin k) (Fin r1) ℝ :=
    A.submatrix (fun i => ⟨r1 + ℓ + i.1, by omega⟩) (Fin.castLE (by omega))
  let P32 : Matrix (Fin k) (Fin ℓ) ℝ :=
    A.submatrix (fun i => ⟨r1 + ℓ + i.1, by omega⟩) (fun j => ⟨r1 + j.1, by omega⟩)
  let P33 : Matrix (Fin k) (Fin k) ℝ :=
    A.submatrix (fun i => ⟨r1 + ℓ + i.1, by omega⟩) (fun j => ⟨r1 + ℓ + j.1, by omega⟩)
  have hP11_ne : P11.det ≠ 0 := hcp.1 r1 (by omega)
  have : Invertible P11 := Matrix.invertibleOfIsUnitDet P11 (isUnit_iff_ne_zero.mpr hP11_ne)
  have hP11_inv : ⅟P11 = P11⁻¹ := by rw [Matrix.inv_eq_right_inv (mul_invOf_self P11)]
  have hN11 : N11 = P22 - P21 * ⅟P11 * P12 := by
    ext i j; simp [N11, S1, schurMat, P11, P12, P21, P22, hP11_inv, Matrix.mul_apply]
  have hN12 : N12 = P23 - P21 * ⅟P11 * P13 := by
    ext i j
    simp only [N12, S1, schurMat, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      P11, P13, P21, P23, hP11_inv]
    congr 1
    · congr 1; exact Fin.ext (by dsimp; omega)
    · refine Finset.sum_congr rfl fun q _ => ?_
      congr 2; exact Fin.ext (by dsimp; omega)
  have hN21 : N21 = P32 - P31 * ⅟P11 * P12 := by
    ext i j
    simp only [N21, S1, schurMat, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      P11, P12, P31, P32, hP11_inv]
    congr 1
    · congr 1; exact Fin.ext (by dsimp; omega)
    · refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 2; exact Fin.ext (by dsimp; omega)
  have hN22 : N22 = P33 - P31 * ⅟P11 * P13 := by
    ext i j
    simp only [N22, S1, schurMat, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      P11, P13, P31, P33, hP11_inv]
    congr 1
    · congr 1 <;> exact Fin.ext (by dsimp; omega)
    · refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        congr 2; exact Fin.ext (by dsimp; omega)
      · congr 1; exact Fin.ext (by dsimp; omega)
  let Q11 : Matrix (Fin (r1 + ℓ)) (Fin (r1 + ℓ)) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  have hQ11_ne : Q11.det ≠ 0 := hcp.1 (r1 + ℓ) (by omega)
  have : Invertible Q11 := Matrix.invertibleOfIsUnitDet Q11 (isUnit_iff_ne_zero.mpr hQ11_ne)
  have hQ11_inv : ⅟Q11 = Q11⁻¹ := by rw [Matrix.inv_eq_right_inv (mul_invOf_self Q11)]
  let e12 : Fin r1 ⊕ Fin ℓ ≃ Fin (r1 + ℓ) := finSumFinEquiv
  have hQ11_blk : Q11.submatrix e12 e12 = Matrix.fromBlocks P11 P12 P21 P22 := by
    ext x y
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        rw [Matrix.fromBlocks_apply₁₁]
        simp only [Matrix.submatrix_apply, Q11, P11, e12, finSumFinEquiv_apply_left]
        exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
      | inr q =>
        rw [Matrix.fromBlocks_apply₁₂]
        simp only [Matrix.submatrix_apply, Q11, P12, e12, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
    | inr p =>
      cases y with
      | inl q =>
        rw [Matrix.fromBlocks_apply₂₁]
        simp only [Matrix.submatrix_apply, Q11, P21, e12, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
      | inr q =>
        rw [Matrix.fromBlocks_apply₂₂]
        simp only [Matrix.submatrix_apply, Q11, P22, e12, finSumFinEquiv_apply_right]
        exact congrArg₂ A (Fin.ext rfl) (Fin.ext rfl)
  have hN11_ne : N11.det ≠ 0 := by
    have hdet := Matrix.det_fromBlocks₁₁ P11 P12 P21 P22
    rw [← hQ11_blk, Matrix.det_submatrix_equiv_self e12, ← hN11] at hdet
    intro h0
    rw [h0, mul_zero] at hdet
    exact hQ11_ne hdet
  have : Invertible N11 := Matrix.invertibleOfIsUnitDet N11 (isUnit_iff_ne_zero.mpr hN11_ne)
  have hN11_inv : ⅟N11 = N11⁻¹ := by rw [Matrix.inv_eq_right_inv (mul_invOf_self N11)]
  let Q12 : Matrix (Fin (r1 + ℓ)) (Fin k) ℝ :=
    A.submatrix (Fin.castLE (by omega)) (fun j => ⟨r1 + ℓ + j.1, by omega⟩)
  let Q21 : Matrix (Fin k) (Fin (r1 + ℓ)) ℝ :=
    A.submatrix (fun i => ⟨r1 + ℓ + i.1, by omega⟩) (Fin.castLE (by omega))
  let Xblk : Matrix (Fin r1 ⊕ Fin ℓ) (Fin k) ℝ :=
    fun x j => Sum.elim (fun i => (⅟P11 * (P13 - P12 * ⅟N11 * N12)) i j)
      (fun i => (⅟N11 * N12) i j) x
  let X : Matrix (Fin (r1 + ℓ)) (Fin k) ℝ := Xblk.submatrix e12.symm id
  have hQX : Q11 * X = Q12 := by
    have hmul_blk : (Q11.submatrix e12 e12) * Xblk = Q12.submatrix e12 id := by
      rw [hQ11_blk]
      have hQ12_blk : Q12.submatrix e12 id =
          fun x j => Sum.elim (fun i => P13 i j) (fun i => P23 i j) x := by
        ext x j
        cases x with
        | inl p =>
          simp only [Matrix.submatrix_apply, id_eq, Sum.elim_inl, Q12, P13, e12,
            finSumFinEquiv_apply_left]
          exact congrArg (fun t => A t _) (Fin.ext rfl)
        | inr p =>
          simp only [Matrix.submatrix_apply, id_eq, Sum.elim_inr, Q12, P23, e12,
            finSumFinEquiv_apply_right]
          exact congrArg (fun t => A t _) (Fin.ext rfl)
      rw [hQ12_blk]
      ext x j
      cases x with
      | inl i =>
        have h1 : (Matrix.fromBlocks P11 P12 P21 P22 * Xblk) (Sum.inl i) j =
            (P11 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P12 * (⅟N11 * N12)) i j := by
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
            Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Xblk,
            Sum.elim_inl, Sum.elim_inr]
        rw [h1]
        have h2 : P11 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P12 * (⅟N11 * N12) = P13 := by
          rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul, Matrix.mul_assoc]
          abel
        rw [h2]; rfl
      | inr i =>
        have h1 : (Matrix.fromBlocks P11 P12 P21 P22 * Xblk) (Sum.inr i) j =
            (P21 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P22 * (⅟N11 * N12)) i j := by
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply,
            Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Xblk,
            Sum.elim_inl, Sum.elim_inr]
        rw [h1]
        have h2 : P21 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P22 * (⅟N11 * N12) = P23 := by
          calc
            P21 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P22 * (⅟N11 * N12)
              = P21 * ⅟P11 * P13 + (P22 - P21 * ⅟P11 * P12) * (⅟N11 * N12) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
                abel
            _ = P21 * ⅟P11 * P13 + N11 * ⅟N11 * N12 := by rw [← hN11, ← Matrix.mul_assoc]
            _ = P21 * ⅟P11 * P13 + (P23 - P21 * ⅟P11 * P13) := by
                rw [mul_invOf_self, Matrix.one_mul, hN12]
            _ = P23 := by abel
        rw [h2]; rfl
    ext i j
    have hthis := congrFun (congrFun hmul_blk (e12.symm i)) j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] at hthis ⊢
    rw [← hthis]
    rw [← Equiv.sum_comp e12 (fun t => Q11 i t * X t j)]
    refine Finset.sum_congr rfl fun x _ => by simp [X]
  have hinvQ12 : Q11⁻¹ * Q12 = X := by
    rw [← hQ11_inv, ← hQX, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  change P33 - Q21 * Q11⁻¹ * Q12 = N22 - N21 * N11⁻¹ * N12
  rw [Matrix.mul_assoc, hinvQ12, ← hN11_inv]
  have hQ21X : Q21 * X = P31 * (⅟P11 * (P13 - P12 * ⅟N11 * N12)) + P32 * (⅟N11 * N12) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hcomp := (Equiv.sum_comp e12 fun t => Q21 i t * X t j).symm
    rw [hcomp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : Q21 i (e12 (Sum.inl p)) = P31 i p := by
        simp only [Q21, P31, Matrix.submatrix_apply]
        exact congrArg (fun t => A _ t) (Fin.ext (by simp [e12, finSumFinEquiv]))
      have h2 : X (e12 (Sum.inl p)) j = (⅟P11 * (P13 - P12 * ⅟N11 * N12)) p j := by
        change Xblk (e12.symm (e12 (Sum.inl p))) j = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : Q21 i (e12 (Sum.inr q)) = P32 i q := by
        simp only [Q21, P32, Matrix.submatrix_apply]
        exact congrArg (fun t => A _ t) (Fin.ext (by simp [e12, finSumFinEquiv]))
      have h2 : X (e12 (Sum.inr q)) j = (⅟N11 * N12) q j := by
        change Xblk (e12.symm (e12 (Sum.inr q))) j = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [h1, h2]
  rw [hQ21X, hN22, hN21]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private lemma pivot_wilkinson_constraint {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcp : CompletelyPivoted A) (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) :
    let p : ℕ → ℝ := fun i =>
      if hi : 1 ≤ i ∧ i ≤ n + 1 then
        |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
      else 1
    ∏ i ∈ Finset.Icc 1 k, p i ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k := by
  intro p
  let r : ℕ := n + 1 - k
  have hrk : r + k = n + 1 := by omega
  rcases schurMat_props A hcp r k hk1 hrk with ⟨hdet, hentry⟩
  have hprod_eq : ∏ i ∈ Finset.Icc 1 k, p i =
      |lead A (n + 1) le_rfl / lead A r (by omega)| := by
    have hrec : ∀ m : ℕ, (hm : m ≤ k) →
        ∏ i ∈ Finset.Icc 1 m, p i =
          |lead A (n + 1) le_rfl / lead A (n + 1 - m) (by omega)| := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [div_self (hcp.1 (n + 1) le_rfl)]
      | succ m ih =>
        intro hm
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.prod_insert hnot, ih (by omega)]
        have hpm : p (m + 1) =
            |lead A (n + 1 - m) (by omega) / lead A (n + 1 - (m + 1)) (by omega)| := by
          have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ n + 1 := by omega
          simp only [p, hcond, and_self, dite_true]
          have heq : n + 1 - (m + 1) + 1 = n + 1 - m := by omega
          congr 2
          exact lead_congr A _ _ heq
        rw [hpm, ← abs_mul]
        congr 1
        have hne : lead A (n + 1 - m) (by omega) ≠ 0 := hcp.1 (n + 1 - m) (by omega)
        field_simp [hne]
    exact hrec k le_rfl
  have hschur_det : |(schurMat A r k hrk).det| = ∏ i ∈ Finset.Icc 1 k, p i := by
    rw [hprod_eq]
    have hne : lead A r (by omega) ≠ 0 := hcp.1 r (by omega)
    rw [← hdet, mul_div_cancel_left₀ _ hne]
  have hpk : p k = |lead A (r + 1) (by omega) / lead A r (by omega)| := by
    have hcond : 1 ≤ k ∧ k ≤ n + 1 := ⟨hk1, hkN⟩
    simp only [p, hcond, and_self, dite_true]
    have heq : n + 1 - k = r := rfl
    simp only [heq]
  have hhad := hadamard_sq (schurMat A r k hrk)
  have hcol_le : ∀ j : Fin k, ∑ i : Fin k, (schurMat A r k hrk i j) ^ 2 ≤ (k : ℝ) * (p k) ^ 2 := by
    intro j
    calc
      ∑ i : Fin k, (schurMat A r k hrk i j) ^ 2 ≤ ∑ _i : Fin k, (p k) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |schurMat A r k hrk i j| ≤ p k := hpk ▸ hentry i j
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      _ = (k : ℝ) * (p k) ^ 2 := by simp
  have hprod_le : (∏ j : Fin k, ∑ i : Fin k, (schurMat A r k hrk i j) ^ 2) ≤
      ((k : ℝ) * (p k) ^ 2) ^ k := by
    calc
      ∏ j : Fin k, ∑ i : Fin k, (schurMat A r k hrk i j) ^ 2
        ≤ ∏ _j : Fin k, ((k : ℝ) * (p k) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun j _ => hcol_le j)
      _ = ((k : ℝ) * (p k) ^ 2) ^ k := by simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hpk_nn : 0 ≤ p k := by rw [hpk]; exact abs_nonneg _
  have hsq_rhs : ((k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k) ^ 2 = ((k : ℝ) * (p k) ^ 2) ^ k := by
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul (le_of_lt hk_pos)]
    have hmul : ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) := by simp only [Nat.cast_ofNat]; ring
    rw [hmul, Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hsq : (∏ i ∈ Finset.Icc 1 k, p i) ^ 2 ≤ ((k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k) ^ 2 := by
    rw [← hschur_det, sq_abs, hsq_rhs]
    exact le_trans hhad hprod_le
  have hlhs_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 k, p i := by rw [← hschur_det]; exact abs_nonneg _
  have hrhs_nn : 0 ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k := by positivity
  nlinarith

private lemma pivot_improved_constraint {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcp : CompletelyPivoted A) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < k) (hklN : k + ℓ ≤ n + 1) :
    let p : ℕ → ℝ := fun i =>
      if hi : 1 ≤ i ∧ i ≤ n + 1 then
        |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
      else 1
    ∏ i ∈ Finset.Icc 1 k, p i ≤
      (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by
  intro p
  let r1 : ℕ := n + 1 - (k + ℓ)
  have hr : r1 + ℓ + k = n + 1 := by omega
  have hr2 : r1 + ℓ = n + 1 - k := by omega
  let S1 : Matrix (Fin (ℓ + k)) (Fin (ℓ + k)) ℝ := schurMat A r1 (ℓ + k) (by omega)
  let N11 : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    S1.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  let N12 : Matrix (Fin ℓ) (Fin k) ℝ :=
    S1.submatrix (Fin.castLE (by omega)) (fun j => ⟨ℓ + j.1, by omega⟩)
  let N21 : Matrix (Fin k) (Fin ℓ) ℝ :=
    S1.submatrix (fun i => ⟨ℓ + i.1, by omega⟩) (Fin.castLE (by omega))
  let N22 : Matrix (Fin k) (Fin k) ℝ :=
    S1.submatrix (fun i => ⟨ℓ + i.1, by omega⟩) (fun j => ⟨ℓ + j.1, by omega⟩)
  have hsub := schurMat_sub A hcp r1 ℓ k hr
  dsimp only at hsub
  let X : Matrix (Fin k) (Fin k) ℝ := N22
  let Y : Matrix (Fin k) (Fin k) ℝ := N21 * N11⁻¹ * N12
  have hAk_eq : schurMat A (r1 + ℓ) k hr = X - Y := hsub
  rcases schurMat_props A hcp (r1 + ℓ) k (by omega) hr with ⟨hdet_k, hentry_k⟩
  rcases schurMat_props A hcp r1 (ℓ + k) (by omega) (by omega) with ⟨_, hentry_kl⟩
  have hpk : p k = |lead A (r1 + ℓ + 1) (by omega) / lead A (r1 + ℓ) (by omega)| := by
    have hc : 1 ≤ k ∧ k ≤ n + 1 := by omega
    simp only [p, hc, and_self, dite_true]
    congr 2 <;> exact lead_congr A _ _ (by omega)
  have hpkl : p (k + ℓ) = |lead A (r1 + 1) (by omega) / lead A r1 (by omega)| := by
    have hc : 1 ≤ k + ℓ ∧ k + ℓ ≤ n + 1 := by omega
    simp only [p, hc, and_self, dite_true]
    rfl
  have hpk_nn : 0 ≤ p k := by rw [hpk]; exact abs_nonneg _
  have hpkl_nn : 0 ≤ p (k + ℓ) := by rw [hpkl]; exact abs_nonneg _
  have hXf : frobNormSq X ≤ (p (k + ℓ) * (k : ℝ)) ^ 2 := by
    unfold frobNormSq
    calc
      ∑ i : Fin k, ∑ j : Fin k, (X i j) ^ 2 ≤ ∑ _i : Fin k, ∑ _j : Fin k, (p (k + ℓ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |X i j| ≤ p (k + ℓ) := by
          rw [hpkl]
          exact hentry_kl ⟨ℓ + i.1, by omega⟩ ⟨ℓ + j.1, by omega⟩
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      _ = (p (k + ℓ) * (k : ℝ)) ^ 2 := by simp [mul_pow]; ring
  have hXYf : frobNormSq (X - Y) ≤ (p k * (k : ℝ)) ^ 2 := by
    rw [← hAk_eq]
    unfold frobNormSq
    calc
      ∑ i : Fin k, ∑ j : Fin k, (schurMat A (r1 + ℓ) k hr i j) ^ 2
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, (p k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : |schurMat A (r1 + ℓ) k hr i j| ≤ p k := hpk ▸ hentry_k i j
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
      _ = (p k * (k : ℝ)) ^ 2 := by simp [mul_pow]; ring
  let ipXY : ℝ := ∑ i : Fin k, ∑ j : Fin k, X i j * Y i j
  let tproj : ℝ := if frobNormSq Y = 0 then 0 else ipXY / frobNormSq Y
  let M : Matrix (Fin k) (Fin k) ℝ := X - tproj • Y
  let s : ℝ := -(1 - tproj)
  have hsplit : schurMat A (r1 + ℓ) k hr = M + s • ((N21 * N11⁻¹) * N12) := by
    rw [hAk_eq]
    ext i j
    simp only [M, s, Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hMf : frobNormSq M ≤ (p (k + ℓ) * (k : ℝ)) ^ 2 := by
    have hM_le_X : frobNormSq M ≤ frobNormSq X := by
      have hexp : frobNormSq M =
          frobNormSq X - 2 * tproj * ipXY + tproj ^ 2 * frobNormSq Y := by
        unfold frobNormSq ipXY
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp]
      by_cases hY0 : frobNormSq Y = 0
      · simp [tproj, hY0]
      · have hYpos : 0 < frobNormSq Y :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Ne.symm hY0)
        simp only [tproj, hY0, ite_false]
        have hcalc : -(2 * (ipXY / frobNormSq Y) * ipXY) +
            (ipXY / frobNormSq Y) ^ 2 * frobNormSq Y = -(ipXY ^ 2 / frobNormSq Y) := by
          field_simp [hY0]; ring
        have hnn : 0 ≤ ipXY ^ 2 / frobNormSq Y := div_nonneg (sq_nonneg _) (le_of_lt hYpos)
        linarith
    exact le_trans hM_le_X hXf
  have hBf : frobNormSq (s • ((N21 * N11⁻¹) * N12)) ≤ (p k * (k : ℝ)) ^ 2 := by
    have hB_le_XY : frobNormSq (s • ((N21 * N11⁻¹) * N12)) ≤ frobNormSq (X - Y) := by
      have h1 : frobNormSq (s • ((N21 * N11⁻¹) * N12)) = (1 - tproj) ^ 2 * frobNormSq Y := by
        unfold frobNormSq
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [s, Y, Matrix.smul_apply, smul_eq_mul]; ring
      have h2 : frobNormSq (X - Y) = frobNormSq X - 2 * ipXY + frobNormSq Y := by
        unfold frobNormSq ipXY
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.sub_apply]; ring
      rw [h1, h2]
      by_cases hY0 : frobNormSq Y = 0
      · have hYzero : ∀ i j : Fin k, Y i j = 0 := by
          intro i j
          have hle1 : (Y i j) ^ 2 ≤ ∑ b : Fin k, (Y i b) ^ 2 :=
            Finset.single_le_sum (f := fun b => (Y i b) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have hle2 : ∑ b : Fin k, (Y i b) ^ 2 ≤ frobNormSq Y :=
            Finset.single_le_sum (f := fun a => ∑ b : Fin k, (Y a b) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
        have hip0 : ipXY = 0 := by
          unfold ipXY
          exact Finset.sum_eq_zero fun i _ =>
            Finset.sum_eq_zero fun j _ => by rw [hYzero i j, mul_zero]
        rw [hY0, hip0]
        have hXnn : 0 ≤ frobNormSq X :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      · have hYpos : 0 < frobNormSq Y :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Ne.symm hY0)
        have hcs : ipXY ^ 2 ≤ frobNormSq X * frobNormSq Y := by
          let f1 : Fin k × Fin k → ℝ := fun q => X q.1 q.2
          let f2 : Fin k × Fin k → ℝ := fun q => Y q.1 q.2
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k)) f1 f2
          simpa only [Fintype.sum_prod_type, f1, f2, ipXY, frobNormSq] using h
        simp only [tproj, hY0, ite_false]
        have hcalc : (1 - ipXY / frobNormSq Y) ^ 2 * frobNormSq Y =
            frobNormSq Y - 2 * ipXY + ipXY ^ 2 / frobNormSq Y := by
          field_simp [hY0]; ring
        rw [hcalc]
        have hdiv : ipXY ^ 2 / frobNormSq Y ≤ frobNormSq X := (div_le_iff₀ hYpos).mpr hcs
        linarith
    exact le_trans hB_le_XY hXYf
  have hgh := generalized_hadamard hℓ1 hℓk M (N21 * N11⁻¹) N12 s (p (k + ℓ)) (p k)
    hpkl_nn hpk_nn hMf hBf
  rw [← hsplit] at hgh
  have hprod_eq : ∏ i ∈ Finset.Icc 1 k, p i = |(schurMat A (r1 + ℓ) k hr).det| := by
    have hrec : ∀ m : ℕ, (hm : m ≤ k) →
        ∏ i ∈ Finset.Icc 1 m, p i =
          |lead A (n + 1) le_rfl / lead A (n + 1 - m) (by omega)| := by
      intro m
      induction m with
      | zero => intro _; simp [div_self (hcp.1 (n + 1) le_rfl)]
      | succ m ih =>
        intro hm
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.prod_insert hnot, ih (by omega)]
        have hpm : p (m + 1) =
            |lead A (n + 1 - m) (by omega) / lead A (n + 1 - (m + 1)) (by omega)| := by
          have hc : 1 ≤ m + 1 ∧ m + 1 ≤ n + 1 := by omega
          simp only [p, hc, and_self, dite_true]
          congr 2; exact lead_congr A _ _ (by omega)
        rw [hpm, ← abs_mul]
        congr 1
        have hne : lead A (n + 1 - m) (by omega) ≠ 0 := hcp.1 (n + 1 - m) (by omega)
        field_simp [hne]
    rw [hrec k le_rfl]
    have hne : lead A (r1 + ℓ) (by omega) ≠ 0 := hcp.1 (r1 + ℓ) (by omega)
    have hr2_lead : lead A (n + 1 - k) (by omega) = lead A (r1 + ℓ) (by omega) :=
      lead_congr A _ _ (by omega)
    rw [hr2_lead, ← hdet_k, mul_div_cancel_left₀ _ hne]
  rw [hprod_eq]
  have hrhs_eq :
      (k : ℝ) ^ k /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
        (p (k + ℓ)) ^ (k - ℓ) * (p (k + ℓ) + p k) ^ ℓ =
      (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    rw [add_comm (p (k + ℓ)) (p k)]
    ring
  linarith [hgh]

private lemma binary_entropy_rpow_le_sqrt_two {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) ≤ Real.sqrt 2 := by
  have h1t : 0 < 1 - t := by linarith
  have hlhs_pos : 0 < (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) := by positivity
  have hlog : Real.log ((1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2)) ≤
      Real.log (Real.sqrt 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_sqrt (by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * t) by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - t)) by positivity)
    have hl1 : Real.log (1 / (2 * t)) = Real.log (1 / t) - Real.log 2 := by
      have : (1 : ℝ) / (2 * t) = (1 / t) / 2 := by ring
      rw [this, Real.log_div (by positivity) (by norm_num)]
    have hl2 : Real.log (1 / (2 * (1 - t))) = Real.log (1 / (1 - t)) - Real.log 2 := by
      have : (1 : ℝ) / (2 * (1 - t)) = (1 / (1 - t)) / 2 := by
        field_simp [ne_of_gt h1t]
      rw [this, Real.log_div (by positivity) (by norm_num)]
    rw [hl1] at h1
    rw [hl2] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt ht0)
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt h1t)
    have hc1 : t * (1 / (2 * t) - 1) = 1 / 2 - t := by field_simp [ne_of_gt ht0]
    have hc2 : (1 - t) * (1 / (2 * (1 - t)) - 1) = 1 / 2 - (1 - t) := by
      field_simp [ne_of_gt h1t]
    linarith
  exact (Real.log_le_log_iff hlhs_pos (Real.sqrt_pos.mpr (by norm_num))).mp hlog

private lemma rescue_factor_le {t : ℝ} (ht_lo : (41 : ℝ) / 100 ≤ t) (ht_hi : t ≤ (42 : ℝ) / 100) :
    (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ t ≤ Real.sqrt (11 / 8) := by
  have ht0 : 0 < t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hexp_ge : (5 : ℝ) / 3 ≤ 1 / (1 - t) := by
    rw [div_le_div_iff₀ (by norm_num) h1t_pos]
    linarith
  have hbase_le : (2 : ℝ) / Real.sqrt 11 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (2 : ℝ) ^ 2 ≤ (Real.sqrt 11) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 11]
  have hbase_pos : 0 < (2 : ℝ) / Real.sqrt 11 := by positivity
  have hr_pow : ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t)) ≤ ((4 : ℝ) / 11) ^ ((5 : ℝ) / 6) := by
    have h1 : ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t)) ≤
        ((2 : ℝ) / Real.sqrt 11) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hexp_ge
    have h2 : ((2 : ℝ) / Real.sqrt 11) ^ ((5 : ℝ) / 3) = ((4 : ℝ) / 11) ^ ((5 : ℝ) / 6) := by
      have hsq : ((2 : ℝ) / Real.sqrt 11) ^ (2 : ℝ) = (4 : ℝ) / 11 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      rw [← hsq, ← Real.rpow_mul (le_of_lt hbase_pos)]
      congr 1; norm_num
    linarith
  have h44 : ((4 : ℝ) / 11) ^ ((5 : ℝ) / 6) ≤ (44 : ℝ) / 100 := by
    have h6 : (((4 : ℝ) / 11) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) ≤ ((44 : ℝ) / 100) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast (((4 : ℝ) / 11) ^ ((5 : ℝ) / 6)) 6,
        ← Real.rpow_mul (by norm_num)]
      have hmul : ((5 : ℝ) / 6) * (6 : ℕ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [hmul, Real.rpow_natCast]
      norm_num
    have hnn1 : 0 ≤ ((4 : ℝ) / 11) ^ ((5 : ℝ) / 6) := by positivity
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 6 ≠ 0)
    linarith
  have hstep1 : (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ t ≤
      ((144 : ℝ) / 100) ^ ((42 : ℝ) / 100) := by
    have hbase : 1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t)) ≤ (144 : ℝ) / 100 := by linarith
    calc
      (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ t
        ≤ ((144 : ℝ) / 100) ^ t :=
          Real.rpow_le_rpow (by positivity) hbase (le_of_lt ht0)
      _ ≤ ((144 : ℝ) / 100) ^ ((42 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_hi
  have hstep2 : ((144 : ℝ) / 100) ^ ((42 : ℝ) / 100) ≤ Real.sqrt (11 / 8) := by
    have h42_le : ((144 : ℝ) / 100) ^ ((42 : ℝ) / 100) ≤ ((144 : ℝ) / 100) ^ ((3 : ℝ) / 7) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h14 : (((144 : ℝ) / 100) ^ ((3 : ℝ) / 7)) ^ (14 : ℕ) ≤
        (Real.sqrt (11 / 8)) ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast (((144 : ℝ) / 100) ^ ((3 : ℝ) / 7)) 14,
        ← Real.rpow_mul (by norm_num)]
      have hmul : ((3 : ℝ) / 7) * (14 : ℕ) = ((6 : ℕ) : ℝ) := by norm_num
      rw [hmul, Real.rpow_natCast]
      have hsq : (Real.sqrt (11 / 8)) ^ (14 : ℕ) = ((11 : ℝ) / 8) ^ (7 : ℕ) := by
        rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [hsq]
      norm_num
    have hle37 : ((144 : ℝ) / 100) ^ ((3 : ℝ) / 7) ≤ Real.sqrt (11 / 8) := by
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 14 ≠ 0)
      linarith
    exact le_trans h42_le hle37
  exact le_trans hstep1 hstep2

private lemma pivot_linear_constraint {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcp : CompletelyPivoted A) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < k) (hklN : k + ℓ ≤ n + 1)
    (ht_lo : (41 : ℝ) / 100 ≤ (ℓ : ℝ) / (k : ℝ))
    (ht_hi : (ℓ : ℝ) / (k : ℝ) ≤ (42 : ℝ) / 100) :
    let q : ℕ → ℝ := fun i =>
      if hi : 1 ≤ i ∧ i ≤ n + 1 then
        Real.log |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
      else 0
    ∑ i ∈ Finset.Icc 1 k, q i ≤
      ((k : ℝ) / 2) * Real.log (((11 : ℝ) / 4) * (k : ℝ)) +
        ((k - ℓ : ℕ) : ℝ) * q (k + ℓ) + (ℓ : ℝ) * q k := by
  intro q
  let p : ℕ → ℝ := fun i =>
    if hi : 1 ≤ i ∧ i ≤ n + 1 then
      |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
    else 1
  have hp_pos : ∀ i : ℕ, 0 < p i := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ n + 1
    · simp only [p, hi]
      exact abs_pos.mpr (div_ne_zero (hcp.1 _ _) (hcp.1 _ _))
    · simp [p, hi]
  have hq_eq : ∀ i, 1 ≤ i → i ≤ n + 1 → q i = Real.log (p i) := by
    intro i hi1 hi2
    have hc : 1 ≤ i ∧ i ≤ n + 1 := ⟨hi1, hi2⟩
    simp [q, p, hc]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
    have : 0 < k - ℓ := by omega
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hprod_bound : ∏ i ∈ Finset.Icc 1 k, p i ≤
      (((11 : ℝ) / 4) * (k : ℝ)) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
    by_cases hcase : p k ≤ (Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * p (k + ℓ)
    · have hw := pivot_wilkinson_constraint A hcp k (by omega) (by omega)
      dsimp only at hw
      have hpow_le : (p k) ^ (k - ℓ) ≤ ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) := by
        have h1 := pow_le_pow_left₀ (le_of_lt (hp_pos k)) hcase (k - ℓ)
        rw [mul_pow, ← Real.rpow_natCast ((Real.sqrt 11 / 2) ^ _) (k - ℓ),
          ← Real.rpow_mul (by positivity)] at h1
        have hexp : ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * ((k - ℓ : ℕ) : ℝ) = (k : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hkl_pos)
        rw [hexp] at h1
        have hbase : (Real.sqrt 11 / 2) ^ (k : ℝ) = ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) := by
          have hsq : (Real.sqrt 11 / 2) ^ (2 : ℝ) = (11 : ℝ) / 4 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
              Real.sq_sqrt (by norm_num)]
            norm_num
          rw [← hsq, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rwa [hbase] at h1
      have hsplit : (p k) ^ k = (p k) ^ (k - ℓ) * (p k) ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hℓk)]
      rw [hsplit] at hw
      rw [Real.mul_rpow (by norm_num) (le_of_lt hk_pos)]
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (le_of_lt (hp_pos k)) ℓ))
        (Real.rpow_nonneg (le_of_lt hk_pos) ((k : ℝ) / 2))
      calc
        ∏ i ∈ Finset.Icc 1 k, p i ≤ (k : ℝ) ^ ((k : ℝ) / 2) * ((p k) ^ (k - ℓ) * (p k) ^ ℓ) := hw
        _ ≤ (k : ℝ) ^ ((k : ℝ) / 2) *
            (((11 : ℝ) / 4) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ) := h2
        _ = ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) *
            (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by ring
    · push Not at hcase
      have himp := pivot_improved_constraint A hcp k ℓ hℓ1 hℓk hklN
      dsimp only at himp
      let t : ℝ := (ℓ : ℝ) / (k : ℝ)
      have ht0 : 0 < t := div_pos hℓ_pos hk_pos
      have ht1 : t < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hℓk)
      have h1t_eq : 1 - t = ((k - ℓ : ℕ) : ℝ) / (k : ℝ) := by
        have hsub : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := by
          have : (k - ℓ) + ℓ = k := Nat.sub_add_cancel (le_of_lt hℓk)
          have h1 : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by exact_mod_cast this
          linarith
        simp only [t, hsub]
        field_simp [ne_of_gt hk_pos]
      have hratio_le : p (k + ℓ) / p k ≤ ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t)) := by
        have h1 : (p (k + ℓ) / p k) * (Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (hp_pos k)]
          linarith
        have hinv : ((Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)))⁻¹ =
            ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t)) := by
          rw [← Real.inv_rpow (by positivity), inv_div, h1t_eq, one_div_div]
        have hpos_r : 0 < (Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) := by positivity
        rw [← hinv, ← one_div]
        exact (le_div_iff₀ hpos_r).mpr h1
      have hratio_nn : 0 ≤ 1 + p (k + ℓ) / p k :=
        add_nonneg zero_le_one (div_nonneg (le_of_lt (hp_pos (k + ℓ))) (le_of_lt (hp_pos k)))
      have hsum_le : (p k + p (k + ℓ)) ^ ℓ ≤
          (p k) ^ ℓ * (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ ℓ := by
        have h1 : p k + p (k + ℓ) = p k * (1 + p (k + ℓ) / p k) := by
          field_simp [ne_of_gt (hp_pos k)]
        rw [h1, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hratio_nn (by linarith) ℓ)
          (pow_nonneg (le_of_lt (hp_pos k)) ℓ)
      have hent := binary_entropy_rpow_le_sqrt_two ht0 ht1
      have hres := rescue_factor_le ht_lo ht_hi
      have hcomb_t : (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) *
          (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ t ≤ Real.sqrt ((11 : ℝ) / 4) := by
        have hmul := mul_le_mul hent hres (by positivity) (Real.sqrt_nonneg 2)
        have hsq : Real.sqrt 2 * Real.sqrt (11 / 8) = Real.sqrt ((11 : ℝ) / 4) := by
          rw [← Real.sqrt_mul (by norm_num)]
          congr 1; norm_num
        linarith
      have hcomb_k := Real.rpow_le_rpow (by positivity) hcomb_t (le_of_lt hk_pos)
      have hlhs_k :
          ((1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) *
            (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ t) ^ (k : ℝ) =
          (k : ℝ) ^ ((k : ℝ) / 2) *
            (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ ℓ /
            (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        have ht_k : t * (k : ℝ) = (ℓ : ℝ) := div_mul_cancel₀ _ (ne_of_gt hk_pos)
        have ht2_k : (t / 2) * (k : ℝ) = (ℓ : ℝ) / 2 := by
          simp only [t]; field_simp [ne_of_gt hk_pos]
        have h1t2_k : ((1 - t) / 2) * (k : ℝ) = ((k - ℓ : ℕ) : ℝ) / 2 := by
          rw [h1t_eq]; field_simp [ne_of_gt hk_pos]
        rw [ht_k, ht2_k, h1t2_k, Real.rpow_natCast]
        have h1 : (1 / t) ^ ((ℓ : ℝ) / 2) = (k : ℝ) ^ ((ℓ : ℝ) / 2) / (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) := by
          simp only [t, one_div_div]
          exact Real.div_rpow (le_of_lt hk_pos) (le_of_lt hℓ_pos) _
        have h2 : (1 / (1 - t)) ^ (((k - ℓ : ℕ) : ℝ) / 2) =
            (k : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) /
              ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) := by
          rw [h1t_eq, one_div_div]
          exact Real.div_rpow (le_of_lt hk_pos) (le_of_lt hkl_pos) _
        rw [h1, h2]
        have hk_add : (k : ℝ) ^ ((ℓ : ℝ) / 2) * (k : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) =
            (k : ℝ) ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos]
          congr 1
          have hsub : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (le_of_lt hℓk)
          linarith
        have hne1 : ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) ≠ 0 := by positivity
        have hne2 : (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) ≠ 0 := by positivity
        field_simp [hne1, hne2]
        linarith
      have hrhs_k : (Real.sqrt ((11 : ℝ) / 4)) ^ (k : ℝ) = ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hlhs_k, hrhs_k] at hcomb_k
      have hk_split : (k : ℝ) ^ k = (k : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos]
        have : (k : ℝ) / 2 + (k : ℝ) / 2 = ((k : ℕ) : ℝ) := by ring
        rw [this, Real.rpow_natCast]
      have hden_pos : 0 < ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) *
          (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) := by positivity
      have hpk_pos : 0 < p k := hp_pos k
      have hpkl_pos : 0 < p (k + ℓ) := hp_pos (k + ℓ)
      calc
        ∏ i ∈ Finset.Icc 1 k, p i
          ≤ (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ /
              (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := himp
        _ ≤ (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) *
              ((p k) ^ ℓ * (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ ℓ) /
              (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (le_of_lt hden_pos)
        _ = (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ *
              ((k : ℝ) ^ ((k : ℝ) / 2) *
                (1 + ((2 : ℝ) / Real.sqrt 11) ^ (1 / (1 - t))) ^ ℓ /
                (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2))) := by
            rw [hk_split]; ring
        _ ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ *
              ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hcomb_k (by positivity)
        _ = (((11 : ℝ) / 4) * (k : ℝ)) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hk_pos)]; ring
  have hpk_pos : 0 < p k := hp_pos k
  have hpkl_pos : 0 < p (k + ℓ) := hp_pos (k + ℓ)
  have hlog := (Real.log_le_log_iff (Finset.prod_pos fun i _ => hp_pos i) (by positivity)).mpr
    hprod_bound
  have hlhs_log : Real.log (∏ i ∈ Finset.Icc 1 k, p i) = ∑ i ∈ Finset.Icc 1 k, q i := by
    rw [Real.log_prod (fun i _ => ne_of_gt (hp_pos i))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    exact (hq_eq i hi'.1 (by omega)).symm
  have hrhs_log :
      Real.log ((((11 : ℝ) / 4) * (k : ℝ)) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ) =
      ((k : ℝ) / 2) * Real.log (((11 : ℝ) / 4) * (k : ℝ)) +
        ((k - ℓ : ℕ) : ℝ) * q (k + ℓ) + (ℓ : ℝ) * q k := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_pow, Real.log_pow,
      hq_eq (k + ℓ) (by omega) hklN, hq_eq k (by omega) (by omega)]
  linarith

private lemma wilkinson_duality {N : ℕ} (q : ℕ → ℝ)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∑ i ∈ Finset.Icc 1 k, q i ≤ ((k : ℝ) / 2) * Real.log (k : ℝ) + (k : ℝ) * q k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) / (m : ℝ) ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 m, Real.log (k : ℝ) / ((k : ℝ) - 1) := by
  intro m hm1 hmN
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1' : 1 ≤ m := by omega
      have hih := ih hm1' (by omega)
      have hw_succ := hw (m + 1) (by omega) hmN
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1'
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hIcc_m1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hnot2 : m + 1 ∉ Finset.Icc 2 m := by simp
      have hsum_q : ∑ i ∈ Finset.Icc 1 (m + 1), (q 1 - q i) =
          ((m + 1 : ℕ) : ℝ) * q 1 - ∑ i ∈ Finset.Icc 1 (m + 1), q i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : m + 1 + 1 - 1 = m + 1 := by omega
        rw [this]
      have hsum_m : ∑ i ∈ Finset.Icc 1 m, (q 1 - q i) =
          (m : ℝ) * q 1 - ∑ i ∈ Finset.Icc 1 m, q i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : m + 1 - 1 = m := by omega
        rw [this]
      have hsplit_q : ∑ i ∈ Finset.Icc 1 (m + 1), q i =
          q (m + 1) + ∑ i ∈ Finset.Icc 1 m, q i := by
        rw [hIcc_m1, Finset.sum_insert hnot1]
      have hkey : ((m : ℝ) * ∑ i ∈ Finset.Icc 1 (m + 1), (q 1 - q i)) ≤
          ((m + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) +
            ((m + 1 : ℕ) : ℝ) / 2 * Real.log ((m + 1 : ℕ) : ℝ) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
        rw [hsum_q, hsum_m]
        rw [hsplit_q] at hw_succ ⊢
        rw [hcast] at hw_succ ⊢
        nlinarith
      have hdiv : (∑ i ∈ Finset.Icc 1 (m + 1), (q 1 - q i)) / ((m + 1 : ℕ) : ℝ) ≤
          (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) / (m : ℝ) +
            (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1)) := by
        have hsub1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by simp
        rw [hsub1]
        have h1 := div_le_div_of_nonneg_right hkey (le_of_lt (mul_pos hm_pos hm1_pos))
        have hl : (m : ℝ) * (∑ i ∈ Finset.Icc 1 (m + 1), (q 1 - q i)) /
            ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
            (∑ i ∈ Finset.Icc 1 (m + 1), (q 1 - q i)) / ((m + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
        have hr : (((m + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) +
              ((m + 1 : ℕ) : ℝ) / 2 * Real.log ((m + 1 : ℕ) : ℝ)) /
            ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
            (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) / (m : ℝ) +
              (1 / 2 : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
        linarith
      rw [hIcc_2, Finset.sum_insert hnot2, mul_add]
      linarith

private lemma wilkinson_pointwise {N : ℕ} (q : ℕ → ℝ)
    (hw : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∑ i ∈ Finset.Icc 1 k, q i ≤ ((k : ℝ) / 2) * Real.log (k : ℝ) + (k : ℝ) * q k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      q 1 - q m ≤ (1 / 2 : ℝ) * (Real.log (m : ℝ) +
        ∑ k ∈ Finset.Icc 2 m, Real.log (k : ℝ) / ((k : ℝ) - 1)) := by
  intro m hm1 hmN
  have hgm := wilkinson_duality q hw m hm1 hmN
  have hwm := hw m hm1 hmN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsum : ∑ i ∈ Finset.Icc 1 m, (q 1 - q i) = (m : ℝ) * q 1 - ∑ i ∈ Finset.Icc 1 m, q i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : m + 1 - 1 = m := by omega
    rw [this]
  have h1 : (m : ℝ) * (q 1 - q m) ≤
      (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) + ((m : ℝ) / 2) * Real.log (m : ℝ) := by
    rw [hsum]; linarith
  have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
  have hl : (m : ℝ) * (q 1 - q m) / (m : ℝ) = q 1 - q m := by field_simp [ne_of_gt hm_pos]
  have hr : ((∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) + ((m : ℝ) / 2) * Real.log (m : ℝ)) / (m : ℝ) =
      (∑ i ∈ Finset.Icc 1 m, (q 1 - q i)) / (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  linarith

private lemma log_ratio_series_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) + 2 * u ^ 9 / (9 * (1 - u ^ 2)) := by
  let P : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - P t
  have hF0 : F 0 = 0 := by simp [F, P]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt F (2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd_log : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log (ne_of_gt h1p)).comp t ((hasDerivAt_id t).const_add 1)
      have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log (ne_of_gt h1m)).comp t ((hasDerivAt_id t).const_sub 1)
      have hsub := h1.sub h2
      have hloc : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
          (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
        filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < t by linarith),
          eventually_lt_nhds ht1] with x hx1 hx2
        exact Real.log_div (by linarith) (by linarith)
      have hd' : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
          ((1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1)) t := hsub.congr_of_eventuallyEq hloc
      have halg : (1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1) = 2 / (1 - t ^ 2) := by
        field_simp [ne_of_gt h1p, ne_of_gt h1m, h1t2]; ring
      rwa [halg] at hd'
    have hd_P : HasDerivAt P (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      have h5 := (hasDerivAt_pow 5 t).div_const 5
      have h7 := (hasDerivAt_pow 7 t).div_const 7
      have hsum := (((h1.add h3).add h5).add h7).const_mul 2
      have halg : 2 * (1 + (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5 +
          (7 : ℕ) * t ^ (7 - 1) / 7) = 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) := by
        norm_num
      rw [halg] at hsum
      exact hsum
    have hdiff := hd_log.sub hd_P
    have halg : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) = 2 * t ^ 8 / (1 - t ^ 2) := by
      field_simp [h1t2]; ring
    rwa [halg] at hdiff
  have hF_cont : ContinuousOn F (Set.Icc 0 u) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  constructor
  · have hmono : MonotoneOn F (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hF_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
          have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
          exact div_nonneg (by positivity) (le_of_lt h1))
    have hge := hmono (Set.left_mem_Icc.mpr (le_of_lt hu0)) (Set.right_mem_Icc.mpr (le_of_lt hu0))
      (le_of_lt hu0)
    rw [hF0] at hge
    simp only [F, P] at hge
    linarith
  · let G : ℝ → ℝ := fun t => 2 * t ^ 9 / (9 * (1 - u ^ 2)) - F t
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hGderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt G (2 * t ^ 8 / (1 - u ^ 2) - 2 * t ^ 8 / (1 - t ^ 2)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x => 2 * x ^ 9 / (9 * (1 - u ^ 2)))
          (2 * t ^ 8 / (1 - u ^ 2)) t := by
        have hd := ((hasDerivAt_pow 9 t).const_mul 2).div_const (9 * (1 - u ^ 2))
        convert hd using 1
        norm_num; field_simp [ne_of_gt h1u2]
      exact h1.sub (hderiv t ht)
    have hG_cont : ContinuousOn G (Set.Icc 0 u) := fun t ht =>
      (hGderiv t ht).continuousAt.continuousWithinAt
    have hmono : MonotoneOn G (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hG_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hGderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hGderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
          have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
          have hle : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hdiv : 2 * t ^ 8 / (1 - t ^ 2) ≤ 2 * t ^ 8 / (1 - u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) h1u2 hle
          linarith)
    have hge := hmono (Set.left_mem_Icc.mpr (le_of_lt hu0)) (Set.right_mem_Icc.mpr (le_of_lt hu0))
      (le_of_lt hu0)
    have hG0 : G 0 = 0 := by simp [G, hF0]
    rw [hG0] at hge
    simp only [G, F, P] at hge
    linarith

private lemma log_two_bounds : (69313 : ℝ) / 100000 < Real.log 2 ∧
    Real.log 2 < (69316 : ℝ) / 100000 := by
  have h := log_ratio_series_bounds (u := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have harg : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [harg] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma log_three_bounds : (109859 : ℝ) / 100000 < Real.log 3 ∧
    Real.log 3 < (109863 : ℝ) / 100000 := by
  have h := log_ratio_series_bounds (u := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have harg : ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  have h2 := log_two_bounds
  exact ⟨by linarith [h.1, h2.1], by linarith [h.2, h2.2]⟩

private lemma log_five_bounds : (160940 : ℝ) / 100000 < Real.log 5 ∧
    Real.log 5 < (160947 : ℝ) / 100000 := by
  have h := log_ratio_series_bounds (u := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have harg : ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h2 := log_two_bounds
  exact ⟨by linarith [h.1, h4, h2.1], by linarith [h.2, h4, h2.2]⟩

private lemma log_seven_bounds : (194585 : ℝ) / 100000 < Real.log 7 ∧
    Real.log 7 < (194595 : ℝ) / 100000 := by
  have h := log_ratio_series_bounds (u := (1 : ℝ) / 15) (by norm_num) (by norm_num)
  have harg : ((1 : ℝ) + 1 / 15) / (1 - 1 / 15) = 8 / 7 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h2 := log_two_bounds
  exact ⟨by linarith [h.2, h8, h2.1], by linarith [h.1, h8, h2.2]⟩

private lemma log_11_4_bounds : (101158 : ℝ) / 100000 < Real.log ((11 : ℝ) / 4) ∧
    Real.log ((11 : ℝ) / 4) < (101162 : ℝ) / 100000 := by
  have h := log_ratio_series_bounds (u := (3 : ℝ) / 19) (by norm_num) (by norm_num)
  have harg : ((1 : ℝ) + 3 / 19) / (1 - 3 / 19) = 11 / 8 := by norm_num
  rw [harg] at h
  norm_num at h
  have hdiv : Real.log ((11 : ℝ) / 4) = Real.log ((11 : ℝ) / 8) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h2 := log_two_bounds
  exact ⟨by linarith [h.1, hdiv, h2.1], by linarith [h.2, hdiv, h2.2]⟩

private lemma sqrt_two_bounds : (141421 : ℝ) / 100000 < Real.sqrt 2 ∧
    Real.sqrt 2 < (141422 : ℝ) / 100000 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma log_div_prev_ge {k : ℕ} (hk : 2 ≤ k) :
    2 / (2 * (k : ℝ) - 1) ≤ Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let u : ℝ := 1 / (2 * (k : ℝ) - 1)
  have hu0 : 0 < u := div_pos zero_lt_one (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h := (log_ratio_series_bounds hu0 hu1).1
  have harg : (1 + u) / (1 - u) = (k : ℝ) / ((k : ℝ) - 1) := by
    simp only [u]
    have hne1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hne3 : 1 - 1 / (2 * (k : ℝ) - 1) ≠ 0 := by
      have : 1 / (2 * (k : ℝ) - 1) < 1 := hu1
      linarith
    rw [div_eq_div_iff hne3 hne2]
    field_simp [hne1]
    ring
  rw [harg] at h
  have hpos_tail : 0 ≤ u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 := by positivity
  have : 2 * u = 2 / (2 * (k : ℝ) - 1) := by simp only [u]; ring
  linarith

private lemma gm_harmonic_bound (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 m, Real.log (k : ℝ) / ((k : ℝ) - 1) ≤
      (Real.log (m : ℝ)) ^ 2 / 4 + (67 : ℝ) / 100 := by
  have hstep : ∀ k : ℕ, 6 ≤ k →
      Real.log (k : ℝ) / ((k : ℝ) - 1) ≤
        ((Real.log (k : ℝ)) ^ 2 / 2 - (1 + Real.log (k : ℝ)) / (k : ℝ)) -
        ((Real.log ((k : ℝ) - 1)) ^ 2 / 2 - (1 + Real.log ((k : ℝ) - 1)) / ((k : ℝ) - 1)) := by
    intro k hk
    have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    let L : ℝ := Real.log (k : ℝ)
    let d : ℝ := Real.log ((k : ℝ) / ((k : ℝ) - 1))
    have hLk1 : Real.log ((k : ℝ) - 1) = L - d := by
      simp only [L, d, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)]; ring
    have hd_lo : 2 / (2 * (k : ℝ) - 1) ≤ d := log_div_prev_ge (by omega)
    have hd_hi : d ≤ 1 / ((k : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
        field_simp [ne_of_gt hk1_pos]; ring
      linarith
    have hd_nn : 0 ≤ d := le_trans (by positivity) hd_lo
    have hL_ge : (179 : ℝ) / 100 ≤ L := by
      have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hle : Real.log (6 : ℝ) ≤ L := Real.log_le_log (by norm_num) hk6
      linarith [log_two_bounds.1, log_three_bounds.1, hlog6, hle]
    have hdiff_id :
        (L ^ 2 / 2 - (1 + L) / (k : ℝ)) -
        ((L - d) ^ 2 / 2 - (1 + (L - d)) / ((k : ℝ) - 1)) - L / ((k : ℝ) - 1) =
        L * (d - 1 / (k : ℝ)) + 1 / ((k : ℝ) * ((k : ℝ) - 1)) -
          d / ((k : ℝ) - 1) - d ^ 2 / 2 := by
      field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
      ring
    rw [hLk1]
    have hL_term : L * (1 / ((k : ℝ) * (2 * (k : ℝ) - 1))) ≤ L * (d - 1 / (k : ℝ)) := by
      have h1 : 1 / ((k : ℝ) * (2 * (k : ℝ) - 1)) = 2 / (2 * (k : ℝ) - 1) - 1 / (k : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt h2k_pos) (ne_of_gt hk_pos)]
        congr 1 <;> ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hL_term2 : (179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) ≤
        L * (1 / ((k : ℝ) * (2 * (k : ℝ) - 1))) := by
      have h1 := mul_le_mul_of_nonneg_right hL_ge
        (le_of_lt (div_pos zero_lt_one (mul_pos hk_pos h2k_pos)))
      rwa [mul_one_div] at h1
    have hd1 : d / ((k : ℝ) - 1) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by
      have := div_le_div_of_nonneg_right hd_hi (le_of_lt hk1_pos)
      rwa [div_div, ← sq] at this
    have hd2 : d ^ 2 / 2 ≤ 1 / (2 * ((k : ℝ) - 1) ^ 2) := by
      have hsq := pow_le_pow_left₀ hd_nn hd_hi 2
      rw [div_pow, one_pow] at hsq
      have := div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2)
      rwa [div_div, mul_comm _ (2 : ℝ)] at this
    have hnum_pos : 0 ≤ (179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) +
        1 / ((k : ℝ) * ((k : ℝ) - 1)) - 1 / ((k : ℝ) - 1) ^ 2 -
        1 / (2 * ((k : ℝ) - 1) ^ 2) := by
      have hden_pos : 0 < 200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1) := by positivity
      have heq :
          (179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) +
          1 / ((k : ℝ) * ((k : ℝ) - 1)) - 1 / ((k : ℝ) - 1) ^ 2 -
          1 / (2 * ((k : ℝ) - 1) ^ 2) =
          (158 * (k : ℝ) ^ 2 - 1016 * (k : ℝ) + 558) /
          (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) := by
        rw [eq_div_iff (ne_of_gt hden_pos)]
        have h1 : (179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) *
            (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
            358 * ((k : ℝ) - 1) ^ 2 := by
          have hne : (k : ℝ) * (2 * (k : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos hk_pos h2k_pos)
          rw [div_mul_eq_mul_div]
          have hnum : (179 : ℝ) / 100 * (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
              (358 * ((k : ℝ) - 1) ^ 2) * ((k : ℝ) * (2 * (k : ℝ) - 1)) := by ring
          rw [hnum, mul_div_cancel_right₀ _ hne]
        have h2 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) *
            (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
            200 * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1) := by
          have hne : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos hk_pos hk1_pos)
          rw [div_mul_eq_mul_div]
          have hnum : (1 : ℝ) * (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
              (200 * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1)) * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
          rw [hnum, mul_div_cancel_right₀ _ hne]
        have h3 : (1 / ((k : ℝ) - 1) ^ 2 + 1 / (2 * ((k : ℝ) - 1) ^ 2)) *
            (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
            300 * (k : ℝ) * (2 * (k : ℝ) - 1) := by
          have hk1_sq : ((k : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk1_pos)
          field_simp [hk1_sq]; ring
        have h4 :
            ((179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) +
              1 / ((k : ℝ) * ((k : ℝ) - 1)) - 1 / ((k : ℝ) - 1) ^ 2 -
              1 / (2 * ((k : ℝ) - 1) ^ 2)) *
            (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) =
            (179 : ℝ) / 100 / ((k : ℝ) * (2 * (k : ℝ) - 1)) *
              (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) +
            1 / ((k : ℝ) * ((k : ℝ) - 1)) *
              (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) -
            (1 / ((k : ℝ) - 1) ^ 2 + 1 / (2 * ((k : ℝ) - 1) ^ 2)) *
              (200 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1)) := by ring
        rw [h4, h1, h2, h3]; ring
      rw [heq]
      refine div_nonneg ?_ (le_of_lt hden_pos)
      have hsimp : 158 * (k : ℝ) ^ 2 - 1016 * (k : ℝ) + 558 =
          ((k : ℝ) - 6) * (158 * (k : ℝ) - 68) + 150 := by ring
      rw [hsimp]
      nlinarith
    linarith
  have hsum_step : ∀ r : ℕ, 1 ≤ r →
      ∑ k ∈ Finset.Icc (2 : ℕ) (r + 1), Real.log (k : ℝ) / ((k : ℝ) - 1) =
        (∑ k ∈ Finset.Icc (2 : ℕ) r, Real.log (k : ℝ) / ((k : ℝ) - 1)) +
          Real.log ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) := by
    intro r hr
    have hIcc : Finset.Icc (2 : ℕ) (r + 1) = insert (r + 1) (Finset.Icc (2 : ℕ) r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  let f : ℕ → ℝ := fun k => (Real.log (k : ℝ)) ^ 2 / 2 - (1 + Real.log (k : ℝ)) / (k : ℝ)
  have h5 : ∀ m : ℕ, 5 ≤ m →
      ∑ k ∈ Finset.Icc (2 : ℕ) m, Real.log (k : ℝ) / ((k : ℝ) - 1) ≤
        (∑ k ∈ Finset.Icc (2 : ℕ) 5, Real.log (k : ℝ) / ((k : ℝ) - 1)) + (f m - f 5) := by
    intro m hm5
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m = 4
      · subst hm4; simp
      · have hm5' : 5 ≤ m := by omega
        have hih := ih hm5'
        rw [hsum_step m (by omega)]
        have hs := hstep (m + 1) (by omega)
        have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by simp
        have hs' : Real.log ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 1) ≤
            f (m + 1) - f m := by
          simpa only [f, hcast] using hs
        linarith
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5b := log_five_bounds
  have h4log : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hsum2 : ∑ k ∈ Finset.Icc (2 : ℕ) 2, Real.log (k : ℝ) / ((k : ℝ) - 1) = Real.log 2 := by
    have h0 : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    rw [hsum_step 1 le_rfl, h0, Finset.sum_empty, zero_add]
    norm_num
  have hsum3 : ∑ k ∈ Finset.Icc (2 : ℕ) 3, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 := by
    rw [hsum_step 2 (by omega), hsum2]; norm_num
  have hsum4 : ∑ k ∈ Finset.Icc (2 : ℕ) 4, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 := by
    rw [hsum_step 3 (by omega), hsum3]; norm_num
  have hsum5_val : ∑ k ∈ Finset.Icc (2 : ℕ) 5, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 := by
    rw [hsum_step 4 (by omega), hsum4]; norm_num
  by_cases hm5 : 5 ≤ m
  · have hbound := h5 m hm5
    have hneg_term : (1 + Real.log (m : ℝ)) / (m : ℝ) ≥ 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      positivity
    have hf5_bound : (∑ k ∈ Finset.Icc (2 : ℕ) 5, Real.log (k : ℝ) / ((k : ℝ) - 1)) - f 5 ≤
        (134 : ℝ) / 100 := by
      rw [hsum5_val]
      simp only [f, Nat.cast_ofNat]
      rw [h4log]
      nlinarith [h2.1, h2.2, h3.1, h3.2, h5b.1, h5b.2]
    have hfm : f m ≤ (Real.log (m : ℝ)) ^ 2 / 2 := by simp only [f]; linarith
    linarith
  · interval_cases m
    · simp; norm_num
    · rw [hsum2]; nlinarith [h2.1, h2.2]
    · rw [hsum3]; nlinarith [h2.1, h2.2, h3.1, h3.2]
    · rw [hsum4, h4log]; nlinarith [h2.1, h2.2, h3.1, h3.2]

private lemma small_N_bound (N : ℕ) (hN1 : 1 ≤ N) (hN100 : N ≤ 100) :
    (1 / 2 : ℝ) * (Real.log (N : ℝ) +
      ∑ k ∈ Finset.Icc (2 : ℕ) N, Real.log (k : ℝ) / ((k : ℝ) - 1)) ≤
      (2079 / 10000 * Real.log (N : ℝ) + 91 / 100) * Real.log (N : ℝ) := by
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h7 := log_seven_bounds
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hsum_step : ∀ r : ℕ, 1 ≤ r →
      ∑ k ∈ Finset.Icc (2 : ℕ) (r + 1), Real.log (k : ℝ) / ((k : ℝ) - 1) =
        (∑ k ∈ Finset.Icc (2 : ℕ) r, Real.log (k : ℝ) / ((k : ℝ) - 1)) +
          Real.log ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) := by
    intro r hr
    have hIcc : Finset.Icc (2 : ℕ) (r + 1) = insert (r + 1) (Finset.Icc (2 : ℕ) r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hs2 : ∑ k ∈ Finset.Icc (2 : ℕ) 2, Real.log (k : ℝ) / ((k : ℝ) - 1) = Real.log 2 := by
    have h0 : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    rw [hsum_step 1 le_rfl, h0, Finset.sum_empty, zero_add]
    norm_num
  have hs3 : ∑ k ∈ Finset.Icc (2 : ℕ) 3, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 := by rw [hsum_step 2 (by omega), hs2]; norm_num
  have hs4 : ∑ k ∈ Finset.Icc (2 : ℕ) 4, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 := by rw [hsum_step 3 (by omega), hs3]; norm_num
  have hs5 : ∑ k ∈ Finset.Icc (2 : ℕ) 5, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 := by
    rw [hsum_step 4 (by omega), hs4]; norm_num
  have hs6 : ∑ k ∈ Finset.Icc (2 : ℕ) 6, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 + Real.log 6 / 5 := by
    rw [hsum_step 5 (by omega), hs5]; norm_num
  have hs7 : ∑ k ∈ Finset.Icc (2 : ℕ) 7, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 +
      Real.log 6 / 5 + Real.log 7 / 6 := by
    rw [hsum_step 6 (by omega), hs6]; norm_num
  have hs8 : ∑ k ∈ Finset.Icc (2 : ℕ) 8, Real.log (k : ℝ) / ((k : ℝ) - 1) =
      Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 +
      Real.log 6 / 5 + Real.log 7 / 6 + Real.log 8 / 7 := by
    rw [hsum_step 7 (by omega), hs7]; norm_num
  by_cases hN9 : 9 ≤ N
  · have hgm := gm_harmonic_bound N hN1
    have hL_lo : (219 : ℝ) / 100 ≤ Real.log (N : ℝ) := by
      have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hle : Real.log (9 : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN9)
      linarith [h3.1, h9, hle]
    have hL_hi : Real.log (N : ℝ) ≤ (461 : ℝ) / 100 := by
      have h100 : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
        have : (100 : ℝ) = 2 ^ (2 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
      have hle : Real.log (N : ℝ) ≤ Real.log (100 : ℝ) :=
        Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hN100)
      linarith [h2.2, h5.2, h100, hle]
    let L : ℝ := Real.log (N : ℝ)
    have hquad : L ^ 2 / 4 + L / 2 + 67 / 100 ≤ (2079 / 10000 * L + 91 / 100) * L := by
      nlinarith [mul_nonneg (show 0 ≤ L - 219 / 100 by linarith)
        (show 0 ≤ 461 / 100 - L by linarith)]
    linarith
  · interval_cases N
    · simp
    · rw [hs2]
      have hsq : ((69313 : ℝ) / 100000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith [h2.1]
      linarith [h2.1, h2.2, hsq]
    · rw [hs3]
      have hsq : ((109859 : ℝ) / 100000) ^ 2 < (Real.log 3) ^ 2 := by nlinarith [h3.1]
      linarith [h2.2, h3.1, h3.2, hsq]
    · simp only [Nat.cast_ofNat]
      rw [hs4, h4]
      have hsq : ((69313 : ℝ) / 100000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith only [h2.1]
      have hl : (2079 / 10000 * (2 * Real.log 2) + 91 / 100) * (2 * Real.log 2) =
          8316 / 10000 * (Real.log 2) ^ 2 + 182 / 100 * Real.log 2 := by ring
      rw [hl]
      linarith [h2.1, h2.2, h3.2, hsq]
    · simp only [Nat.cast_ofNat]
      rw [hs5, h4]
      have hsq : ((160940 : ℝ) / 100000) ^ 2 < (Real.log 5) ^ 2 := by nlinarith only [h5.1]
      linarith [h2.2, h3.2, h5.1, h5.2, hsq]
    · simp only [Nat.cast_ofNat]
      rw [hs6, h4, h6]
      have hsq : ((179172 : ℝ) / 100000) ^ 2 < (Real.log 2 + Real.log 3) ^ 2 := by
        nlinarith only [h2.1, h3.1]
      have hl : (2079 / 10000 * (Real.log 2 + Real.log 3) + 91 / 100) *
          (Real.log 2 + Real.log 3) =
          2079 / 10000 * (Real.log 2 + Real.log 3) ^ 2 +
            91 / 100 * (Real.log 2 + Real.log 3) := by ring
      rw [hl]
      linarith [h2.1, h2.2, h3.1, h3.2, h5.2, hsq]
    · simp only [Nat.cast_ofNat]
      rw [hs7, h4, h6]
      have hsq : ((194585 : ℝ) / 100000) ^ 2 < (Real.log 7) ^ 2 := by nlinarith only [h7.1]
      linarith [h2.2, h3.2, h5.2, h7.1, h7.2, hsq]
    · simp only [Nat.cast_ofNat]
      rw [hs8, h4, h6, h8]
      have hsq : ((69313 : ℝ) / 100000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith only [h2.1]
      have hl : (2079 / 10000 * (3 * Real.log 2) + 91 / 100) * (3 * Real.log 2) =
          18711 / 10000 * (Real.log 2) ^ 2 + 273 / 100 * Real.log 2 := by ring
      rw [hl]
      linarith [h2.1, h2.2, h3.2, h5.2, h7.2, hsq]

private noncomputable def alphaC : ℝ :=
  1 / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2))

private lemma alphaC_bounds : (20780 : ℝ) / 100000 < alphaC ∧
    alphaC < (20784 : ℝ) / 100000 := by
  have hs := sqrt_two_bounds
  have hl := log_two_bounds
  have hden_lo : (24058 : ℝ) / 10000 < 2 + (2 - Real.sqrt 2) * Real.log 2 := by nlinarith
  have hden_hi : 2 + (2 - Real.sqrt 2) * Real.log 2 < (24061 : ℝ) / 10000 := by nlinarith
  have hpos : 0 < 2 * (2 + (2 - Real.sqrt 2) * Real.log 2) := by linarith
  unfold alphaC
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith
  · rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith

private noncomputable def stepInt (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 ⌊x⌋₊, s i) + (x - (⌊x⌋₊ : ℝ)) * s (⌊x⌋₊ + 1)

private lemma stepInt_nat (s : ℕ → ℝ) (m : ℕ) :
    stepInt s (m : ℝ) = ∑ i ∈ Finset.Icc 1 m, s i := by
  simp [stepInt]

private lemma stepInt_sub_on_no_nat (s : ℕ → ℝ) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hno : ∀ m : ℕ, ¬ (a < (m : ℝ) ∧ (m : ℝ) < b)) :
    stepInt s b - stepInt s a = (b - a) * s (⌊a⌋₊ + 1) := by
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, ⌊a⌋₊ = m0 := ⟨⌊a⌋₊, rfl⟩
  have hble : b ≤ (m0 : ℝ) + 1 := by
    by_contra hlt
    push Not at hlt
    have hcast : ((m0 + 1 : ℕ) : ℝ) = (m0 : ℝ) + 1 := by simp
    have h1 : a < ((m0 + 1 : ℕ) : ℝ) := by
      rw [hcast, ← hm0]; exact Nat.lt_floor_add_one a
    have h2 : ((m0 + 1 : ℕ) : ℝ) < b := by rw [hcast]; exact hlt
    exact hno (m0 + 1) ⟨h1, h2⟩
  rcases eq_or_lt_of_le hble with hbeq | hblt
  · have hcast : ((m0 + 1 : ℕ) : ℝ) = (m0 : ℝ) + 1 := by simp
    have hnat : stepInt s b = ∑ i ∈ Finset.Icc 1 (m0 + 1), s i := by
      rw [hbeq, ← hcast, stepInt_nat]
    have hIcc : Finset.Icc 1 (m0 + 1) = insert (m0 + 1) (Finset.Icc 1 m0) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m0 + 1 ∉ Finset.Icc 1 m0 := by simp
    rw [hnat, hIcc, Finset.sum_insert hnot]
    simp only [stepInt, hm0, hbeq]
    ring
  · have hfl : ⌊b⌋₊ = m0 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.floor_lt (le_trans ha0 (le_of_lt hab))).mpr
          (by simpa using hblt))
      · rw [← hm0]; exact Nat.floor_mono (le_of_lt hab)
    simp only [stepInt, hfl, hm0]
    ring

private lemma stepInt_continuousOn (s : ℕ → ℝ) : ContinuousOn (stepInt s) (Set.Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊x⌋₊ = m := ⟨⌊x⌋₊, rfl⟩
  let M : ℝ := |s m| + |s (m + 1)| + 1
  have hM_pos : 0 < M := by positivity
  by_cases hxint : x = (m : ℝ)
  · let δ : ℝ := min (1 / 2) (ε / M)
    refine ⟨δ, lt_min (by norm_num) (div_pos hε hM_pos), ?_⟩
    intro y hy hdist
    have hy0 : 0 ≤ y := hy
    rw [Real.dist_eq] at hdist ⊢
    have hdy_half : |y - x| < 1 / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdy_eps : |y - x| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    by_cases hyge : x ≤ y
    · have hfl : ⌊y⌋₊ = m := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hy0).mpr (by
            have : y < x + 1 / 2 := by linarith [(abs_lt.mp hdy_half).2]
            rw [hxint] at this; push_cast; linarith))
        · rw [← hm]; exact Nat.floor_mono hyge
      have hdiff : stepInt s y - stepInt s x = (y - x) * s (m + 1) := by
        rw [stepInt, stepInt, hfl, hm, hxint]
        ring
      rw [hdiff, abs_mul]
      have h1 : |s (m + 1)| ≤ M := by simp only [M]; linarith [abs_nonneg (s m)]
      calc
        |y - x| * |s (m + 1)| ≤ |y - x| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hdy_eps hM_pos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)
    · push Not at hyge
      have hx_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero] at hxint
        linarith
      have hfl : ⌊y⌋₊ = m - 1 := by
        apply le_antisymm
        · exact Nat.le_sub_one_of_lt ((Nat.floor_lt hy0).mpr (by rwa [← hxint]))
        · rw [Nat.le_floor_iff hy0]
          have : x - 1 / 2 < y := by linarith [(abs_lt.mp hdy_half).1]
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have : (m - 1) + 1 = m := by omega
            have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
            linarith
          linarith
      have hdiff : stepInt s y - stepInt s x = (y - x) * s m := by
        have hsub1 : m - 1 + 1 = m := by omega
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsub1
          linarith
        rw [stepInt, stepInt, hfl, hm, hsub1, hcast, hxint, hIcc, Finset.sum_insert hnot]
        ring
      rw [hdiff, abs_mul]
      have h1 : |s m| ≤ M := by simp only [M]; linarith [abs_nonneg (s (m + 1))]
      calc
        |y - x| * |s m| ≤ |y - x| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hdy_eps hM_pos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)
  · have hlo : (m : ℝ) < x := lt_of_le_of_ne (hm ▸ Nat.floor_le hx0) (Ne.symm hxint)
    have hhi : x < (m : ℝ) + 1 := hm ▸ Nat.lt_floor_add_one x
    let δ : ℝ := min (min (x - (m : ℝ)) ((m : ℝ) + 1 - x)) (ε / M)
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hM_pos)
    refine ⟨δ, hδ_pos, ?_⟩
    intro y hy hdist
    have hy0 : 0 ≤ y := hy
    rw [Real.dist_eq] at hdist ⊢
    have h1 : |y - x| < x - (m : ℝ) :=
      lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : |y - x| < (m : ℝ) + 1 - x :=
      lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
    have h3 : |y - x| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    have hfl : ⌊y⌋₊ = m := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hy0).mpr (by
          push_cast; linarith [(abs_lt.mp h2).2]))
      · exact (Nat.le_floor_iff hy0).mpr (by linarith [(abs_lt.mp h1).1])
    have hdiff : stepInt s y - stepInt s x = (y - x) * s (m + 1) := by
      simp only [stepInt, hfl, hm]; ring
    rw [hdiff, abs_mul]
    have hM1 : |s (m + 1)| ≤ M := by simp only [M]; linarith [abs_nonneg (s m)]
    calc
      |y - x| * |s (m + 1)| ≤ |y - x| * M := mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right h3 hM_pos
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)

private lemma log_div_antitone {y : ℝ} (hy : 1700 ≤ y) :
    Real.log y / y ≤ Real.log 1700 / 1700 ∧
    (Real.log y) ^ 2 / y ≤ (Real.log 1700) ^ 2 / 1700 := by
  have hlog1700 : 7 < Real.log 1700 := by
    have h1024 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h1700 : Real.log (1024 : ℝ) + Real.log (3 / 2) ≤ Real.log 1700 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have h32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    linarith [log_two_bounds.1, log_two_bounds.2, log_three_bounds.1, h1024, h1700, h32]
  constructor
  · let f1 : ℝ → ℝ := fun x => Real.log x / x
    have hd1 : ∀ x ∈ Set.Ici (1700 : ℝ), HasDerivAt f1 ((1 - Real.log x) / x ^ 2) x := by
      intro x hx
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
      have hd := (Real.hasDerivAt_log (ne_of_gt hx_pos)).div (hasDerivAt_id x) (ne_of_gt hx_pos)
      have halg : (x⁻¹ * id x - Real.log x * 1) / id x ^ 2 = (1 - Real.log x) / x ^ 2 := by
        simp only [id_eq]
        rw [inv_mul_cancel₀ (ne_of_gt hx_pos), mul_one]
      rw [halg] at hd
      exact hd
    have hanti : AntitoneOn f1 (Set.Ici 1700) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1700)
        (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' : 1700 ≤ x := interior_subset hx
          rw [(hd1 x hx').deriv]
          have hlogx : 7 < Real.log x :=
            lt_of_lt_of_le hlog1700 (Real.log_le_log (by norm_num) hx')
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x))
    exact hanti (Set.mem_Ici.mpr le_rfl) hy hy
  · let f2 : ℝ → ℝ := fun x => (Real.log x) ^ 2 / x
    have hd2 : ∀ x ∈ Set.Ici (1700 : ℝ),
        HasDerivAt f2 (Real.log x * (2 - Real.log x) / x ^ 2) x := by
      intro x hx
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
      have hsq := (Real.hasDerivAt_log (ne_of_gt hx_pos)).pow 2
      have hd := hsq.div (hasDerivAt_id x) (ne_of_gt hx_pos)
      have halg : ((2 : ℕ) * Real.log x ^ (2 - 1) * x⁻¹ * id x - (Real.log ^ 2) x * 1) / id x ^ 2 =
          Real.log x * (2 - Real.log x) / x ^ 2 := by
        simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
        field_simp [ne_of_gt hx_pos]; ring
      rw [halg] at hd
      exact hd
    have hanti : AntitoneOn f2 (Set.Ici 1700) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1700)
        (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' : 1700 ≤ x := interior_subset hx
          rw [(hd2 x hx').deriv]
          have hlogx : 7 < Real.log x :=
            lt_of_lt_of_le hlog1700 (Real.log_le_log (by norm_num) hx')
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg x))
    exact hanti (Set.mem_Ici.mpr le_rfl) hy hy

private lemma log_1700_lt : Real.log 1700 < (744 : ℝ) / 100 := by
  have h1701 : Real.log (1701 : ℝ) = 5 * Real.log 3 + Real.log 7 := by
    have : (1701 : ℝ) = 3 ^ (5 : ℕ) * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h1700_le : Real.log 1700 ≤ Real.log 1701 :=
    Real.log_le_log (by norm_num) (by norm_num)
  linarith [log_three_bounds.2, log_seven_bounds.2, h1701, h1700_le]

private lemma rhs_algebraic_identity (s2 y ly l2 l11 β : ℝ)
    (hs2_sq : s2 ^ 2 = 2) (hs2 : s2 ≠ 0) (hs2m1 : s2 - 1 ≠ 0) (hy : y ≠ 0)
    (hden : 2 + (2 - s2) * l2 ≠ 0) :
    let a : ℝ := y / 2
    let b : ℝ := y / s2
    let α : ℝ := 1 / (2 * (2 + (2 - s2) * l2))
    let denom : ℝ := y * (s2 - 1) / 2
    let dGrhs : ℝ :=
      (1 / 2 : ℝ) * (b * (l11 + ly - l2 / 2) - b) + (1 / 2 : ℝ) * (ly - l2 / 2) -
      ((1 / 2 : ℝ) * (a * (l11 + ly - l2) - a) + (1 / 2 : ℝ) * (ly - l2))
    let dGlhs : ℝ :=
      (-α * (b * (ly - l2 / 2) ^ 2 - 2 * b * (ly - l2 / 2) + 2 * b) -
        β * (b * (ly - l2 / 2) - b) - α * (ly - l2 / 2) ^ 2 - β * (ly - l2 / 2) + α / b) -
      (-α * (a * (ly - l2) ^ 2 - 2 * a * (ly - l2) + 2 * a) -
        β * (a * (ly - l2) - a) - α * (ly - l2) ^ 2 - β * (ly - l2) + α / a)
    ((s2 - 1 - 2 * s2 / y) * (y / 2) *
        (-α * ly ^ 2 - (2 * α * l2 + β) * ly + α * l2 ^ 2 - β * l2) + dGrhs) / denom -
      dGlhs / denom =
    -( ((s2 - 1) * l2 + s2) / s2 * β +
       ((2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11) /
         (8 * (2 + (2 - s2) * l2)) +
       (-(2 + s2) / (2 + (2 - s2) * l2) * (ly ^ 2 / y) -
        ((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) * (ly / y) +
        ((11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
          (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2) / y -
        s2 / (2 + (2 - s2) * l2) / y ^ 2) ) := by
  intro a b α denom dGrhs dGlhs
  dsimp only [dGrhs, dGlhs, a, b, α, denom]
  field_simp [hs2, hs2m1, hy, hden]
  have h2 : s2 ^ 2 = 2 := hs2_sq
  have h3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, h2]
  have h4 : s2 ^ 4 = 4 := by
    rw [pow_succ, h3, show 2 * s2 * s2 = 2 * s2 ^ 2 by ring, h2]; norm_num
  ring_nf
  simp only [h4, h3, h2]
  ring

private lemma inductive_step_contradiction {y : ℝ} (hy : 1700 < y)
    (F : ℝ → ℝ) (d_seq : ℕ → ℝ)
    (hF_def : ∀ x : ℝ, 0 < x → F x = stepInt d_seq x / x)
    (hF_le : F y ≤ -alphaC * (Real.log y) ^ 2 - (41 / 100 : ℝ) * Real.log y)
    (hF_gt : ∀ x : ℝ, 100 ≤ x → x < y →
      -alphaC * (Real.log x) ^ 2 - (41 / 100 : ℝ) * Real.log x < F x)
    (hpt : ∀ x : ℝ, y / 2 < x → x < y / Real.sqrt 2 →
      F (⌈x⌉₊ : ℝ) ≤
        Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) +
        (Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y) *
          (Real.sqrt 2 * d_seq ⌈Real.sqrt 2 * x⌉₊ + d_seq ⌈x⌉₊)) :
    False := by
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_b := sqrt_two_bounds
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let a : ℝ := y / 2
  let b : ℝ := y / s2
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    simp only [a, b]
    rw [div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith [hs2_b.2]
  let B1 : Finset ℝ := (Finset.Icc 0 (⌈b⌉₊ + 1)).image (fun m : ℕ => (m : ℝ))
  let B2 : Finset ℝ := (Finset.Icc 0 (⌈s2 * b⌉₊ + 1)).image (fun m : ℕ => (m : ℝ) / s2)
  let pts : Finset ℝ := insert a (insert b ((B1 ∪ B2).filter (fun t => a < t ∧ t < b)))
  have ha_mem : a ∈ pts := Finset.mem_insert_self a _
  have hb_mem : b ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hpts_ge2 : 2 ≤ pts.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ pts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ha_mem
      · rw [Finset.mem_singleton.mp hx2]; exact hb_mem
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
    linarith [Finset.card_le_card hsub]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, pts.card = M + 1 := ⟨pts.card - 1, by omega⟩
  have hM_pos : 1 ≤ M := by omega
  let t : Fin (M + 1) ↪o ℝ := pts.orderEmbOfFin hM
  have ht_mem : ∀ j : Fin (M + 1), t j ∈ pts := fun j => Finset.orderEmbOfFin_mem pts hM j
  have ht_bounds : ∀ x ∈ pts, a ≤ x ∧ x ≤ b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, le_of_lt hab⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨le_of_lt hab, le_rfl⟩
      · have h := (Finset.mem_filter.mp hx2).2
        exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  have ht0 : t 0 = a := by
    have h1 := (ht_bounds (t 0) (ht_mem 0)).1
    have h2 : t 0 ≤ a := by
      have ha_r : a ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact ha_mem
      rcases ha_r with ⟨j, hj⟩
      rw [← hj]; exact t.monotone (Fin.zero_le j)
    linarith
  have htM : t (Fin.last M) = b := by
    have h1 := (ht_bounds (t (Fin.last M)) (ht_mem (Fin.last M))).2
    have h2 : b ≤ t (Fin.last M) := by
      have hb_r : b ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hb_mem
      rcases hb_r with ⟨j, hj⟩
      rw [← hj]; exact t.monotone (Fin.le_last j)
    linarith
  let β : ℝ := (41 : ℝ) / 100
  let Grhs : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (x * Real.log ((11 : ℝ) / 4 * x) - x) + (1 / 2 : ℝ) * Real.log x
  let Glhs : ℝ → ℝ := fun x =>
    -alphaC * (x * (Real.log x) ^ 2 - 2 * x * Real.log x + 2 * x) -
    β * (x * Real.log x - x) - alphaC * (Real.log x) ^ 2 - β * Real.log x + alphaC / x
  have hGrhs_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt Grhs (Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x)) x := by
    intro x hx
    have h11x : 0 < (11 : ℝ) / 4 * x := by positivity
    have hd_log1 : HasDerivAt (fun u => Real.log ((11 : ℝ) / 4 * u)) (x⁻¹) x := by
      have h1 := (Real.hasDerivAt_log (ne_of_gt h11x)).comp x
        ((hasDerivAt_id x).const_mul ((11 : ℝ) / 4))
      have halg : ((11 : ℝ) / 4 * x)⁻¹ * ((11 : ℝ) / 4 * 1) = x⁻¹ := by
        field_simp [ne_of_gt hx]
      rw [halg] at h1
      exact h1
    have hd_xlog := ((hasDerivAt_id x).mul hd_log1).sub (hasDerivAt_id x)
    have hd_tot := (hd_xlog.const_mul (1 / 2 : ℝ)).add
      ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul (1 / 2 : ℝ))
    have halg :
        (1 / 2 : ℝ) * (1 * Real.log ((11 : ℝ) / 4 * x) + id x * x⁻¹ - 1) + (1 / 2 : ℝ) * x⁻¹ =
        Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) := by
      simp only [id_eq]
      field_simp [ne_of_gt hx]; ring
    rw [halg] at hd_tot
    exact hd_tot
  have hGlhs_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt Glhs
        (-alphaC * (Real.log x) ^ 2 - β * Real.log x -
          2 * alphaC * Real.log x / x - β / x - alphaC / x ^ 2) x := by
    intro x hx
    have hd_log := Real.hasDerivAt_log (ne_of_gt hx)
    have hd_log2 : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log x * x⁻¹) x := by
      have h := hd_log.pow 2
      have halg : (2 : ℕ) * Real.log x ^ (2 - 1) * x⁻¹ = 2 * Real.log x * x⁻¹ := by
        norm_num
      rw [halg] at h
      exact h
    have hd1 : HasDerivAt (fun u => u * (Real.log u) ^ 2 - 2 * u * Real.log u + 2 * u)
        ((Real.log x) ^ 2) x := by
      have h1 := (hasDerivAt_id x).mul hd_log2
      have h2 := ((hasDerivAt_id x).const_mul 2).mul hd_log
      have h3 := (hasDerivAt_id x).const_mul 2
      have htot := (h1.sub h2).add h3
      have halg :
          (1 * (Real.log x) ^ 2 + id x * (2 * Real.log x * x⁻¹)) -
          (2 * 1 * Real.log x + 2 * id x * x⁻¹) + 2 * 1 = (Real.log x) ^ 2 := by
        simp only [id_eq]
        field_simp [ne_of_gt hx]; ring
      rw [halg] at htot
      exact htot
    have hd2 : HasDerivAt (fun u => u * Real.log u - u) (Real.log x) x := by
      have htot := ((hasDerivAt_id x).mul hd_log).sub (hasDerivAt_id x)
      have halg : 1 * Real.log x + id x * x⁻¹ - 1 = Real.log x := by
        simp only [id_eq]
        field_simp [ne_of_gt hx]; ring
      rw [halg] at htot
      exact htot
    have hd3 : HasDerivAt (fun u => alphaC / u) (-alphaC / x ^ 2) x := by
      have h1 := (hasDerivAt_inv (ne_of_gt hx)).const_mul alphaC
      have halg : alphaC * (-(x ^ 2)⁻¹) = -alphaC / x ^ 2 := by ring
      simpa only [div_eq_mul_inv, halg] using h1
    have htot := ((((hd1.const_mul (-alphaC)).sub (hd2.const_mul β)).sub
      (hd_log2.const_mul alphaC)).sub (hd_log.const_mul β)).add hd3
    have halg :
        -alphaC * (Real.log x) ^ 2 - β * Real.log x - alphaC * (2 * Real.log x * x⁻¹) -
          β * x⁻¹ + -alphaC / x ^ 2 =
        -alphaC * (Real.log x) ^ 2 - β * Real.log x - 2 * alphaC * Real.log x / x -
          β / x - alphaC / x ^ 2 := by
      field_simp [ne_of_gt hx]; ring
    rw [halg] at htot
    exact htot
  have hsub_step : ∀ j : Fin M,
      Glhs (t j.succ) - Glhs (t j.castSucc) <
        (s2 - 1 - 2 * s2 / y) *
          ((stepInt d_seq (s2 * t j.succ) - stepInt d_seq (s2 * t j.castSucc)) +
           (stepInt d_seq (t j.succ) - stepInt d_seq (t j.castSucc))) +
        (Grhs (t j.succ) - Grhs (t j.castSucc)) := by
    intro j
    obtain ⟨u1, hu1_eq⟩ : ∃ u1 : ℝ, t j.castSucc = u1 := ⟨t j.castSucc, rfl⟩
    obtain ⟨u2, hu2_eq⟩ : ∃ u2 : ℝ, t j.succ = u2 := ⟨t j.succ, rfl⟩
    rw [hu1_eq, hu2_eq]
    have hu_lt : u1 < u2 := by
      rw [← hu1_eq, ← hu2_eq]
      exact t.strictMono (Fin.castSucc_lt_succ (i := j))
    have hu1_ge : a ≤ u1 := hu1_eq ▸ (ht_bounds (t j.castSucc) (ht_mem j.castSucc)).1
    have hu2_le : u2 ≤ b := hu2_eq ▸ (ht_bounds (t j.succ) (ht_mem j.succ)).2
    have hno_nat1 : ∀ m : ℕ, ¬ (u1 < (m : ℝ) ∧ (m : ℝ) < u2) := by
      intro m ⟨h1, h2⟩
      have hm_le : m ≤ ⌈b⌉₊ + 1 := by
        have : (m : ℝ) < b := lt_of_lt_of_le h2 hu2_le
        have hlt : m ≤ ⌈b⌉₊ := Nat.le_ceil _ |> fun h => by
          have : (m : ℝ) ≤ (⌈b⌉₊ : ℝ) := le_trans (le_of_lt this) h
          exact_mod_cast this
        omega
      have hmem : (m : ℝ) ∈ pts := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, ?_, rfl⟩),
          lt_of_le_of_lt hu1_ge h1, lt_of_lt_of_le h2 hu2_le⟩
        simp [hm_le]
      have hrange : (m : ℝ) ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases hrange with ⟨r, hr⟩
      have hlt1 : j.castSucc < r := t.lt_iff_lt.mp (by rw [hu1_eq, hr]; exact h1)
      have hlt2 : r < j.succ := t.lt_iff_lt.mp (by rw [hu2_eq, hr]; exact h2)
      have : j.1 < r.1 ∧ r.1 < j.1 + 1 := ⟨hlt1, hlt2⟩
      omega
    have hno_nat2 : ∀ m : ℕ, ¬ (s2 * u1 < (m : ℝ) ∧ (m : ℝ) < s2 * u2) := by
      intro m ⟨h1, h2⟩
      have hm_le : m ≤ ⌈s2 * b⌉₊ + 1 := by
        have hlt_b : (m : ℝ) < s2 * b :=
          lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hu2_le (le_of_lt hs2_pos))
        have : (m : ℝ) ≤ (⌈s2 * b⌉₊ : ℝ) := le_trans (le_of_lt hlt_b) (Nat.le_ceil _)
        have : m ≤ ⌈s2 * b⌉₊ := by exact_mod_cast this
        omega
      have h1' : u1 < (m : ℝ) / s2 := (lt_div_iff₀ hs2_pos).mpr (by linarith)
      have h2' : (m : ℝ) / s2 < u2 := (div_lt_iff₀ hs2_pos).mpr (by linarith)
      have hmem : (m : ℝ) / s2 ∈ pts := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, ?_, rfl⟩),
          lt_of_le_of_lt hu1_ge h1', lt_of_lt_of_le h2' hu2_le⟩
        simp [hm_le]
      have hrange : (m : ℝ) / s2 ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases hrange with ⟨r, hr⟩
      have hlt1 : j.castSucc < r := t.lt_iff_lt.mp (by rw [hu1_eq, hr]; exact h1')
      have hlt2 : r < j.succ := t.lt_iff_lt.mp (by rw [hu2_eq, hr]; exact h2')
      have : j.1 < r.1 ∧ r.1 < j.1 + 1 := ⟨hlt1, hlt2⟩
      omega
    have hceil1 : ∀ x ∈ Set.Ioo u1 u2, ⌈x⌉₊ = ⌊u1⌋₊ + 1 := by
      intro x hx
      obtain ⟨m1, hm1⟩ : ∃ m1 : ℕ, ⌊u1⌋₊ = m1 := ⟨⌊u1⌋₊, rfl⟩
      rw [hm1]
      have hge : (m1 : ℝ) < x :=
        lt_of_le_of_lt (hm1 ▸ Nat.floor_le (le_trans (le_of_lt ha_pos) hu1_ge)) hx.1
      have hle : x ≤ ((m1 + 1 : ℕ) : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hcast : ((m1 + 1 : ℕ) : ℝ) = (m1 : ℝ) + 1 := by simp
        have hlt1 : u1 < ((m1 + 1 : ℕ) : ℝ) := by
          rw [hcast, ← hm1]; exact Nat.lt_floor_add_one u1
        exact hno_nat1 (m1 + 1) ⟨hlt1, lt_trans hgt hx.2⟩
      apply le_antisymm
      · exact Nat.ceil_le.mpr hle
      · by_contra hlt
        push Not at hlt
        have hle' : ⌈x⌉₊ ≤ m1 := by omega
        have : x ≤ (m1 : ℝ) := le_trans (Nat.le_ceil x) (by exact_mod_cast hle')
        linarith
    have hceil2 : ∀ x ∈ Set.Ioo u1 u2, ⌈s2 * x⌉₊ = ⌊s2 * u1⌋₊ + 1 := by
      intro x hx
      obtain ⟨m2, hm2⟩ : ∃ m2 : ℕ, ⌊s2 * u1⌋₊ = m2 := ⟨⌊s2 * u1⌋₊, rfl⟩
      rw [hm2]
      have hs2u1_nn : 0 ≤ s2 * u1 :=
        mul_nonneg (le_of_lt hs2_pos) (le_trans (le_of_lt ha_pos) hu1_ge)
      have hge : (m2 : ℝ) < s2 * x :=
        lt_of_le_of_lt (hm2 ▸ Nat.floor_le hs2u1_nn) (mul_lt_mul_of_pos_left hx.1 hs2_pos)
      have hle : s2 * x ≤ ((m2 + 1 : ℕ) : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hcast : ((m2 + 1 : ℕ) : ℝ) = (m2 : ℝ) + 1 := by simp
        have hlt1 : s2 * u1 < ((m2 + 1 : ℕ) : ℝ) := by
          rw [hcast, ← hm2]; exact Nat.lt_floor_add_one (s2 * u1)
        exact hno_nat2 (m2 + 1) ⟨hlt1, lt_trans hgt (mul_lt_mul_of_pos_left hx.2 hs2_pos)⟩
      apply le_antisymm
      · exact Nat.ceil_le.mpr hle
      · by_contra hlt
        push Not at hlt
        have hle' : ⌈s2 * x⌉₊ ≤ m2 := by omega
        have : s2 * x ≤ (m2 : ℝ) := le_trans (Nat.le_ceil (s2 * x)) (by exact_mod_cast hle')
        linarith
    have hmvt1 := exists_hasDerivAt_eq_slope Grhs
      (fun x => Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x)) hu_lt
      (fun x hx =>
        have hxp : 0 < x := lt_of_lt_of_le ha_pos (le_trans hu1_ge hx.1)
        (hGrhs_deriv x hxp).continuousAt.continuousWithinAt)
      (fun x hx => hGrhs_deriv x (lt_of_lt_of_le ha_pos (le_trans hu1_ge (le_of_lt hx.1))))
    rcases hmvt1 with ⟨ξ1, hξ1, hslope1⟩
    have hmvt2 := exists_hasDerivAt_eq_slope Glhs
      (fun x => -alphaC * (Real.log x) ^ 2 - β * Real.log x -
        2 * alphaC * Real.log x / x - β / x - alphaC / x ^ 2) hu_lt
      (fun x hx =>
        have hxp : 0 < x := lt_of_lt_of_le ha_pos (le_trans hu1_ge hx.1)
        (hGlhs_deriv x hxp).continuousAt.continuousWithinAt)
      (fun x hx => hGlhs_deriv x (lt_of_lt_of_le ha_pos (le_trans hu1_ge (le_of_lt hx.1))))
    rcases hmvt2 with ⟨ξ2, hξ2, hslope2⟩
    have hpt1 := hpt ξ1 (lt_of_le_of_lt hu1_ge hξ1.1) (lt_of_lt_of_le hξ1.2 hu2_le)
    rw [hceil1 ξ1 hξ1, hceil2 ξ1 hξ1] at hpt1
    have hξ2_pos : 0 < ξ2 := lt_of_lt_of_le ha_pos (le_trans hu1_ge (le_of_lt hξ2.1))
    have hceil_lt_y : ((⌊u1⌋₊ + 1 : ℕ) : ℝ) < y := by
      have h1 : ((⌊u1⌋₊ + 1 : ℕ) : ℝ) < ξ2 + 1 := by
        rw [← hceil1 ξ2 hξ2]
        exact Nat.ceil_lt_add_one (le_of_lt hξ2_pos)
      have h2 : ξ2 < y / s2 := lt_of_lt_of_le hξ2.2 hu2_le
      have h3 : y / s2 + 1 < y := by
        rw [div_add_one (ne_of_gt hs2_pos), div_lt_iff₀ hs2_pos]
        have hs2_lo : (141421 : ℝ) / 100000 < s2 := hs2_b.1
        nlinarith only [hs2_lo, hy]
      linarith
    have hceil_ge100 : (100 : ℝ) ≤ ((⌊u1⌋₊ + 1 : ℕ) : ℝ) := by
      have h1 : ξ2 ≤ ((⌊u1⌋₊ + 1 : ℕ) : ℝ) := by rw [← hceil1 ξ2 hξ2]; exact Nat.le_ceil ξ2
      have h2 : a < ξ2 := lt_of_le_of_lt hu1_ge hξ2.1
      have ha100 : (100 : ℝ) < a := by simp only [a]; linarith
      linarith
    have hF_low := hF_gt ((⌊u1⌋₊ + 1 : ℕ) : ℝ) hceil_ge100 hceil_lt_y
    have hlog_inc : Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log ξ2 + 1 / ξ2 := by
      have hle : ((⌊u1⌋₊ + 1 : ℕ) : ℝ) ≤ ξ2 + 1 := by
        rw [← hceil1 ξ2 hξ2]
        exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hξ2_pos))
      have h1 : Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (ξ2 + 1) :=
        Real.log_le_log (by positivity) hle
      have h2 : Real.log (ξ2 + 1) = Real.log ξ2 + Real.log (1 + 1 / ξ2) := by
        rw [← Real.log_mul (ne_of_gt hξ2_pos) (by positivity)]
        congr 1; field_simp [ne_of_gt hξ2_pos]
      have h3 : Real.log (1 + 1 / ξ2) ≤ 1 / ξ2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ξ2 by positivity)
        linarith
      linarith
    have hlog_nn : 0 ≤ Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by linarith)
    have hlog_sq : (Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ)) ^ 2 ≤
        (Real.log ξ2) ^ 2 + 2 * Real.log ξ2 / ξ2 + 1 / ξ2 ^ 2 := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_inc 2
      have h2 : (Real.log ξ2 + 1 / ξ2) ^ 2 =
          (Real.log ξ2) ^ 2 + 2 * Real.log ξ2 / ξ2 + 1 / ξ2 ^ 2 := by ring
      linarith
    have hα_pos : 0 < alphaC := lt_trans (by norm_num) alphaC_bounds.1
    have hGlhs_lt_F :
        (Glhs u2 - Glhs u1) / (u2 - u1) < F ((⌊u1⌋₊ + 1 : ℕ) : ℝ) := by
      rw [← hslope2]
      have h1 : -alphaC * ((Real.log ξ2) ^ 2 + 2 * Real.log ξ2 / ξ2 + 1 / ξ2 ^ 2) -
          β * (Real.log ξ2 + 1 / ξ2) ≤
          -alphaC * (Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ)) ^ 2 -
            β * Real.log ((⌊u1⌋₊ + 1 : ℕ) : ℝ) := by
        have ha1 := mul_le_mul_of_nonneg_left hlog_sq (le_of_lt hα_pos)
        have hb1 := mul_le_mul_of_nonneg_left hlog_inc (by norm_num : (0 : ℝ) ≤ β)
        linarith
      have h2 :
          -alphaC * (Real.log ξ2) ^ 2 - β * Real.log ξ2 -
            2 * alphaC * Real.log ξ2 / ξ2 - β / ξ2 - alphaC / ξ2 ^ 2 =
          -alphaC * ((Real.log ξ2) ^ 2 + 2 * Real.log ξ2 / ξ2 + 1 / ξ2 ^ 2) -
            β * (Real.log ξ2 + 1 / ξ2) := by ring
      linarith
    have hchain : (Glhs u2 - Glhs u1) / (u2 - u1) <
        (Grhs u2 - Grhs u1) / (u2 - u1) +
        (s2 - 1 - 2 * s2 / y) * (s2 * d_seq (⌊s2 * u1⌋₊ + 1) + d_seq (⌊u1⌋₊ + 1)) := by
      rw [← hslope1]
      exact lt_of_lt_of_le hGlhs_lt_F hpt1
    have hdu_pos : 0 < u2 - u1 := sub_pos.mpr hu_lt
    have hmul := mul_lt_mul_of_pos_right hchain hdu_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hdu_pos), add_mul, div_mul_cancel₀ _ (ne_of_gt hdu_pos)] at hmul
    have hs1 := stepInt_sub_on_no_nat d_seq (le_trans (le_of_lt ha_pos) hu1_ge) hu_lt hno_nat1
    have hs2u1_nn : 0 ≤ s2 * u1 :=
      mul_nonneg (le_of_lt hs2_pos) (le_trans (le_of_lt ha_pos) hu1_ge)
    have hs2 := stepInt_sub_on_no_nat d_seq hs2u1_nn
      (mul_lt_mul_of_pos_left hu_lt hs2_pos) hno_nat2
    have hstep_comb :
        (stepInt d_seq (s2 * u2) - stepInt d_seq (s2 * u1)) +
        (stepInt d_seq u2 - stepInt d_seq u1) =
        (s2 * d_seq (⌊s2 * u1⌋₊ + 1) + d_seq (⌊u1⌋₊ + 1)) * (u2 - u1) := by
      rw [hs1, hs2]; ring
    rw [hstep_comb]
    linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩)
    (fun j _ => hsub_step j)
  have htel_fn : ∀ g : ℝ → ℝ,
      ∑ j : Fin M, (g (t j.succ) - g (t j.castSucc)) = g b - g a := by
    intro g
    have hrec : ∀ k : ℕ, (hk : k ≤ M) →
        (∑ j : Fin M, if j.1 < k then g (t j.succ) - g (t j.castSucc) else 0) =
          g (t ⟨k, Nat.lt_succ_of_le hk⟩) - g (t 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let jk : Fin M := ⟨k, by omega⟩
        have hsp :
            (∑ j : Fin M, if j.1 < k + 1 then g (t j.succ) - g (t j.castSucc) else 0) =
            (∑ j : Fin M, if j.1 < k then g (t j.succ) - g (t j.castSucc) else 0) +
            (g (t jk.succ) - g (t jk.castSucc)) := by
          have hterm : ∀ j : Fin M,
              (if j.1 < k + 1 then g (t j.succ) - g (t j.castSucc) else 0) =
              (if j.1 < k then g (t j.succ) - g (t j.castSucc) else 0) +
              (if j = jk then g (t j.succ) - g (t j.castSucc) else 0) := by
            intro j
            by_cases hj : j = jk
            · subst hj
              have h1 : jk.1 < k + 1 := by simp [jk]
              have h2 : ¬ (jk.1 < k) := by simp [jk]
              simp [h1, h2]
            · have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
              have heq : j.1 < k + 1 ↔ j.1 < k := by omega
              simp [hj, heq]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        rw [hsp, ih (by omega)]
        have h1 : jk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
        have h2 : jk.castSucc = ⟨k, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
        rw [h1, h2]; ring
    have hfull := hrec M le_rfl
    have hcond : ∀ j : Fin M, j.1 < M := fun j => j.2
    simp only [hcond, ite_true] at hfull
    rw [hfull, show (⟨M, Nat.lt_succ_of_le le_rfl⟩ : Fin (M + 1)) = Fin.last M from Fin.ext rfl,
      ht0, htM]
  have htel_lhs : ∑ j : Fin M, (Glhs (t j.succ) - Glhs (t j.castSucc)) = Glhs b - Glhs a :=
    htel_fn Glhs
  have htel_rhs :
      ∑ j : Fin M,
        ((s2 - 1 - 2 * s2 / y) *
          ((stepInt d_seq (s2 * t j.succ) - stepInt d_seq (s2 * t j.castSucc)) +
           (stepInt d_seq (t j.succ) - stepInt d_seq (t j.castSucc))) +
         (Grhs (t j.succ) - Grhs (t j.castSucc))) =
      (s2 - 1 - 2 * s2 / y) * (stepInt d_seq y - stepInt d_seq a) + (Grhs b - Grhs a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [htel_fn (fun x => stepInt d_seq (s2 * x)), htel_fn (stepInt d_seq), htel_fn Grhs]
    have hs2b : s2 * b = y := mul_div_cancel₀ y (ne_of_gt hs2_pos)
    have hs2a : s2 * a = b := by
      simp only [a, b]
      field_simp [ne_of_gt hs2_pos]
      exact hs2_sq
    rw [hs2b, hs2a]
    ring
  rw [htel_lhs, htel_rhs] at hsum_lt
  have hstep_y : stepInt d_seq y = y * F y := by
    rw [hF_def y (by linarith only [hy]), mul_div_cancel₀ _ (by linarith only [hy])]
  have hstep_a : stepInt d_seq a = a * F a := by
    rw [hF_def a ha_pos, mul_div_cancel₀ _ (ne_of_gt ha_pos)]
  rw [hstep_y, hstep_a] at hsum_lt
  have hFa_gt : -alphaC * (Real.log a) ^ 2 - β * Real.log a < F a :=
    hF_gt a (by simp only [a]; linarith only [hy]) (by simp only [a]; linarith only [hy])
  have htwoF_lt : 2 * F y - F a <
      -alphaC * (Real.log y) ^ 2 - (2 * alphaC * Real.log 2 + β) * Real.log y +
        alphaC * (Real.log 2) ^ 2 - β * Real.log 2 := by
    have hla : Real.log a = Real.log y - Real.log 2 :=
      Real.log_div (by linarith only [hy]) (by norm_num)
    rw [hla] at hFa_gt
    have hexp : -alphaC * (Real.log y - Real.log 2) ^ 2 - β * (Real.log y - Real.log 2) =
        -alphaC * (Real.log y) ^ 2 + 2 * alphaC * Real.log 2 * Real.log y -
          alphaC * (Real.log 2) ^ 2 - β * Real.log y + β * Real.log 2 := by ring
    rw [hexp] at hFa_gt
    simp only [β] at hFa_gt ⊢
    linarith only [hF_le, hFa_gt]
  have hfac_pos : 0 < s2 - 1 - 2 * s2 / y := by
    have h1 : 2 * s2 / y < 2 * 1.5 / 1700 := by
      have : 2 * s2 < 2 * 1.5 := by linarith only [hs2_b.2]
      calc
        2 * s2 / y < 2 * 1.5 / y := div_lt_div_of_pos_right this (by linarith only [hy])
        _ < 2 * 1.5 / 1700 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hy
    linarith only [hs2_b.1, h1]
  have hcomb : Glhs b - Glhs a <
      (s2 - 1 - 2 * s2 / y) * (y / 2) *
        (-alphaC * (Real.log y) ^ 2 - (2 * alphaC * Real.log 2 + β) * Real.log y +
          alphaC * (Real.log 2) ^ 2 - β * Real.log 2) +
      (Grhs b - Grhs a) := by
    have hstep_rw : y * F y - a * F a = (y / 2) * (2 * F y - F a) := by simp only [a]; ring
    rw [hstep_rw] at hsum_lt
    have hmul := mul_lt_mul_of_pos_left htwoF_lt
      (mul_pos hfac_pos (by linarith only [hy] : (0 : ℝ) < y / 2))
    linarith only [hsum_lt, hmul]
  let denom : ℝ := b - a
  have hdenom_pos : 0 < denom := sub_pos.mpr hab
  have hdenom_eq : denom = y * (s2 - 1) / 2 := by
    simp only [denom, a, b]
    field_simp [ne_of_gt hs2_pos]
    nlinarith only [hs2_sq]
  have hdiv_comb := div_lt_div_of_pos_right hcomb hdenom_pos
  have hly : Real.log a = Real.log y - Real.log 2 :=
    Real.log_div (by linarith only [hy]) (by norm_num)
  have hlb : Real.log b = Real.log y - Real.log 2 / 2 := by
    simp only [b]
    rw [Real.log_div (by linarith only [hy]) (ne_of_gt hs2_pos), Real.log_sqrt (by norm_num)]
  have hl11a : Real.log ((11 : ℝ) / 4 * a) = Real.log ((11 : ℝ) / 4) + Real.log y - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt ha_pos), hly]; ring
  have hl11b : Real.log ((11 : ℝ) / 4 * b) =
      Real.log ((11 : ℝ) / 4) + Real.log y - Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), hlb]; ring
  let ly : ℝ := Real.log y
  let l2 : ℝ := Real.log 2
  let l11 : ℝ := Real.log ((11 : ℝ) / 4)
  have hs2_lo : (141421 : ℝ) / 100000 < s2 := hs2_b.1
  have hs2_hi : s2 < (141422 : ℝ) / 100000 := hs2_b.2
  have hl2_lo : (69313 : ℝ) / 100000 < l2 := log_two_bounds.1
  have hl2_hi : l2 < (69316 : ℝ) / 100000 := log_two_bounds.2
  have hl11_lo : (101158 : ℝ) / 100000 < l11 := log_11_4_bounds.1
  have hl11_hi : l11 < (101162 : ℝ) / 100000 := log_11_4_bounds.2
  have hden_lo : (24058 : ℝ) / 10000 < 2 + (2 - s2) * l2 := by
    nlinarith only [hs2_lo, hs2_hi, hl2_lo, hl2_hi]
  have hden_hi : 2 + (2 - s2) * l2 < (24061 : ℝ) / 10000 := by
    nlinarith only [hs2_lo, hs2_hi, hl2_lo, hl2_hi]
  have hRHS_id :
      ((s2 - 1 - 2 * s2 / y) * (y / 2) *
          (-alphaC * ly ^ 2 - (2 * alphaC * l2 + β) * ly + alphaC * l2 ^ 2 - β * l2) +
        (Grhs b - Grhs a)) / denom - (Glhs b - Glhs a) / denom =
      -( ((s2 - 1) * l2 + s2) / s2 * β +
         ((2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11) /
           (8 * (2 + (2 - s2) * l2)) +
         (-(2 + s2) / (2 + (2 - s2) * l2) * (ly ^ 2 / y) -
          ((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) * (ly / y) +
          ((11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
            (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2) / y -
          s2 / (2 + (2 - s2) * l2) / y ^ 2) ) := by
    have hGrhs_exp : Grhs b - Grhs a =
        (1 / 2 : ℝ) * (b * (l11 + ly - l2 / 2) - b) + (1 / 2 : ℝ) * (ly - l2 / 2) -
        ((1 / 2 : ℝ) * (a * (l11 + ly - l2) - a) + (1 / 2 : ℝ) * (ly - l2)) := by
      simp only [Grhs, hl11b, hl11a, hlb, hly, l11, ly, l2]
    have hGlhs_exp : Glhs b - Glhs a =
        (-alphaC * (b * (ly - l2 / 2) ^ 2 - 2 * b * (ly - l2 / 2) + 2 * b) -
          β * (b * (ly - l2 / 2) - b) - alphaC * (ly - l2 / 2) ^ 2 - β * (ly - l2 / 2) +
          alphaC / b) -
        (-alphaC * (a * (ly - l2) ^ 2 - 2 * a * (ly - l2) + 2 * a) -
          β * (a * (ly - l2) - a) - alphaC * (ly - l2) ^ 2 - β * (ly - l2) + alphaC / a) := by
      simp only [Glhs, hlb, hly, ly, l2]
    rw [hGrhs_exp, hGlhs_exp, hdenom_eq]
    exact rhs_algebraic_identity s2 y ly l2 l11 β hs2_sq (ne_of_gt hs2_pos)
      (by linarith only [hs2_lo]) (by linarith only [hy]) (by linarith only [hden_lo])
  have hneg_total :
      ((s2 - 1) * l2 + s2) / s2 * β +
      ((2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11) /
        (8 * (2 + (2 - s2) * l2)) +
      (-(2 + s2) / (2 + (2 - s2) * l2) * (ly ^ 2 / y) -
       ((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) * (ly / y) +
       ((11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
         (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2) / y -
       s2 / (2 + (2 - s2) * l2) / y ^ 2) < 0 := by
    have hsub_pos :
        0 < ((s2 - 1 - 2 * s2 / y) * (y / 2) *
              (-alphaC * ly ^ 2 - (2 * alphaC * l2 + β) * ly + alphaC * l2 ^ 2 - β * l2) +
            (Grhs b - Grhs a)) / denom - (Glhs b - Glhs a) / denom := by
      linarith only [hdiv_comb]
    linarith only [hRHS_id, hsub_pos]
  have hl2_sq_lo : ((69313 : ℝ) / 100000) ^ 2 < l2 ^ 2 := by nlinarith only [hl2_lo]
  have hc0_gt : (86 : ℝ) / 1000 <
      ((s2 - 1) * l2 + s2) / s2 * β +
      ((2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11) /
        (8 * (2 + (2 - s2) * l2)) := by
    have h1 : (493 : ℝ) / 1000 < ((s2 - 1) * l2 + s2) / s2 * β := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hs2_pos]
      simp only [β]
      nlinarith only [hs2_lo, hs2_hi, hl2_lo]
    have hnum_gt : -(7832 : ℝ) / 1000 <
        (2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11 := by
      have ha1 : (281 : ℝ) / 1000 < (2 - s2) * l2 ^ 2 := by
        nlinarith only [hs2_hi, hl2_sq_lo]
      have ha2 : (2 - s2) * (l11 - 1) < (69 : ℝ) / 10000 := by
        nlinarith only [hs2_lo, hs2_hi, hl11_lo, hl11_hi]
      have ha2_pos : 0 < (2 - s2) * (l11 - 1) :=
        mul_pos (by linarith only [hs2_hi]) (by linarith only [hl11_lo])
      have ha3 : 4 * (2 - s2) * (l11 - 1) * l2 < (192 : ℝ) / 10000 := by
        have : 4 * (2 - s2) * (l11 - 1) * l2 = 4 * ((2 - s2) * (l11 - 1)) * l2 := by ring
        rw [this]
        nlinarith only [ha2, ha2_pos, hl2_hi, hl2_lo]
      linarith only [ha1, ha3, hl11_hi]
    have h2 : -(407 : ℝ) / 1000 <
        ((2 - s2) * l2 ^ 2 - 4 * (2 - s2) * (l11 - 1) * l2 - 8 * l11) /
          (8 * (2 + (2 - s2) * l2)) := by
      rw [lt_div_iff₀ (by linarith only [hden_lo])]
      nlinarith only [hden_lo, hden_hi, hnum_gt]
    linarith only [h1, h2]
  have hlog1700_hi : Real.log 1700 < (744 : ℝ) / 100 := log_1700_lt
  have hanti := log_div_antitone (le_of_lt hy)
  have hly_y : ly / y < (744 : ℝ) / 170000 := by
    have h1 : Real.log 1700 / 1700 < (744 : ℝ) / 170000 := by linarith only [hlog1700_hi]
    exact lt_of_le_of_lt hanti.1 h1
  have hly2_y : ly ^ 2 / y < (744 : ℝ) ^ 2 / 17000000 := by
    have hsq : (Real.log 1700) ^ 2 < ((744 : ℝ) / 100) ^ 2 :=
      pow_lt_pow_left₀ hlog1700_hi (Real.log_nonneg (by norm_num)) (by norm_num)
    have h1 : (Real.log 1700) ^ 2 / 1700 < (744 : ℝ) ^ 2 / 17000000 := by linarith only [hsq]
    exact lt_of_le_of_lt hanti.2 h1
  have h1_y : 1 / y < 1 / 1700 := one_div_lt_one_div_of_lt (by norm_num) hy
  have h1_y2 : 1 / y ^ 2 < 1 / 1700 ^ 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by nlinarith only [hy])
  have hly_nn : 0 ≤ ly / y :=
    div_nonneg (Real.log_nonneg (by linarith only [hy])) (by linarith only [hy])
  have hly2_nn : 0 ≤ ly ^ 2 / y := div_nonneg (sq_nonneg _) (by linarith only [hy])
  have hc1 : (2 + s2) / (2 + (2 - s2) * l2) < 3 / 2 := by
    rw [div_lt_iff₀ (by linarith only [hden_lo])]; linarith only [hs2_hi, hden_lo]
  have hc2 : (4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2) < 6 := by
    have hfrac : (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2) < 3 := by
      rw [div_lt_iff₀ (by linarith only [hden_lo])]; nlinarith only [hs2_hi, hl2_hi, hden_lo]
    simp only [β]
    linarith only [hs2_hi, hfrac]
  have hc3 : -(3 : ℝ) < (11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
      (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2 := by
    have hfrac : 1 < (11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) := by
      rw [lt_div_iff₀ (by linarith only [hden_lo])]; nlinarith only [hs2_lo, hl2_sq_lo, hden_hi]
    simp only [β]
    nlinarith only [hs2_lo, hs2_hi, hl2_lo, hl2_hi, hfrac]
  have hc4 : s2 / (2 + (2 - s2) * l2) < 1 := by
    rw [div_lt_one (by linarith only [hden_lo])]; linarith only [hs2_hi, hden_lo]
  have hg_gt : -(8 : ℝ) / 100 <
      -(2 + s2) / (2 + (2 - s2) * l2) * (ly ^ 2 / y) -
      ((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) * (ly / y) +
      ((11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
        (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2) / y -
      s2 / (2 + (2 - s2) * l2) / y ^ 2 := by
    have ht1 : -(3 / 2 : ℝ) * (ly ^ 2 / y) ≤
        -(2 + s2) / (2 + (2 - s2) * l2) * (ly ^ 2 / y) := by
      have : -(3 / 2 : ℝ) ≤ -(2 + s2) / (2 + (2 - s2) * l2) := by
        rw [neg_div]; linarith only [hc1]
      exact mul_le_mul_of_nonneg_right this hly2_nn
    have ht2 : -(6 : ℝ) * (ly / y) ≤
        -((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) * (ly / y) := by
      have : -(6 : ℝ) ≤ -((4 + 2 * s2) * β + (5 + 3 * s2) * l2 / (2 + (2 - s2) * l2)) := by
        linarith only [hc2]
      exact mul_le_mul_of_nonneg_right this hly_nn
    have ht3 : -(3 : ℝ) / y ≤
        ((11 + 7 * s2) * l2 ^ 2 / (4 * (2 + (2 - s2) * l2)) -
          (5 + 3 * s2) * β * l2 - (s2 + 1) * l2 / 2) / y :=
      div_le_div_of_nonneg_right (le_of_lt hc3) (by linarith only [hy])
    have ht4 : -(1 : ℝ) / y ^ 2 ≤ -(s2 / (2 + (2 - s2) * l2) / y ^ 2) := by
      have hdiv4 := div_le_div_of_nonneg_right (le_of_lt hc4) (sq_nonneg y)
      have hneg : -(1 : ℝ) / y ^ 2 = -(1 / y ^ 2) := by ring
      linarith only [hdiv4, hneg]
    have hnum : -(8 : ℝ) / 100 <
        -(3 / 2 : ℝ) * ((744 : ℝ) ^ 2 / 17000000) - 6 * ((744 : ℝ) / 170000) -
          3 * (1 / 1700) - 1 * (1 / 1700 ^ 2) := by norm_num
    have heq4 : -(s2 / (2 + (2 - s2) * l2) / y ^ 2) =
        -s2 / (2 + (2 - s2) * l2) / y ^ 2 := by ring
    have heq3 : -(3 : ℝ) / y = -3 * (1 / y) := by ring
    have heq1 : -(1 : ℝ) / y ^ 2 = -1 * (1 / y ^ 2) := by ring
    linarith only [ht1, ht2, ht3, ht4, heq4, heq3, heq1, hly2_y, hly_y, h1_y, h1_y2, hnum]
  linarith only [hneg_total, hc0_gt, hg_gt]

private lemma base_case_bound {x : ℝ} (hx100 : 100 ≤ x) (hx1700 : x ≤ 1700) :
    ((Real.log x) ^ 2 / 4 + 67 / 100) +
      ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x <
      alphaC * (Real.log x) ^ 2 + (41 / 100 : ℝ) * Real.log x := by
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have hα := alphaC_bounds
  have hl100 : (460 : ℝ) / 100 < Real.log 100 := by
    have : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
      have h : (100 : ℝ) = 2 ^ (2 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
      rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    linarith [h2.1, h5.1, this]
  have hl500_lo : (621 : ℝ) / 100 < Real.log 500 := by
    have : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
      have h : (500 : ℝ) = 2 ^ (2 : ℕ) * 5 ^ (3 : ℕ) := by norm_num
      rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    linarith [h2.1, h5.1, this]
  have hl500_hi : Real.log 500 < (622 : ℝ) / 100 := by
    have : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
      have h : (500 : ℝ) = 2 ^ (2 : ℕ) * 5 ^ (3 : ℕ) := by norm_num
      rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    linarith [h2.2, h5.2, this]
  have hl1700_hi : Real.log 1700 < (744 : ℝ) / 100 := log_1700_lt
  have hx_pos : 0 < x := by linarith
  have hlog_inc : Real.log (x + 1) ≤ Real.log x + 1 / x := by
    have h1 : Real.log (x + 1) = Real.log x + Real.log (1 + 1 / x) := by
      rw [← Real.log_mul (ne_of_gt hx_pos) (by positivity)]
      congr 1; field_simp [ne_of_gt hx_pos]
    have h2 : Real.log (1 + 1 / x) ≤ 1 / x := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
      linarith
    linarith
  let L : ℝ := Real.log x
  by_cases h500 : x ≤ 500
  · have hL_lo : (460 : ℝ) / 100 < L := lt_of_lt_of_le hl100 (Real.log_le_log (by norm_num) hx100)
    have hL_hi : L < (622 : ℝ) / 100 := lt_of_le_of_lt (Real.log_le_log hx_pos h500) hl500_hi
    have hLp_hi : Real.log (x + 1) < (623 : ℝ) / 100 := by
      have h1 : 1 / x ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hx100
      linarith
    have hLp_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have herr : ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x <
        (135 : ℝ) / 1000 := by
      have hnum : (Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100 <
          (135 : ℝ) / 10 := by nlinarith
      calc
        ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x
          < ((135 : ℝ) / 10) / x := div_lt_div_of_pos_right hnum hx_pos
        _ ≤ ((135 : ℝ) / 10) / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx100
        _ = (135 : ℝ) / 1000 := by norm_num
    have hq_ge : (14 : ℝ) / 100 <
        (alphaC - 1 / 4) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 := by
      have h1 : (20780 / 100000 - 1 / 4 : ℝ) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 ≤
          (alphaC - 1 / 4) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 := by
        nlinarith [hα.1]
      have hprod : 0 ≤ (L - 460 / 100) * (622 / 100 - L) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  · push Not at h500
    have hL_lo : (621 : ℝ) / 100 < L :=
      lt_of_lt_of_le hl500_lo (Real.log_le_log (by norm_num) (le_of_lt h500))
    have hL_hi : L < (744 : ℝ) / 100 := lt_of_le_of_lt (Real.log_le_log hx_pos hx1700) hl1700_hi
    have hLp_hi : Real.log (x + 1) < (745 : ℝ) / 100 := by
      have h1 : 1 / x ≤ 1 / 500 := one_div_le_one_div_of_le (by norm_num) (le_of_lt h500)
      linarith
    have hLp_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have herr : ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x <
        (37 : ℝ) / 1000 := by
      have hnum : (Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100 <
          (185 : ℝ) / 10 := by nlinarith
      calc
        ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x
          < ((185 : ℝ) / 10) / x := div_lt_div_of_pos_right hnum hx_pos
        _ ≤ ((185 : ℝ) / 10) / 500 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt h500)
        _ = (37 : ℝ) / 1000 := by norm_num
    have hq_ge : (40 : ℝ) / 1000 <
        (alphaC - 1 / 4) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 := by
      have h1 : (20780 / 100000 - 1 / 4 : ℝ) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 ≤
          (alphaC - 1 / 4) * L ^ 2 + (41 / 100 : ℝ) * L - 67 / 100 := by
        nlinarith [hα.1]
      have hprod : 0 ≤ (L - 621 / 100) * (744 / 100 - L) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith

private lemma leading_submatrix_cp {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hcp : CompletelyPivoted A) :
    CompletelyPivoted (A.submatrix (Fin.castLE (by omega : k + 1 ≤ n + 1))
      (Fin.castLE (by omega : k + 1 ≤ n + 1))) := by
  let B := A.submatrix (Fin.castLE (by omega : k + 1 ≤ n + 1))
    (Fin.castLE (by omega : k + 1 ≤ n + 1))
  have hlead_eq : ∀ (j : ℕ) (hj : j ≤ k + 1), lead B j hj = lead A j (by omega) := by
    intro j hj
    unfold lead B
    congr 1
  have hbord_eq : ∀ (j : ℕ) (hj : j ≤ k) (a b : Fin (k + 1)),
      bordered B j hj a b =
        bordered A j (by omega) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) := by
    intro j hj a b
    unfold bordered B
    congr 1
    ext p q
    simp only [Matrix.submatrix_apply, border]
    split_ifs <;> rfl
  refine ⟨fun j hj => ?_, fun j hj a b ha hb => ?_⟩
  · rw [hlead_eq j hj]; exact hcp.1 j (by omega)
  · rw [hbord_eq j hj a b, hlead_eq (j + 1) (by omega)]
    exact hcp.2 j (by omega) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) ha hb

private lemma growth_factor_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) ^ (0.2079 * Real.log (a : ℝ) + 0.91)) ≤
      ((b : ℝ) ^ (0.2079 * Real.log (b : ℝ) + 0.91)) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith) hab'
  have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1
  have hexp_nn : 0 ≤ 0.2079 * Real.log (a : ℝ) + 0.91 := by linarith
  have hexp_le : 0.2079 * Real.log (a : ℝ) + 0.91 ≤ 0.2079 * Real.log (b : ℝ) + 0.91 := by linarith
  calc
    (a : ℝ) ^ (0.2079 * Real.log (a : ℝ) + 0.91)
      ≤ (b : ℝ) ^ (0.2079 * Real.log (a : ℝ) + 0.91) :=
        Real.rpow_le_rpow (by linarith) hab' hexp_nn
    _ ≤ (b : ℝ) ^ (0.2079 * Real.log (b : ℝ) + 0.91) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le

private lemma large_N_log_bound (N : ℕ) (hN100 : 100 < N) (q : ℕ → ℝ)
    (hq_le : ∀ i : ℕ, q i ≤ q 1)
    (hw : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∑ i ∈ Finset.Icc 1 m, q i ≤ ((m : ℝ) / 2) * Real.log (m : ℝ) + (m : ℝ) * q m)
    (hlin_q : ∀ k ℓ : ℕ, 1 ≤ ℓ → ℓ < k → k + ℓ ≤ N →
      (41 : ℝ) / 100 ≤ (ℓ : ℝ) / (k : ℝ) → (ℓ : ℝ) / (k : ℝ) ≤ (42 : ℝ) / 100 →
      ∑ i ∈ Finset.Icc 1 k, q i ≤
        ((k : ℝ) / 2) * Real.log (((11 : ℝ) / 4) * (k : ℝ)) +
          ((k - ℓ : ℕ) : ℝ) * q (k + ℓ) + (ℓ : ℝ) * q k) :
    q 1 - q N ≤ (0.2079 * Real.log (N : ℝ) + 0.91) * Real.log (N : ℝ) := by
  let d_seq : ℕ → ℝ := fun i => q i - q 1
  have hd_nonpos : ∀ i : ℕ, d_seq i ≤ 0 := fun i => by simp only [d_seq]; linarith [hq_le i]
  let F : ℝ → ℝ := fun x => stepInt d_seq x / x
  have hF_base : ∀ x : ℝ, 100 ≤ x → x ≤ min 1700 (N : ℝ) →
      -alphaC * (Real.log x) ^ 2 - (41 / 100 : ℝ) * Real.log x < F x := by
    intro x hx100 hx_hi
    have hx1700 : x ≤ 1700 := le_trans hx_hi (min_le_left _ _)
    have hxN : x ≤ (N : ℝ) := le_trans hx_hi (min_le_right _ _)
    have hx_pos : 0 < x := by linarith
    obtain ⟨fl, hfl_eq⟩ : ∃ fl : ℕ, ⌊x⌋₊ = fl := ⟨⌊x⌋₊, rfl⟩
    have hfl1 : 1 ≤ fl := by
      have : (100 : ℕ) ≤ fl := by rw [← hfl_eq]; exact Nat.le_floor (by norm_num; linarith)
      omega
    have hflN : fl ≤ N := by rw [← hfl_eq]; exact Nat.floor_le_of_le (by exact_mod_cast hxN)
    have hfl_le_x : (fl : ℝ) ≤ x := hfl_eq ▸ Nat.floor_le (le_of_lt hx_pos)
    have hgm_fl := wilkinson_duality q hw fl hfl1 hflN
    have hgm_h := gm_harmonic_bound fl hfl1
    have hsum_fl : -∑ i ∈ Finset.Icc 1 fl, d_seq i ≤
        (fl : ℝ) * ((Real.log (fl : ℝ)) ^ 2 / 4 + 67 / 100) := by
      have hfl_pos : (0 : ℝ) < (fl : ℝ) := by exact_mod_cast hfl1
      have heq : -∑ i ∈ Finset.Icc 1 fl, d_seq i = ∑ i ∈ Finset.Icc 1 fl, (q 1 - q i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [d_seq]; ring
      rw [heq]
      have hcomb : (∑ i ∈ Finset.Icc 1 fl, (q 1 - q i)) / (fl : ℝ) ≤
          (Real.log (fl : ℝ)) ^ 2 / 4 + 67 / 100 := le_trans hgm_fl hgm_h
      exact (div_le_iff₀ hfl_pos).mp hcomb |> fun h => by linarith
    have hlog_fl : Real.log (fl : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hfl1) hfl_le_x
    have hlog_fl_nn : 0 ≤ Real.log (fl : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hfl1)
    have hsum_fl2 : -(∑ i ∈ Finset.Icc 1 fl, d_seq i) / x ≤
        (Real.log x) ^ 2 / 4 + 67 / 100 := by
      have h1 : (fl : ℝ) * ((Real.log (fl : ℝ)) ^ 2 / 4 + 67 / 100) ≤
          x * ((Real.log x) ^ 2 / 4 + 67 / 100) := by
        have hsq : (Real.log (fl : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
          pow_le_pow_left₀ hlog_fl_nn hlog_fl 2
        have h2 : (Real.log (fl : ℝ)) ^ 2 / 4 + 67 / 100 ≤
            (Real.log x) ^ 2 / 4 + 67 / 100 := by linarith
        exact mul_le_mul hfl_le_x h2 (by positivity) (le_of_lt hx_pos)
      exact (div_le_iff₀ hx_pos).mpr (by linarith)
    have htail : -((x - (fl : ℝ)) * d_seq (fl + 1)) / x ≤
        ((Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100) / x := by
      have hxf_nn : 0 ≤ x - (fl : ℝ) := by linarith
      have hxf_le1 : x - (fl : ℝ) ≤ 1 := by
        have := Nat.lt_floor_add_one x
        rw [hfl_eq] at this; linarith
      by_cases hfl1N : fl + 1 ≤ N
      · have hwp := wilkinson_pointwise q hw (fl + 1) (by omega) hfl1N
        have hgm := gm_harmonic_bound (fl + 1) (by omega)
        have hfl1_le : ((fl + 1 : ℕ) : ℝ) ≤ x + 1 := by
          have : ((fl + 1 : ℕ) : ℝ) = (fl : ℝ) + 1 := by simp
          linarith
        have hl_le : Real.log ((fl + 1 : ℕ) : ℝ) ≤ Real.log (x + 1) :=
          Real.log_le_log (by positivity) hfl1_le
        have hl_nn : 0 ≤ Real.log ((fl + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ fl + 1))
        have hsq_le : (Real.log ((fl + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (x + 1)) ^ 2 :=
          pow_le_pow_left₀ hl_nn hl_le 2
        have hneg_d : -d_seq (fl + 1) ≤
            (Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100 := by
          simp only [d_seq]; linarith
        have hmul : (x - (fl : ℝ)) * (-d_seq (fl + 1)) ≤
            (Real.log (x + 1)) ^ 2 / 4 + Real.log (x + 1) / 2 + 67 / 100 := by
          have hnn : 0 ≤ -d_seq (fl + 1) := by linarith [hd_nonpos (fl + 1)]
          nlinarith
        have : -((x - (fl : ℝ)) * d_seq (fl + 1)) = (x - (fl : ℝ)) * (-d_seq (fl + 1)) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right hmul (le_of_lt hx_pos)
      · have hfl_eq_N : fl = N := by omega
        have hx_eq_N : x = (N : ℝ) := le_antisymm hxN (hfl_eq_N ▸ hfl_le_x)
        have h0 : x - (fl : ℝ) = 0 := by rw [hx_eq_N, hfl_eq_N, sub_self]
        rw [h0, zero_mul, neg_zero, zero_div]
        have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        positivity
    have hF_split : -F x = -(∑ i ∈ Finset.Icc 1 fl, d_seq i) / x +
        -((x - (fl : ℝ)) * d_seq (fl + 1)) / x := by
      simp only [F, stepInt, hfl_eq]; ring
    have hbase := base_case_bound hx100 hx1700
    linarith
  have hF_all : ∀ x : ℝ, 100 ≤ x → x ≤ (N : ℝ) →
      -alphaC * (Real.log x) ^ 2 - (41 / 100 : ℝ) * Real.log x < F x := by
    by_contra hcontra
    push Not at hcontra
    rcases hcontra with ⟨x0, hx0_100, hx0_N, hx0_le⟩
    let hfun : ℝ → ℝ := fun x =>
      F x + alphaC * (Real.log x) ^ 2 + (41 / 100 : ℝ) * Real.log x
    have hcont : ContinuousOn hfun (Set.Icc 100 (N : ℝ)) := by
      have hc_step : ContinuousOn (stepInt d_seq) (Set.Icc 100 (N : ℝ)) :=
        (stepInt_continuousOn d_seq).mono (fun x hx => le_trans (by norm_num) hx.1)
      have hc_F : ContinuousOn F (Set.Icc 100 (N : ℝ)) :=
        hc_step.div continuousOn_id (fun x hx => by linarith [hx.1])
      have hc_log : ContinuousOn Real.log (Set.Icc 100 (N : ℝ)) :=
        Real.continuousOn_log.mono (fun x hx => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hx.1])
      exact (hc_F.add ((hc_log.pow 2).const_mul alphaC)).add
        (hc_log.const_mul (41 / 100 : ℝ))
    let S : Set ℝ := { x ∈ Set.Icc 100 (N : ℝ) | hfun x ≤ 0 }
    have hS_ne : S.Nonempty := ⟨x0, ⟨hx0_100, hx0_N⟩, by simp only [hfun]; linarith⟩
    have hS_closed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨100, fun x hx => hx.1.1⟩
    obtain ⟨y, hy_eq⟩ : ∃ y : ℝ, sInf S = y := ⟨sInf S, rfl⟩
    have hy_mem : y ∈ S := hy_eq ▸ hS_closed.csInf_mem hS_ne hS_bdd
    have hy_100 : 100 ≤ y := hy_mem.1.1
    have hy_N : y ≤ (N : ℝ) := hy_mem.1.2
    have hy_le : F y ≤ -alphaC * (Real.log y) ^ 2 - (41 / 100 : ℝ) * Real.log y := by
      have := hy_mem.2; simp only [hfun] at this; linarith
    have hy_gt1700 : 1700 < y := by
      by_contra hle1700
      push Not at hle1700
      have hgt := hF_base y hy_100 (le_min hle1700 hy_N)
      linarith
    have hF_gt_y : ∀ x : ℝ, 100 ≤ x → x < y →
        -alphaC * (Real.log x) ^ 2 - (41 / 100 : ℝ) * Real.log x < F x := by
      intro x hx100 hxy
      by_contra hle
      push Not at hle
      have hx_mem : x ∈ S := ⟨⟨hx100, le_trans (le_of_lt hxy) hy_N⟩, by
        simp only [hfun]; linarith⟩
      have := csInf_le hS_bdd hx_mem
      rw [hy_eq] at this
      linarith
    have hpt : ∀ x : ℝ, y / 2 < x → x < y / Real.sqrt 2 →
        F (⌈x⌉₊ : ℝ) ≤
          Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) +
          (Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y) *
            (Real.sqrt 2 * d_seq ⌈Real.sqrt 2 * x⌉₊ + d_seq ⌈x⌉₊) := by
      intro x hx_lo hx_hi
      have hx_ge850 : 850 < x := by linarith
      have hx_pos : 0 < x := by linarith
      let s2 : ℝ := Real.sqrt 2
      have hs2_b := sqrt_two_bounds
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
      have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      obtain ⟨kx, hkx_eq⟩ : ∃ kx : ℕ, ⌈x⌉₊ = kx := ⟨⌈x⌉₊, rfl⟩
      obtain ⟨kl, hkl_eq⟩ : ∃ kl : ℕ, ⌈s2 * x⌉₊ = kl := ⟨⌈s2 * x⌉₊, rfl⟩
      rw [hkx_eq, show ⌈Real.sqrt 2 * x⌉₊ = kl from hkl_eq]
      have hkx_lo : x ≤ (kx : ℝ) := hkx_eq ▸ Nat.le_ceil x
      have hkx_hi : (kx : ℝ) < x + 1 := hkx_eq ▸ Nat.ceil_lt_add_one (le_of_lt hx_pos)
      have hkl_lo : s2 * x ≤ (kl : ℝ) := hkl_eq ▸ Nat.le_ceil (s2 * x)
      have hkl_hi : (kl : ℝ) < s2 * x + 1 := hkl_eq ▸ Nat.ceil_lt_add_one (by positivity)
      have hkl_le_N : kl ≤ N := by
        have hlt : s2 * x < (N : ℝ) := by
          have h1 : s2 * x < y := (lt_div_iff₀' hs2_pos).mp hx_hi
          linarith
        rw [← hkl_eq]
        exact Nat.ceil_le.mpr (le_of_lt hlt)
      have hkx_lt_kl : kx < kl := by
        have hs2_lo : (141421 : ℝ) / 100000 < s2 := hs2_b.1
        have h1 : (kx : ℝ) < (kl : ℝ) := by
          nlinarith only [hs2_lo, hx_ge850, hkx_hi, hkl_lo]
        exact_mod_cast h1
      let ℓx : ℕ := kl - kx
      have hℓ1 : 1 ≤ ℓx := by omega
      have hℓk : ℓx < kx := by
        have hs2_hi : s2 < (141422 : ℝ) / 100000 := hs2_b.2
        have h1 : (kl : ℝ) < 2 * (kx : ℝ) := by
          nlinarith only [hs2_hi, hx_ge850, hkx_lo, hkl_hi]
        have h2 : kl < 2 * kx := by exact_mod_cast h1
        omega
      have hkl_sum : kx + ℓx = kl := Nat.add_sub_of_le (le_of_lt hkx_lt_kl)
      have hkx_pos : (0 : ℝ) < (kx : ℝ) := by linarith
      have hℓ_cast : (ℓx : ℝ) = (kl : ℝ) - (kx : ℝ) := by
        have : (kx : ℝ) + (ℓx : ℝ) = (kl : ℝ) := by exact_mod_cast hkl_sum
        linarith
      have ht_lo : (41 : ℝ) / 100 ≤ (ℓx : ℝ) / (kx : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hkx_pos, hℓ_cast]
        have hs2_lo : (141421 : ℝ) / 100000 < s2 := hs2_b.1
        nlinarith only [hs2_lo, hx_ge850, hkx_hi, hkl_lo]
      have ht_hi : (ℓx : ℝ) / (kx : ℝ) ≤ (42 : ℝ) / 100 := by
        rw [div_le_div_iff₀ hkx_pos (by norm_num), hℓ_cast]
        have hs2_hi : s2 < (141422 : ℝ) / 100000 := hs2_b.2
        nlinarith only [hs2_hi, hx_ge850, hkx_lo, hkl_hi]
      have hkl_le_N' : kx + ℓx ≤ N := by omega
      have hlin := hlin_q kx ℓx hℓ1 hℓk hkl_le_N' ht_lo ht_hi
      rw [hkl_sum] at hlin
      have hsum_d : ∑ i ∈ Finset.Icc 1 kx, d_seq i ≤
          ((kx : ℝ) / 2) * Real.log ((11 : ℝ) / 4 * (kx : ℝ)) +
            ((kx - ℓx : ℕ) : ℝ) * d_seq kl + (ℓx : ℝ) * d_seq kx := by
        have hcard : ∑ i ∈ Finset.Icc 1 kx, d_seq i =
            (∑ i ∈ Finset.Icc 1 kx, q i) - (kx : ℝ) * q 1 := by
          simp only [d_seq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul]
          have : kx + 1 - 1 = kx := by omega
          rw [this]
        have hsub_c : ((kx - ℓx : ℕ) : ℝ) + (ℓx : ℝ) = (kx : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (le_of_lt hℓk)
        have hq1_split : ((kx - ℓx : ℕ) : ℝ) * q 1 + (ℓx : ℝ) * q 1 = (kx : ℝ) * q 1 := by
          rw [← add_mul, hsub_c]
        rw [hcard]
        simp only [d_seq]
        linarith [hlin, hq1_split]
      have hF_kx : F (kx : ℝ) = (∑ i ∈ Finset.Icc 1 kx, d_seq i) / (kx : ℝ) := by
        simp only [F, stepInt_nat]
      have hdiv := div_le_div_of_nonneg_right hsum_d (le_of_lt hkx_pos)
      rw [← hF_kx] at hdiv
      have hlog_kx : Real.log ((11 : ℝ) / 4 * (kx : ℝ)) / 2 ≤
          Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) := by
        have h1 : Real.log ((11 : ℝ) / 4 * (kx : ℝ)) ≤
            Real.log ((11 : ℝ) / 4 * (x + 1)) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log ((11 : ℝ) / 4 * (x + 1)) =
            Real.log ((11 : ℝ) / 4 * x) + Real.log (1 + 1 / x) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [ne_of_gt hx_pos]
        have h3 : Real.log (1 + 1 / x) ≤ 1 / x := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
          linarith
        have h4 : 1 / x / 2 = 1 / (2 * x) := by ring
        linarith
      have hc1_ge : s2 * (s2 - 1 - 2 * s2 / y) ≤ ((kx - ℓx : ℕ) : ℝ) / (kx : ℝ) := by
        have hkl_sub : ((kx - ℓx : ℕ) : ℝ) = 2 * (kx : ℝ) - (kl : ℝ) := by
          have : (kx - ℓx) + kl = 2 * kx := by omega
          have h1 : ((kx - ℓx : ℕ) : ℝ) + (kl : ℝ) = 2 * (kx : ℝ) := by exact_mod_cast this
          linarith
        rw [hkl_sub, le_div_iff₀ hkx_pos]
        have hs2_mul : s2 * s2 = 2 := by nlinarith only [hs2_sq]
        have h2 : s2 * (s2 - 1 - 2 * s2 / y) * (kx : ℝ) =
            (2 - s2) * (kx : ℝ) - (4 / y) * (kx : ℝ) := by
          have ha : s2 * (s2 - 1 - 2 * s2 / y) = 2 - s2 - 4 / y := by
            have hb : s2 * (2 * s2 / y) = 4 / y := by
              rw [mul_div_assoc', show s2 * (2 * s2) = 2 * (s2 * s2) by ring, hs2_mul]
              ring
            rw [mul_sub, mul_sub, mul_one, hs2_mul, hb]
          rw [ha]; ring
        have h3 : 1 < (4 / y) * (kx : ℝ) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
          linarith
        have hs2x : s2 * x ≤ s2 * (kx : ℝ) := mul_le_mul_of_nonneg_left hkx_lo (le_of_lt hs2_pos)
        linarith [h2, h3, hkl_hi, hs2x]
      have hc2_ge : s2 - 1 - 2 * s2 / y ≤ (ℓx : ℝ) / (kx : ℝ) := by
        rw [hℓ_cast, le_div_iff₀ hkx_pos]
        have h1 : s2 ≤ (2 * s2 / y) * (kx : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have hy2k : y < 2 * (kx : ℝ) := by linarith
          have hm := mul_lt_mul_of_pos_left hy2k hs2_pos
          linarith
        have hs2x : s2 * (kx : ℝ) < s2 * x + s2 := by
          have hm := mul_lt_mul_of_pos_left hkx_hi hs2_pos
          linarith
        have hexp : (s2 - 1 - 2 * s2 / y) * (kx : ℝ) =
            s2 * (kx : ℝ) - (kx : ℝ) - (2 * s2 / y) * (kx : ℝ) := by ring
        linarith [hexp, h1, hs2x, hkl_lo]
      have hterm1 : ((kx - ℓx : ℕ) : ℝ) / (kx : ℝ) * d_seq kl ≤
          s2 * (s2 - 1 - 2 * s2 / y) * d_seq kl :=
        mul_le_mul_of_nonpos_right hc1_ge (hd_nonpos kl)
      have hterm2 : (ℓx : ℝ) / (kx : ℝ) * d_seq kx ≤
          (s2 - 1 - 2 * s2 / y) * d_seq kx :=
        mul_le_mul_of_nonpos_right hc2_ge (hd_nonpos kx)
      have hdiv_rw :
          (((kx : ℝ) / 2) * Real.log ((11 : ℝ) / 4 * (kx : ℝ)) +
            ((kx - ℓx : ℕ) : ℝ) * d_seq kl + (ℓx : ℝ) * d_seq kx) / (kx : ℝ) =
          Real.log ((11 : ℝ) / 4 * (kx : ℝ)) / 2 +
            ((kx - ℓx : ℕ) : ℝ) / (kx : ℝ) * d_seq kl +
            (ℓx : ℝ) / (kx : ℝ) * d_seq kx := by
        field_simp [ne_of_gt hkx_pos]
      rw [hdiv_rw] at hdiv
      linarith
    exact inductive_step_contradiction hy_gt1700 F d_seq
      (fun x _ => rfl) hy_le hF_gt_y hpt
  have hFN := hF_all (N : ℝ) (by exact_mod_cast (by omega : 100 ≤ N)) le_rfl
  have hFN_eq : F (N : ℝ) = (∑ i ∈ Finset.Icc 1 N, (q i - q 1)) / (N : ℝ) := by
    simp only [F, stepInt_nat, d_seq]
  have hwN := hw N (by omega) le_rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum_q : ∑ i ∈ Finset.Icc 1 N, (q i - q 1) =
      (∑ i ∈ Finset.Icc 1 N, q i) - (N : ℝ) * q 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : N + 1 - 1 = N := by omega
    rw [this]
  have hFN_le : F (N : ℝ) ≤ Real.log (N : ℝ) / 2 + q N - q 1 := by
    rw [hFN_eq, hsum_q, div_le_iff₀ hN_pos]
    linarith
  have hα_le : alphaC < (0.2079 : ℝ) := lt_trans alphaC_bounds.2 (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdec : (41 : ℝ) / 100 + 1 / 2 = 0.91 := by norm_num
  nlinarith [sq_nonneg (Real.log (N : ℝ))]

private lemma main_induction : ∀ n : ℕ,
    ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), CompletelyPivoted A →
      GrowthAtMost A (((n : ℝ) + 1) ^ (0.2079 * Real.log ((n : ℝ) + 1) + 0.91)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcp
    let N : ℕ := n + 1
    have hN_cast : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
    have hA00_ne : A 0 0 ≠ 0 := by
      have h1 := hcp.1 1 (by omega)
      have heq : lead A 1 (by omega) = A 0 0 := by
        unfold lead
        rw [Matrix.det_fin_one]
        rfl
      rwa [heq] at h1
    have hA00_pos : 0 < |A 0 0| := abs_pos.mpr hA00_ne
    have hprev : ∀ k : ℕ, (hk : k < n) →
        |lead A (k + 1) (by omega) / lead A k (by omega)| ≤
          ((n : ℝ) + 1) ^ (0.2079 * Real.log ((n : ℝ) + 1) + 0.91) * |A 0 0| := by
      intro k hk
      let B := A.submatrix (Fin.castLE (by omega : k + 1 ≤ n + 1))
        (Fin.castLE (by omega : k + 1 ≤ n + 1))
      have hBcp : CompletelyPivoted B := leading_submatrix_cp (le_of_lt hk) A hcp
      have hgrow := ih k hk B hBcp k le_rfl
      have hlead1 : lead B (k + 1) le_rfl = lead A (k + 1) (by omega) := rfl
      have hlead0 : lead B k (by omega) = lead A k (by omega) := rfl
      have hB00 : B 0 0 = A 0 0 := rfl
      rw [hlead1, hlead0, hB00] at hgrow
      have hmono := growth_factor_mono (a := k + 1) (b := n + 1) (by omega) (by omega)
      have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
      rw [hc1, hc2] at hmono
      exact le_trans hgrow (mul_le_mul_of_nonneg_right hmono (abs_nonneg _))
    intro k hk
    by_cases hkn : k < n
    · exact hprev k hkn
    · have hkeq : k = n := by omega
      have hlead_eq : |lead A (k + 1) (by omega) / lead A k (by omega)| =
          |lead A (n + 1) le_rfl / lead A n (by omega)| := by
        congr 1; congr 1
        · exact lead_congr A _ _ (by omega)
        · exact lead_congr A _ _ hkeq
      rw [hlead_eq]
      let p : ℕ → ℝ := fun i =>
        if hi : 1 ≤ i ∧ i ≤ N then
          |lead A (N - i + 1) (by omega) / lead A (N - i) (by omega)|
        else 1
      have hp1 : p 1 = |lead A (n + 1) le_rfl / lead A n (by omega)| := by
        have hc : 1 ≤ 1 ∧ 1 ≤ N := by omega
        simp only [p, hc, and_self, dite_true]
        rfl
      have hpN : p N = |A 0 0| := by
        have hc : 1 ≤ N ∧ N ≤ N := by omega
        simp only [p, hc, and_self, dite_true]
        have h0 : lead A (N - N) (by omega) = 1 := by
          have hsub : lead A (N - N) (by omega) = lead A 0 (by omega) :=
            lead_congr A _ _ (by omega)
          rw [hsub]
          unfold lead
          exact Matrix.det_fin_zero
        have h1 : lead A (N - N + 1) (by omega) = A 0 0 := by
          have hsub : lead A (N - N + 1) (by omega) = lead A 1 (by omega) :=
            lead_congr A _ _ (by omega)
          rw [hsub]
          unfold lead
          rw [Matrix.det_fin_one]
          rfl
        rw [h0, h1, div_one]
      by_cases hex_big : ∃ j : ℕ, 2 ≤ j ∧ j ≤ N ∧ p 1 ≤ p j
      · rcases hex_big with ⟨j, hj2, hjN, hle⟩
        have hkj : N - j < n := by omega
        have hpj : p j = |lead A ((N - j) + 1) (by omega) / lead A (N - j) (by omega)| := by
          have hc : 1 ≤ j ∧ j ≤ N := by omega
          simp only [p, hc, and_self, dite_true]
        rw [← hp1]
        exact le_trans hle (hpj ▸ hprev (N - j) hkj)
      · push Not at hex_big
        have hp_max : ∀ i : ℕ, 1 ≤ i → i ≤ N → p i ≤ p 1 := by
          intro i hi1 hiN
          by_cases hi : i = 1
          · subst hi; exact le_rfl
          · exact le_of_lt (hex_big i (by omega) hiN)
        have hp_pos : ∀ i : ℕ, 0 < p i := by
          intro i
          by_cases hi : 1 ≤ i ∧ i ≤ N
          · simp only [p, hi]
            exact abs_pos.mpr (div_ne_zero (hcp.1 _ _) (hcp.1 _ _))
          · simp [p, hi]
        let q : ℕ → ℝ := fun i =>
          if hi : 1 ≤ i ∧ i ≤ N then Real.log (p i) else Real.log (p N)
        have hq_eq : ∀ i, 1 ≤ i → i ≤ N → q i = Real.log (p i) := by
          intro i h1 h2; simp [q, h1, h2]
        have hq_le : ∀ i : ℕ, q i ≤ q 1 := by
          intro i
          by_cases hi : 1 ≤ i ∧ i ≤ N
          · rw [hq_eq i hi.1 hi.2, hq_eq 1 (by omega) (by omega)]
            exact (Real.log_le_log_iff (hp_pos i) (hp_pos 1)).mpr (hp_max i hi.1 hi.2)
          · have hqi : q i = Real.log (p N) := by simp [q, hi]
            rw [hqi, hq_eq 1 (by omega) (by omega)]
            exact (Real.log_le_log_iff (hp_pos N) (hp_pos 1)).mpr (hp_max N (by omega) le_rfl)
        have hw : ∀ m : ℕ, 1 ≤ m → m ≤ N →
            ∑ i ∈ Finset.Icc 1 m, q i ≤ ((m : ℝ) / 2) * Real.log (m : ℝ) + (m : ℝ) * q m := by
          intro m hm1 hmN
          have hwc := pivot_wilkinson_constraint A hcp m hm1 hmN
          dsimp only at hwc
          have hpm_pos : 0 < p m := hp_pos m
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hlog := (Real.log_le_log_iff (Finset.prod_pos fun i _ => hp_pos i)
            (by positivity)).mpr hwc
          have hl : Real.log (∏ i ∈ Finset.Icc 1 m, p i) = ∑ i ∈ Finset.Icc 1 m, q i := by
            rw [Real.log_prod (fun i _ => ne_of_gt (hp_pos i))]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := Finset.mem_Icc.mp hi
            exact (hq_eq i hi'.1 (by omega)).symm
          have hr : Real.log ((m : ℝ) ^ ((m : ℝ) / 2) * (p m) ^ m) =
              ((m : ℝ) / 2) * Real.log (m : ℝ) + (m : ℝ) * q m := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hm_pos,
              Real.log_pow, hq_eq m hm1 hmN]
          linarith
        have hlin_q : ∀ kx ℓx : ℕ, 1 ≤ ℓx → ℓx < kx → kx + ℓx ≤ N →
            (41 : ℝ) / 100 ≤ (ℓx : ℝ) / (kx : ℝ) → (ℓx : ℝ) / (kx : ℝ) ≤ (42 : ℝ) / 100 →
            ∑ i ∈ Finset.Icc 1 kx, q i ≤
              ((kx : ℝ) / 2) * Real.log (((11 : ℝ) / 4) * (kx : ℝ)) +
                ((kx - ℓx : ℕ) : ℝ) * q (kx + ℓx) + (ℓx : ℝ) * q kx := by
          intro kx ℓx hℓ1 hℓk hklN ht_lo ht_hi
          have hlin := pivot_linear_constraint A hcp kx ℓx hℓ1 hℓk hklN ht_lo ht_hi
          dsimp only at hlin
          have hq_match : ∀ i, 1 ≤ i → i ≤ N →
              (if hi : 1 ≤ i ∧ i ≤ n + 1 then
                Real.log |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
               else 0) = q i := by
            intro i h1 h2
            have hc : 1 ≤ i ∧ i ≤ n + 1 := ⟨h1, h2⟩
            simp only [q, p, N, hc, and_self, dite_true]
          have hN_def : N = n + 1 := rfl
          have hsum_eq : ∑ i ∈ Finset.Icc 1 kx,
              (if hi : 1 ≤ i ∧ i ≤ n + 1 then
                Real.log |lead A (n + 1 - i + 1) (by omega) / lead A (n + 1 - i) (by omega)|
               else 0) = ∑ i ∈ Finset.Icc 1 kx, q i :=
            Finset.sum_congr rfl fun i hi =>
              hq_match i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
          rw [hsum_eq, hq_match (kx + ℓx) (by omega) hklN,
            hq_match kx (by omega) (by omega)] at hlin
          exact hlin
        have hgoal_log : q 1 - q N ≤
            (0.2079 * Real.log (N : ℝ) + 0.91) * Real.log (N : ℝ) := by
          by_cases hN100 : N ≤ 100
          · have hwp := wilkinson_pointwise q hw N (by omega) le_rfl
            have hsm := small_N_bound N (by omega) hN100
            have hdec : (2079 : ℝ) / 10000 = 0.2079 ∧ (91 : ℝ) / 100 = 0.91 := by norm_num
            rw [hdec.1, hdec.2] at hsm
            linarith
          · exact large_N_log_bound N (by omega) q hq_le hw hlin_q
        have hp1_pos : 0 < p 1 := hp_pos 1
        have hpN_pos : 0 < p N := hp_pos N
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [hq_eq 1 (by omega) (by omega), hq_eq N (by omega) le_rfl] at hgoal_log
        have hlog_div : Real.log (p 1 / p N) = Real.log (p 1) - Real.log (p N) :=
          Real.log_div (ne_of_gt hp1_pos) (ne_of_gt hpN_pos)
        have hlog_rpow : Real.log ((N : ℝ) ^ (0.2079 * Real.log (N : ℝ) + 0.91)) =
            (0.2079 * Real.log (N : ℝ) + 0.91) * Real.log (N : ℝ) :=
          Real.log_rpow hN_pos _
        have hdiv_le : p 1 / p N ≤ (N : ℝ) ^ (0.2079 * Real.log (N : ℝ) + 0.91) :=
          (Real.log_le_log_iff (div_pos hp1_pos hpN_pos) (by positivity)).mp
            (by rw [hlog_div, hlog_rpow]; exact hgoal_log)
        have hmul := (div_le_iff₀ hpN_pos).mp hdiv_le
        rw [hp1, hpN, hN_cast] at hmul
        exact hmul

end CompletePivotingUpper

theorem BR.solution : Boundless.Problems.Curated.CompletePivotingPolynomialGrowth.Upper :=
  CompletePivotingUpper.main_induction

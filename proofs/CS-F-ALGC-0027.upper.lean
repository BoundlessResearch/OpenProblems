import Boundless.Problems.Curated.DeterminantFormulaSize
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace DetFormulaSizeProof

open Boundless.Problems.Curated.DeterminantFormulaSize
open scoped Matrix

noncomputable section

def sumFinForm {ι : Type} : (m : ℕ) → (Fin m → Formula ι) → Formula ι
  | 0, _ => Formula.const 0
  | 1, f => f 0
  | Nat.succ (Nat.succ m), f =>
    Formula.add (f 0) (sumFinForm (Nat.succ m) (fun i => f i.succ))

lemma eval_sumFinForm {ι : Type} :
    ∀ (m : ℕ) (f : Fin m → Formula ι),
      (sumFinForm m f).eval = ∑ i : Fin m, (f i).eval
  | 0, _ => by simp [sumFinForm, Formula.eval]
  | 1, f => by simp [sumFinForm]
  | Nat.succ (Nat.succ m), f => by
    change (f 0).eval + (sumFinForm (Nat.succ m) (fun i => f i.succ)).eval =
      ∑ i : Fin (Nat.succ (Nat.succ m)), (f i).eval
    rw [eval_sumFinForm (Nat.succ m) (fun i => f i.succ)]
    symm
    exact Fin.sum_univ_succ _

lemma size_sumFinForm {ι : Type} :
    ∀ (m : ℕ) (f : Fin m → Formula ι) (S : ℕ), 1 ≤ S →
      (∀ i : Fin m, (f i).size ≤ S) →
      (sumFinForm m f).size ≤ max m 1 * S
  | 0, _, S, hS, _ => by simpa [sumFinForm, Formula.size] using hS
  | 1, f, S, _, hf => by simpa [sumFinForm] using hf 0
  | Nat.succ (Nat.succ m), f, S, hS, hf => by
    have ih := size_sumFinForm (Nat.succ m) (fun i => f i.succ) S hS (fun i => hf i.succ)
    have h0 : (f 0).size ≤ S := hf 0
    have hsz : (sumFinForm (Nat.succ (Nat.succ m)) f).size =
        (f 0).size + (sumFinForm (Nat.succ m) (fun i => f i.succ)).size := rfl
    rw [hsz]
    have hmax1 : max (Nat.succ m) 1 = Nat.succ m := Nat.max_eq_left (Nat.succ_pos m)
    have hmax2 : max (Nat.succ (Nat.succ m)) 1 = Nat.succ (Nat.succ m) :=
      Nat.max_eq_left (Nat.succ_pos _)
    rw [hmax1] at ih
    rw [hmax2, Nat.succ_mul]
    exact le_trans (Nat.add_le_add h0 ih) (le_of_eq (add_comm _ _))

def idMatForm {ι : Type} (m : ℕ) : Matrix (Fin m) (Fin m) (Formula ι) :=
  Matrix.of fun i j => if i = j then Formula.const 1 else Formula.const 0

lemma eval_idMatForm {ι : Type} (m : ℕ) :
    (idMatForm m : Matrix (Fin m) (Fin m) (Formula ι)).map Formula.eval = 1 := by
  ext i j
  by_cases h : i = j <;> simp [idMatForm, Formula.eval, Matrix.one_apply, h]

lemma size_idMatForm {ι : Type} (m : ℕ) (i j : Fin m) :
    (idMatForm m i j : Formula ι).size = 1 := by
  by_cases h : i = j <;> simp [idMatForm, Formula.size, h]

def matMulForm {ι : Type} {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (Formula ι)) : Matrix (Fin m) (Fin m) (Formula ι) :=
  Matrix.of fun i j => sumFinForm m fun k => Formula.mul (A i k) (B k j)

lemma eval_matMulForm {ι : Type} {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (Formula ι)) :
    (matMulForm A B).map Formula.eval =
      (A.map Formula.eval) * (B.map Formula.eval) := by
  ext i j
  simp only [matMulForm, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    eval_sumFinForm, Formula.eval]

lemma size_matMulForm {ι : Type} {m : ℕ} (hm : 0 < m)
    (A B : Matrix (Fin m) (Fin m) (Formula ι)) (S1 S2 : ℕ) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2)
    (hA : ∀ i j, (A i j).size ≤ S1) (hB : ∀ i j, (B i j).size ≤ S2) (i j : Fin m) :
    (matMulForm A B i j).size ≤ m * (S1 + S2) := by
  have h1 := size_sumFinForm m (fun k => Formula.mul (A i k) (B k j)) (S1 + S2) (by omega)
    (fun k => by
      simp only [Formula.size]
      exact Nat.add_le_add (hA i k) (hB k j))
  have hmax : max m 1 = m := Nat.max_eq_left hm
  rw [hmax] at h1
  exact h1

lemma take_half_lt {α : Type*} (l : List α) (hl : 2 ≤ l.length) :
    (l.take (l.length / 2)).length < l.length := by
  rw [List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.div_lt_self (by omega) (by decide))

lemma drop_half_lt {α : Type*} (l : List α) (hl : 2 ≤ l.length) :
    (l.drop (l.length / 2)).length < l.length := by
  rw [List.length_drop]
  have hpos : 1 ≤ l.length / 2 := Nat.div_pos hl (by decide)
  omega

lemma take_half_le {α : Type*} (l : List α) (p : ℕ) (hp : l.length ≤ 2 * p) :
    (l.take (l.length / 2)).length ≤ p := by
  rw [List.length_take]
  exact le_trans (Nat.min_le_left _ _) (Nat.div_le_of_le_mul hp)

lemma drop_half_le {α : Type*} (l : List α) (p : ℕ) (hp : l.length ≤ 2 * p) :
    (l.drop (l.length / 2)).length ≤ p := by
  rw [List.length_drop]
  omega

def treeProdMat {ι : Type} {m : ℕ} (hm : 0 < m) :
    (ms : List (Matrix (Fin m) (Fin m) (Formula ι))) →
      Matrix (Fin m) (Fin m) (Formula ι)
  | [] => idMatForm m
  | [M] => M
  | M1 :: M2 :: rest =>
    let ms := M1 :: M2 :: rest
    let k := ms.length / 2
    have hlt1 : (ms.take k).length < ms.length := take_half_lt ms (by simp [ms])
    have hlt2 : (ms.drop k).length < ms.length := drop_half_lt ms (by simp [ms])
    matMulForm (treeProdMat hm (ms.take k)) (treeProdMat hm (ms.drop k))
  termination_by ms => ms.length

lemma eval_treeProdMat {ι : Type} {m : ℕ} (hm : 0 < m) :
    ∀ (ms : List (Matrix (Fin m) (Fin m) (Formula ι))),
      (treeProdMat hm ms).map Formula.eval = (ms.map (Matrix.map · Formula.eval)).prod
  | [] => by simp [treeProdMat, eval_idMatForm]
  | [M] => by simp [treeProdMat]
  | M1 :: M2 :: rest => by
    let ms := M1 :: M2 :: rest
    let k := ms.length / 2
    have _hlt1 : (ms.take k).length < ms.length := take_half_lt ms (by simp [ms])
    have _hlt2 : (ms.drop k).length < ms.length := drop_half_lt ms (by simp [ms])
    have ih1 := eval_treeProdMat hm (ms.take k)
    have ih2 := eval_treeProdMat hm (ms.drop k)
    conv_lhs => unfold treeProdMat
    rw [eval_matMulForm, ih1, ih2, ← List.prod_append, ← List.map_append, List.take_append_drop]
  termination_by ms => ms.length

lemma size_treeProdMat {ι : Type} {m : ℕ} (hm : 0 < m) (h S : ℕ) (hS : 1 ≤ S) :
    ∀ (ms : List (Matrix (Fin m) (Fin m) (Formula ι))),
      ms.length ≤ 2 ^ h → (∀ M ∈ ms, ∀ i j, (M i j).size ≤ S) →
      ∀ i j, (treeProdMat hm ms i j).size ≤ (2 * m) ^ h * S := by
  induction h with
  | zero =>
    intro ms hlen hM i j
    rcases ms with _ | ⟨M, rest⟩
    · simp only [treeProdMat, size_idMatForm, pow_zero, one_mul]
      exact hS
    · rcases rest with _ | ⟨M2, rest2⟩
      · simp only [treeProdMat, pow_zero, one_mul]
        exact hM M List.mem_cons_self i j
      · simp only [List.length_cons, pow_zero] at hlen
        omega
  | succ h ih =>
    intro ms hlen hM i j
    rcases ms with _ | ⟨M1, rest⟩
    · simp only [treeProdMat, size_idMatForm]
      have hpow : 1 ≤ (2 * m) ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · rcases rest with _ | ⟨M2, rest2⟩
      · simp only [treeProdMat]
        have hpow : 1 ≤ (2 * m) ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
        have h0 : (M1 i j).size ≤ S := hM M1 List.mem_cons_self i j
        nlinarith
      · let ms' := M1 :: M2 :: rest2
        let k := ms'.length / 2
        have hlen' : ms'.length ≤ 2 * 2 ^ h := by
          rw [pow_succ'] at hlen
          exact hlen
        have hk1 : (ms'.take k).length ≤ 2 ^ h :=
          take_half_le ms' (2 ^ h) hlen'
        have hk2 : (ms'.drop k).length ≤ 2 ^ h :=
          drop_half_le ms' (2 ^ h) hlen'
        have ih1 := ih (ms'.take k) hk1 (fun M hmem => hM M (List.mem_of_mem_take hmem))
        have ih2 := ih (ms'.drop k) hk2 (fun M hmem => hM M (List.mem_of_mem_drop hmem))
        have hmul_sz := size_matMulForm hm (treeProdMat hm (ms'.take k))
          (treeProdMat hm (ms'.drop k)) ((2 * m) ^ h * S) ((2 * m) ^ h * S)
          (Nat.mul_pos (Nat.pow_pos (by omega)) hS) (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
          ih1 ih2 i j
        have heq_sz : m * ((2 * m) ^ h * S + (2 * m) ^ h * S) = (2 * m) ^ (h + 1) * S := by
          rw [pow_succ]
          ring
        conv_lhs => arg 1; unfold treeProdMat
        exact le_trans hmul_sz (le_of_eq heq_sz)

section MatrixAlgebra

variable {R : Type*} [CommRing R] [Nontrivial R]

def splitZero (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun i := Fin.cases (Sum.inl ()) Sum.inr i
  left_inv
    | Sum.inl () => rfl
    | Sum.inr i => by simp
  right_inv i := by
    refine Fin.cases rfl (fun j => rfl) i

def BRec {k : ℕ} (A : Matrix (Fin k) (Fin k) R) : ℕ → Matrix (Fin k) (Fin k) R
  | 0 => 1
  | m + 1 => A * BRec A m + A.charpoly.coeff (k - (m + 1)) • 1

lemma bRec_eq_sum {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    ∀ m : ℕ, m ≤ k →
      BRec A m = ∑ j ∈ Finset.range (m + 1), A.charpoly.coeff (k - j) • A ^ (m - j)
  | 0, _ => by
    rw [BRec, Finset.sum_range_one, Nat.sub_zero, pow_zero]
    have hdeg : A.charpoly.natDegree = k := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlc : A.charpoly.coeff k = 1 := by
      have hl : A.charpoly.coeff A.charpoly.natDegree = 1 := (Matrix.charpoly_monic A).leadingCoeff
      rwa [hdeg] at hl
    rw [hlc, one_smul]
  | m + 1, hm => by
    rw [BRec, bRec_eq_sum A m (by omega), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + 1 - j = (m - j) + 1 := by omega
    rw [Algebra.mul_smul_comm, hexp, pow_succ']

lemma bRec_k_eq_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) R) : BRec A k = 0 := by
  rw [bRec_eq_sum A k le_rfl]
  have hch := Matrix.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree < k + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly hdeg] at hch
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hch
  rw [← Finset.sum_range_reflect (fun d => A.charpoly.coeff d • A ^ d) (k + 1)] at hch
  simpa [Nat.succ_sub_succ_eq_sub] using hch

lemma poly_Q_identity {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    let Qp : Polynomial (Matrix (Fin k) (Fin k) R) :=
      ∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)
    (Polynomial.X - Polynomial.C A) * Qp =
      A.charpoly.map (algebraMap R (Matrix (Fin k) (Fin k) R)) := by
  intro Qp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) R) := inferInstance
    exact Subsingleton.elim _ _
  have h_sum_eq : (Polynomial.X - Polynomial.C A) * Qp =
      ∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - m) -
        ∑ m ∈ Finset.range k, Polynomial.C (A * BRec A m) * Polynomial.X ^ (k - 1 - m) := by
    dsimp only [Qp]
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hexp : k - m = (k - 1 - m) + 1 := by omega
      rw [← mul_assoc, (Polynomial.commute_X _).eq, mul_assoc, ← pow_succ', ← hexp]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, ← Polynomial.C_mul]
  have h_tele :
      (∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - m) -
        ∑ m ∈ Finset.range k, Polynomial.C (A * BRec A m) * Polynomial.X ^ (k - 1 - m)) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (A.charpoly.coeff (k - j) • (1 : Matrix (Fin k) (Fin k) R)) *
          Polynomial.X ^ (k - j) := by
    have hsplit1 : ∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - m) =
        Polynomial.C (BRec A 0) * Polynomial.X ^ k +
          ∑ x ∈ Finset.range (k - 1),
            Polynomial.C (BRec A (x + 1)) * Polynomial.X ^ (k - (x + 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 1; arg 1; rw [hk1]
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.sub_zero]
    have hsplit2 : ∑ m ∈ Finset.range k, Polynomial.C (A * BRec A m) * Polynomial.X ^ (k - 1 - m) =
        (∑ m ∈ Finset.range (k - 1),
          Polynomial.C (A * BRec A m) * Polynomial.X ^ (k - 1 - m)) +
          Polynomial.C (A * BRec A (k - 1)) * Polynomial.X ^ (k - 1 - (k - 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 1; arg 1; rw [hk1]
      exact Finset.sum_range_succ _ (k - 1)
    rw [hsplit1, hsplit2]
    have hshift1 : ∑ x ∈ Finset.range (k - 1),
        Polynomial.C (BRec A (x + 1)) * Polynomial.X ^ (k - (x + 1)) =
        ∑ m ∈ Finset.range (k - 1),
          Polynomial.C (BRec A (m + 1)) * Polynomial.X ^ (k - 1 - m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show k - (m + 1) = k - 1 - m from by omega]
    rw [hshift1]
    have hmid : ∑ m ∈ Finset.range (k - 1),
        Polynomial.C (BRec A (m + 1)) * Polynomial.X ^ (k - 1 - m) -
        ∑ m ∈ Finset.range (k - 1),
          Polynomial.C (A * BRec A m) * Polynomial.X ^ (k - 1 - m) =
        ∑ m ∈ Finset.range (k - 1),
          Polynomial.C (A.charpoly.coeff (k - (m + 1)) • (1 : Matrix (Fin k) (Fin k) R)) *
            Polynomial.X ^ (k - (m + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdiff : BRec A (m + 1) - A * BRec A m =
          A.charpoly.coeff (k - (m + 1)) • (1 : Matrix (Fin k) (Fin k) R) := by
        simp [BRec]
      rw [← sub_mul, ← Polynomial.C_sub, hdiff, show k - (m + 1) = k - 1 - m from by omega]
    have hlast : -(Polynomial.C (A * BRec A (k - 1)) * Polynomial.X ^ (k - 1 - (k - 1))) =
        Polynomial.C (A.charpoly.coeff 0 • (1 : Matrix (Fin k) (Fin k) R)) := by
      have hk0 : BRec A ((k - 1) + 1) = 0 := by
        rw [show (k - 1) + 1 = k from by omega]
        exact bRec_k_eq_zero A
      rw [BRec, show k - ((k - 1) + 1) = 0 from by omega] at hk0
      have hneg : -(A * BRec A (k - 1)) = A.charpoly.coeff 0 • (1 : Matrix (Fin k) (Fin k) R) :=
        neg_eq_iff_add_eq_zero.mpr hk0
      rw [Nat.sub_self, pow_zero, mul_one, ← Polynomial.C_neg, hneg]
    have hfirst : BRec A 0 = A.charpoly.coeff k • (1 : Matrix (Fin k) (Fin k) R) := by
      have hdeg : A.charpoly.natDegree = k := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hlc : A.charpoly.coeff k = 1 := by
        have hl : A.charpoly.coeff A.charpoly.natDegree = 1 :=
            (Matrix.charpoly_monic A).leadingCoeff
        rwa [hdeg] at hl
      simp [BRec, hlc]
    have hsplit_rhs : ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (A.charpoly.coeff (k - j) • (1 : Matrix (Fin k) (Fin k) R)) *
          Polynomial.X ^ (k - j) =
        Polynomial.C (A.charpoly.coeff k • (1 : Matrix (Fin k) (Fin k) R)) * Polynomial.X ^ k +
        (∑ m ∈ Finset.range (k - 1),
          Polynomial.C (A.charpoly.coeff (k - (m + 1)) • (1 : Matrix (Fin k) (Fin k) R)) *
            Polynomial.X ^ (k - (m + 1))) +
        Polynomial.C (A.charpoly.coeff 0 • (1 : Matrix (Fin k) (Fin k) R)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => arg 1; arg 1; rw [hk1]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, add_comm]
    rw [hsplit_rhs, ← hfirst, ← hmid, ← hlast]
    abel
  rw [h_sum_eq, h_tele]
  have hdeg : A.charpoly.natDegree < k + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly hdeg]
  rw [Polynomial.map_sum]
  simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Algebra.algebraMap_eq_smul_one]
  rw [← Finset.sum_range_reflect (fun d =>
    Polynomial.C (A.charpoly.coeff d • (1 : Matrix (Fin k) (Fin k) R)) * Polynomial.X ^ d) (k + 1)]
  simp

lemma adjugate_charmatrix_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    Matrix.adjugate (Matrix.charmatrix A) =
      matPolyEquiv.symm
        (∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)) := by
  set Qp : Polynomial (Matrix (Fin k) (Fin k) R) :=
    ∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)
  set Q : Matrix (Fin k) (Fin k) (Polynomial R) := matPolyEquiv.symm Qp
  have hid := poly_Q_identity A
  have hid2 : Matrix.charmatrix A * Q = A.charpoly •
      (1 : Matrix (Fin k) (Fin k) (Polynomial R)) := by
    apply matPolyEquiv.injective
    rw [map_mul, Matrix.matPolyEquiv_charmatrix, AlgEquiv.apply_symm_apply,
      matPolyEquiv_smul_one]
    exact hid
  have hmul := congr_arg (fun Z => Matrix.adjugate (Matrix.charmatrix A) * Z) hid2
  have hdet : (Matrix.charmatrix A).det = A.charpoly := rfl
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet] at hmul
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hmul
  have hreg : IsLeftRegular A.charpoly := (Matrix.charpoly_monic A).isRegular.left
  exact Matrix.ext fun i j => (hreg (congr_fun (congr_fun hmul i) j)).symm

lemma charpoly_step_coeff {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    let a : R := M 0 0
    let r : Fin k → R := fun j => M 0 j.succ
    let c : Fin k → R := fun i => M i.succ 0
    let A : Matrix (Fin k) (Fin k) R := M.submatrix Fin.succ Fin.succ
    ∀ i : Fin (k + 2),
      M.charpoly.coeff (k + 1 - i.val) =
        (if i.val ≤ k then A.charpoly.coeff (k - i.val) else 0) +
        (if 1 ≤ i.val then (-a) * A.charpoly.coeff (k - (i.val - 1)) else 0) +
        (if 2 ≤ i.val then
          -(∑ j ∈ Finset.range (i.val - 1),
            A.charpoly.coeff (k - j) * dotProduct r ((A ^ (i.val - 2 - j)) *ᵥ c))
        else 0) := by
  intro a r c A i
  have hsub : M.submatrix (splitZero k) (splitZero k) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) (Matrix.of fun _ j => r j)
        (Matrix.of fun i _ => c i) A := by
    ext p q
    rcases p with ⟨⟩ | p <;> rcases q with ⟨⟩ | q <;> rfl
  have hch_eq : M.charpoly =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) (Matrix.of fun _ j => r j)
        (Matrix.of fun i _ => c i) A).charpoly := by
    rw [← hsub, Matrix.charpoly, Matrix.charpoly]
    have hcm : Matrix.charmatrix (M.submatrix (splitZero k) (splitZero k)) =
        (Matrix.charmatrix M).submatrix (splitZero k) (splitZero k) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [Matrix.charmatrix]
      · have hne : splitZero k p ≠ splitZero k q := fun h => hpq ((splitZero k).injective h)
        simp [Matrix.charmatrix, hpq, hne]
    rw [hcm, Matrix.det_submatrix_equiv_self]
  rw [hch_eq, Matrix.charpoly, Matrix.charmatrix_fromBlocks]
  set X_a : Matrix Unit Unit (Polynomial R) := Matrix.charmatrix (Matrix.of fun _ _ : Unit => a)
  set rP : Matrix Unit (Fin k) (Polynomial R) := Matrix.of fun _ j => Polynomial.C (r j)
  set cP : Matrix (Fin k) Unit (Polynomial R) := Matrix.of fun i _ => Polynomial.C (c i)
  set CA : Matrix (Fin k) (Fin k) (Polynomial R) := Matrix.charmatrix A
  have hrP : - Matrix.map (Matrix.of fun _ (j : Fin k) => r j) Polynomial.C = -rP := rfl
  have hcP : - Matrix.map (Matrix.of fun (i : Fin k) _ => c i) Polynomial.C = -cP := rfl
  have hprod_blk :
      Matrix.fromBlocks X_a (-rP) (-cP) CA *
        Matrix.fromBlocks (A.charpoly • (1 : Matrix Unit Unit (Polynomial R))) 0
          (Matrix.adjugate CA * cP) (1 : Matrix (Fin k) (Fin k) (Polynomial R)) =
      Matrix.fromBlocks (A.charpoly • X_a - rP * Matrix.adjugate CA * cP) (-rP) 0 CA := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
    · rw [Matrix.mul_zero, Matrix.mul_one, zero_add]
    · rw [Matrix.mul_smul, Matrix.mul_one, smul_neg, ← Matrix.mul_assoc,
        Matrix.mul_adjugate CA, Matrix.smul_mul, Matrix.one_mul]
      change -(CA.det • cP) + CA.det • cP = 0
      rw [neg_add_cancel]
    · rw [Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hdet_blk := congr_arg Matrix.det hprod_blk
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, Matrix.det_smul, Fintype.card_unit, pow_one,
    Matrix.det_one, mul_one] at hdet_blk
  have hdet1 : (A.charpoly • X_a - rP * Matrix.adjugate CA * cP).det =
      (A.charpoly • X_a - rP * Matrix.adjugate CA * cP) () () := Matrix.det_unique _
  have hCA_det : CA.det = A.charpoly := rfl
  rw [hdet1, hCA_det] at hdet_blk
  rw [hrP, hcP]
  have hpoly_eq : (Matrix.fromBlocks X_a (-rP) (-cP) CA).det =
      (Polynomial.X - Polynomial.C a) * A.charpoly - (rP * Matrix.adjugate CA * cP) () () := by
    have hX : X_a () () = Polynomial.X - Polynomial.C a := by simp [X_a]
    have hreg : IsLeftRegular A.charpoly := (Matrix.charpoly_monic A).isRegular.left
    apply hreg
    dsimp only
    have hlhs : A.charpoly * (Matrix.fromBlocks X_a (-rP) (-cP) CA).det =
        (Matrix.fromBlocks X_a (-rP) (-cP) CA).det * A.charpoly := mul_comm _ _
    have hrhs : (A.charpoly • X_a - rP * Matrix.adjugate CA * cP) () () =
        A.charpoly * (Polynomial.X - Polynomial.C a) - (rP * Matrix.adjugate CA * cP) () () := by
      simp [hX, smul_eq_mul]
    rw [hlhs, hdet_blk, hrhs]
    ring
  rw [hpoly_eq, Polynomial.coeff_sub]
  have hQ := adjugate_charmatrix_eq A
  have h_quad : (rP * Matrix.adjugate CA * cP) () () =
      ∑ m ∈ Finset.range k,
        Polynomial.C (dotProduct r ((BRec A m) *ᵥ c)) * Polynomial.X ^ (k - 1 - m) := by
    rw [show CA = Matrix.charmatrix A from rfl, hQ]
    simp only [Matrix.mul_apply, Matrix.of_apply, rP, cP]
    have hmat_entry : ∀ u v : Fin k,
        matPolyEquiv.symm
          (∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)) u v =
        ∑ m ∈ Finset.range k, Polynomial.C (BRec A m u v) * Polynomial.X ^ (k - 1 - m) := by
      intro u v
      ext d
      rw [matPolyEquiv_symm_apply_coeff]
      have hlhs_coeff :
          (∑ m ∈ Finset.range k, Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)).coeff d =
          ∑ m ∈ Finset.range k, (Polynomial.C (BRec A m) * Polynomial.X ^ (k - 1 - m)).coeff d :=
        Polynomial.finsetSum_coeff (Finset.range k) _ d
      rw [hlhs_coeff, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      have h_app : (∑ m ∈ Finset.range k,
          (if d = k - 1 - m then BRec A m else 0)) u v =
          ∑ m ∈ Finset.range k, if d = k - 1 - m then BRec A m u v else 0 := by
        simp only [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> rfl
      exact h_app
    simp_rw [hmat_entry]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hswap : ∑ v : Fin k, ∑ u : Fin k, ∑ m ∈ Finset.range k,
        Polynomial.C (r u) * (Polynomial.C (BRec A m u v) * Polynomial.X ^ (k - 1 - m)) *
          Polynomial.C (c v) =
        ∑ m ∈ Finset.range k, ∑ u : Fin k, ∑ v : Fin k,
          Polynomial.C (r u * (BRec A m u v * c v)) * Polynomial.X ^ (k - 1 - m) := by
      rw [Finset.sum_comm]
      have hmid_swap : ∀ u : Fin k,
          ∑ v : Fin k, ∑ m ∈ Finset.range k,
            Polynomial.C (r u) * (Polynomial.C (BRec A m u v) * Polynomial.X ^ (k - 1 - m)) *
              Polynomial.C (c v) =
          ∑ m ∈ Finset.range k, ∑ v : Fin k,
            Polynomial.C (r u * (BRec A m u v * c v)) * Polynomial.X ^ (k - 1 - m) := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [Polynomial.C_mul]
        ring
      simp_rw [hmid_swap]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpull : ∑ u : Fin k, ∑ v : Fin k,
        Polynomial.C (r u * (BRec A m u v * c v)) * Polynomial.X ^ (k - 1 - m) =
        (∑ u : Fin k, ∑ v : Fin k, Polynomial.C (r u * (BRec A m u v * c v))) *
          Polynomial.X ^ (k - 1 - m) := by
      simp_rw [← Finset.sum_mul]
    rw [hpull]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, Polynomial.C_mul]
  rw [h_quad]
  have hdeg : A.charpoly.natDegree < k + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  have hlin : ((Polynomial.X - Polynomial.C a) * A.charpoly).coeff (k + 1 - i.val) =
      (if i.val ≤ k then A.charpoly.coeff (k - i.val) else 0) +
      (if 1 ≤ i.val then (-a) * A.charpoly.coeff (k - (i.val - 1)) else 0) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hc1 : (if 0 < k + 1 - i.val then A.charpoly.coeff (k + 1 - i.val - 1) else 0) =
        if i.val ≤ k then A.charpoly.coeff (k - i.val) else 0 := by
      by_cases hik : i.val ≤ k
      · have hpos : 0 < k + 1 - i.val := by omega
        rw [ite_eq_left hpos, ite_eq_left hik, show k + 1 - i.val - 1 = k - i.val from by omega]
      · have hnpos : ¬ (0 < k + 1 - i.val) := by omega
        rw [ite_eq_right hnpos, ite_eq_right hik]
    have hc2 : -(a * A.charpoly.coeff (k + 1 - i.val)) =
        if 1 ≤ i.val then (-a) * A.charpoly.coeff (k - (i.val - 1)) else 0 := by
      by_cases hi1 : 1 ≤ i.val
      · rw [ite_eq_left hi1, show k + 1 - i.val = k - (i.val - 1) from by omega]
        ring
      · rw [ite_eq_right hi1]
        have hi0 : i.val = 0 := by omega
        have hgt : A.charpoly.natDegree < k + 1 - i.val := by rw [hi0]; exact hdeg
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, neg_zero]
    have hXmul : (Polynomial.X * A.charpoly).coeff (k + 1 - i.val) =
        if 0 < k + 1 - i.val then A.charpoly.coeff (k + 1 - i.val - 1) else 0 := by
      cases h : k + 1 - i.val with
      | zero => simp
      | succ d => simp
    rw [hXmul, hc1, sub_eq_add_neg, hc2]
  rw [hlin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have hquad_c : (∑ m ∈ Finset.range k,
      if k + 1 - i.val = k - 1 - m then dotProduct r (BRec A m *ᵥ c) else 0) =
      if 2 ≤ i.val then
        ∑ j ∈ Finset.range (i.val - 1),
          A.charpoly.coeff (k - j) * dotProduct r ((A ^ (i.val - 2 - j)) *ᵥ c)
      else 0 := by
    by_cases hi2 : 2 ≤ i.val
    · rw [ite_eq_left hi2]
      have him_mem : i.val - 2 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (i.val - 2)]
      · have hsum_mv : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin k) (Fin k) R) (v : Fin k → R),
            (∑ j ∈ s, f j) *ᵥ v = ∑ j ∈ s, f j *ᵥ v := by
          intro s f v
          ext p
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [ite_eq_left (by omega), bRec_eq_sum A (i.val - 2) (by omega), hsum_mv,
          dotProduct_sum]
        rw [show i.val - 2 + 1 = i.val - 1 from by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
      · intro m hm hm_ne
        rw [ite_eq_right]
        have hm_lt := Finset.mem_range.mp hm
        omega
      · intro h
        exact absurd him_mem h
    · rw [ite_eq_right hi2]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]
      have hm_lt := Finset.mem_range.mp hm
      omega
  rw [hquad_c]
  by_cases hi2 : 2 ≤ i.val
  · simp [hi2, sub_eq_add_neg, add_assoc]
  · simp [hi2]

def tailIdx {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  ⟨n - k + i.val, by omega⟩

def subMat {n k : ℕ} (M : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) : Matrix (Fin k) (Fin k) R :=
  M.submatrix (tailIdx hk) (tailIdx hk)

def charVec {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) (i : Fin (n + 1)) : R :=
  if i.val ≤ k then (subMat M hk).charpoly.coeff (k - i.val) else 0

def stepMat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k + 1 ≤ n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if i.val ≤ k + 1 then
      if j.val ≤ k then
        if i.val = j.val then 1
        else if i.val = j.val + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩
        else if j.val + 2 ≤ i.val then
          (let A := subMat M (by omega : k ≤ n)
           let r : Fin k → R := fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u)
           let c : Fin k → R := fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩
           0 - dotProduct r ((A ^ (i.val - 2 - j.val)) *ᵥ c))
        else 0
      else 0
    else 0

lemma stepMat_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k + 1 ≤ n) :
    stepMat M k hk *ᵥ charVec M k (by omega) = charVec M (k + 1) hk := by
  ext i
  change (∑ j : Fin (n + 1), stepMat M k hk i j * charVec M k (by omega) j) =
    charVec M (k + 1) hk i
  simp only [charVec, stepMat, Matrix.of_apply, zero_sub]
  by_cases hi : i.val ≤ k + 1
  · simp only [hi, ↓reduceIte]
    let M' := subMat M hk
    have hstep := charpoly_step_coeff M' ⟨i.val, by omega⟩
    have hM'00 : M' 0 0 = M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩ := by
      simp [M', subMat, tailIdx]
    have hM'r : (fun u : Fin k => M' 0 u.succ) =
        fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u) := by
      ext u
      simp [M', subMat, tailIdx]
      congr 1; ext; dsimp only; omega
    have hM'c : (fun v : Fin k => M' v.succ 0) =
        fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩ := by
      ext v
      simp [M', subMat, tailIdx]
      congr 1; ext; dsimp only; omega
    have hM'A : M'.submatrix Fin.succ Fin.succ = subMat M (by omega : k ≤ n) := by
      ext u v
      simp [M', subMat, tailIdx]
      congr 1 <;> ext <;> dsimp only <;> omega
    rw [hM'00, hM'r, hM'c, hM'A] at hstep
    rw [hstep]
    have hsplit : ∑ j : Fin (n + 1),
        (if j.val ≤ k then
          (if i.val = j.val then (1 : R)
           else if i.val = j.val + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩
           else if j.val + 2 ≤ i.val then
             -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
               (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j.val)) *ᵥ
                 (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
           else 0)
        else 0) *
        (if j.val ≤ k then (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j.val) else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (if i.val = j then (1 : R)
           else if i.val = j + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩
           else if j + 2 ≤ i.val then
             -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
               (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j)) *ᵥ
                 (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
           else 0) * (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) := by
      have h_filt : ∑ j : Fin (n + 1),
          (if j.val ≤ k then
            (if i.val = j.val then (1 : R)
             else if i.val = j.val + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩
             else if j.val + 2 ≤ i.val then
               -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
                 (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j.val)) *ᵥ
                   (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
             else 0)
          else 0) *
          (if j.val ≤ k then (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j.val) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k),
            (if i.val = j.val then (1 : R)
             else if i.val = j.val + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩
             else if j.val + 2 ≤ i.val then
               -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
                 (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j.val)) *ᵥ
                   (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
             else 0) * (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j.val) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val ≤ k <;> simp [hj]
      rw [h_filt]
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j1 _ j2 _ h
        exact Fin.ext h
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hjlt⟩, rfl⟩
      · intro _ _
        rfl
    rw [hsplit]
    have ht1 : ∑ j ∈ Finset.range (k + 1), (if i.val = j then (1 : R) else 0) *
        (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) =
        if i.val ≤ k then (subMat M (by omega : k ≤ n)).charpoly.coeff (k - i.val) else 0 := by
      by_cases hik : i.val ≤ k
      · rw [ite_eq_left hik, Finset.sum_eq_single i.val]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right hik]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt := Finset.mem_range.mp hj
        simp [show i.val ≠ j from by omega]
    have ht2 : ∑ j ∈ Finset.range (k + 1),
        (if i.val = j + 1 then -M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩ else 0) *
          (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) =
        if 1 ≤ i.val then
          (-M ⟨n - (k + 1), by omega⟩ ⟨n - (k + 1), by omega⟩) *
            (subMat M (by omega : k ≤ n)).charpoly.coeff (k - (i.val - 1))
        else 0 := by
      by_cases hi1 : 1 ≤ i.val
      · rw [ite_eq_left hi1, Finset.sum_eq_single (i.val - 1)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hj; simp [show i.val ≠ j + 1 from by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right hi1]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [show i.val ≠ j + 1 from by omega]
    have ht3 : ∑ j ∈ Finset.range (k + 1),
        (if j + 2 ≤ i.val then
          -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
            (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j)) *ᵥ
              (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
        else 0) * (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) =
        if 2 ≤ i.val then
          -(∑ j ∈ Finset.range (i.val - 1),
            (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) *
              dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
                (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j)) *ᵥ
                  (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
        else 0 := by
      by_cases hi2 : 2 ≤ i.val
      · rw [ite_eq_left hi2, show Finset.range (k + 1) =
            Finset.range (i.val - 1) ∪ (Finset.range (k + 1) \ Finset.range (i.val - 1)) from
              (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm]
        rw [Finset.sum_union disjoint_sdiff_self_right]
        have htail : ∑ j ∈ Finset.range (k + 1) \ Finset.range (i.val - 1),
            (if j + 2 ≤ i.val then
              -(dotProduct (fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u))
                (((subMat M (by omega : k ≤ n)) ^ (i.val - 2 - j)) *ᵥ
                  (fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩)))
            else 0) * (subMat M (by omega : k ≤ n)).charpoly.coeff (k - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
          simp [show ¬(j + 2 ≤ i.val) from by omega]
        rw [htail, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt := Finset.mem_range.mp hj
        rw [ite_eq_left (by omega)]
        ring
      · rw [ite_eq_right hi2]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [show ¬(j + 2 ≤ i.val) from by omega]
    rw [← ht1, ← ht2, ← ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i.val = j <;> by_cases h2 : i.val = j + 1 <;> by_cases h3 : j + 2 ≤ i.val
    · omega
    · omega
    · omega
    · simp [h1]
    · omega
    · simp [h2]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  · simp only [hi, ↓reduceIte]
    simp

lemma prod_stepMat_det {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ((List.ofFn fun t : Fin n => stepMat M (n - 1 - t.val) (by omega)).prod)
        ⟨n, Nat.lt_succ_self n⟩ 0 =
      (-1 : R) ^ n * M.det := by
  have hfold : ∀ m (hm : m ≤ n),
      (List.ofFn fun t : Fin m => stepMat M (m - 1 - t.val) (by omega)).prod *ᵥ
        charVec M 0 (Nat.zero_le n) = charVec M m hm := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hlist : (List.ofFn fun t : Fin (m + 1) => stepMat M (m + 1 - 1 - t.val) (by omega)) =
          stepMat M m hm :: List.ofFn fun t : Fin m => stepMat M (m - 1 - t.val) (by omega) := by
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
        congr 1
        refine congr_arg List.ofFn (funext fun t => ?_)
        congr 1
        omega
      rw [hlist, List.prod_cons, ← Matrix.mulVec_mulVec, ih (by omega)]
      exact stepMat_mulVec M m hm
  have hn := hfold n le_rfl
  have hv := congr_fun hn ⟨n, Nat.lt_succ_self n⟩
  have h0 : charVec M 0 (Nat.zero_le n) = fun j : Fin (n + 1) => if j = 0 then (1 : R) else 0 := by
    ext j
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      simp [charVec, subMat]
    · have hj0 : j ≠ 0 := fun h => hj (congr_arg Fin.val h)
      simp [charVec, hj, hj0]
  rw [h0] at hv
  simp only [Matrix.mulVec, dotProduct] at hv
  have hsub_all : subMat M le_rfl = M := by
    ext i j
    simp [subMat, tailIdx]
  simp only [charVec, le_rfl, ↓reduceIte, Nat.sub_self, hsub_all] at hv
  have hhv :
      (List.ofFn fun t : Fin n => stepMat M (n - 1 - t.val) (by omega)).prod
      ⟨n, Nat.lt_succ_self n⟩ 0 =
      M.charpoly.coeff 0 := by
    simpa [Finset.sum_ite_eq'] using hv
  have heval0 := Matrix.eval_charpoly M 0
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial R),
      (∑ i ∈ s, f i).eval 0 = ∑ i ∈ s, (f i).eval 0 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hcoeff0 : Polynomial.eval 0 M.charpoly = M.charpoly.coeff 0 := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' M.charpoly (Nat.lt_succ_self _)]
    rw [heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [zero_pow hb]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [hcoeff0] at heval0
  have hneg : Matrix.scalar (Fin n) (0 : R) - M = -M := by
    ext i j; simp [Matrix.scalar_apply]
  rw [hneg, Matrix.det_neg, Fintype.card_fin] at heval0
  simpa [heval0] using hhv

end MatrixAlgebra

section BuildFormulas

def subMatForm (n k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) (Formula (Fin n × Fin n)) :=
  Matrix.of fun i j => Formula.var (tailIdx hk i, tailIdx hk j)

lemma eval_subMatForm (n k : ℕ) (hk : k ≤ n) :
    (subMatForm n k hk).map Formula.eval =
      subMat (Matrix.of fun i j =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℚ)) hk := by
  ext i j
  simp [subMatForm, subMat, Formula.eval]

lemma size_subMatForm (n k : ℕ) (hk : k ≤ n) (i j : Fin k) :
    (subMatForm n k hk i j).size = 1 := by
  simp [subMatForm, Formula.size]

def negForm {ι : Type} (f : Formula ι) : Formula ι :=
  Formula.mul (Formula.const (-1)) f

lemma eval_negForm {ι : Type} (f : Formula ι) : (negForm f).eval = -f.eval := by
  simp [negForm, Formula.eval]

lemma size_negForm {ι : Type} (f : Formula ι) : (negForm f).size = 1 + f.size := by
  simp [negForm, Formula.size]

def quadEntryForm (n k : ℕ) (hk : k + 1 ≤ n) (hkpos : 0 < k) (d : ℕ) :
    Formula (Fin n × Fin n) :=
  let powMat := treeProdMat hkpos (List.replicate d (subMatForm n k (by omega)))
  let r : Fin k → Formula (Fin n × Fin n) :=
    fun u => Formula.var (⟨n - (k + 1), by omega⟩, tailIdx (by omega : k ≤ n) u)
  let c : Fin k → Formula (Fin n × Fin n) :=
    fun v => Formula.var (tailIdx (by omega : k ≤ n) v, ⟨n - (k + 1), by omega⟩)
  negForm (sumFinForm k fun u =>
    Formula.mul (r u) (sumFinForm k fun v => Formula.mul (powMat u v) (c v)))

lemma eval_quadEntryForm (n k : ℕ) (hk : k + 1 ≤ n) (hkpos : 0 < k) (d : ℕ) :
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
      Matrix.of fun i j => MvPolynomial.X (i, j)
    let r : Fin k → MvPolynomial (Fin n × Fin n) ℚ :=
      fun u => M ⟨n - (k + 1), by omega⟩ (tailIdx (by omega : k ≤ n) u)
    let c : Fin k → MvPolynomial (Fin n × Fin n) ℚ :=
      fun v => M (tailIdx (by omega : k ≤ n) v) ⟨n - (k + 1), by omega⟩
    (quadEntryForm n k hk hkpos d).eval =
      -(dotProduct r ((subMat M (by omega : k ≤ n) ^ d) *ᵥ c)) := by
  intro M r c
  simp only [quadEntryForm, eval_negForm, eval_sumFinForm, Formula.eval]
  congr 1
  unfold Matrix.mulVec
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hpow := congr_fun (congr_fun (eval_treeProdMat hkpos
    (List.replicate d (subMatForm n k (by omega)))) u) v
  simp only [Matrix.map_apply, List.map_replicate, List.prod_replicate,
    eval_subMatForm] at hpow
  rw [hpow]
  rfl

lemma size_quadEntryForm (n k : ℕ) (hk : k + 1 ≤ n) (hkpos : 0 < k) (d h : ℕ)
    (hd : d ≤ 2 ^ h) :
    (quadEntryForm n k hk hkpos d).size ≤ 4 * n ^ 2 * (2 * n) ^ h := by
  dsimp only [quadEntryForm]
  rw [size_negForm]
  set powMat := treeProdMat hkpos (List.replicate d (subMatForm n k (by omega)))
  have hpow_sz : ∀ u v, (powMat u v).size ≤ (2 * k) ^ h * 1 :=
    size_treeProdMat hkpos h 1 le_rfl (List.replicate d (subMatForm n k (by omega)))
      (by simpa using hd) (fun A hA u v => by
        rw [List.mem_replicate] at hA
        rw [hA.2, size_subMatForm])
  have hmaxk : max k 1 = k := Nat.max_eq_left hkpos
  have hpow_le : ∀ u v, (powMat u v).size ≤ (2 * n) ^ h := by
    intro u v
    have h1 := hpow_sz u v
    rw [mul_one] at h1
    exact le_trans h1 (Nat.pow_le_pow_left (by omega) h)
  have hinner : ∀ u, (sumFinForm k fun v => Formula.mul (powMat u v)
      (Formula.var (tailIdx (by omega : k ≤ n) v, ⟨n - (k + 1), by omega⟩))).size ≤
      k * (2 * (2 * n) ^ h) := by
    intro u
    have hsz := size_sumFinForm k (fun v => Formula.mul (powMat u v)
      (Formula.var (tailIdx (by omega : k ≤ n) v, ⟨n - (k + 1), by omega⟩)))
      (2 * (2 * n) ^ h) (by have := Nat.one_le_pow h (2 * n) (by omega); omega)
      (fun v => by
        simp only [Formula.size]
        have hp := hpow_le u v
        have h1 : 1 ≤ (2 * n) ^ h := Nat.one_le_pow _ _ (by omega)
        omega)
    rwa [hmaxk] at hsz
  have houter := size_sumFinForm k (fun u =>
      Formula.mul (Formula.var (⟨n - (k + 1), by omega⟩, tailIdx (by omega : k ≤ n) u))
        (sumFinForm k fun v => Formula.mul (powMat u v)
          (Formula.var (tailIdx (by omega : k ≤ n) v, ⟨n - (k + 1), by omega⟩))))
      (1 + k * (2 * (2 * n) ^ h)) (by omega)
      (fun u => by
        simp only [Formula.size]
        exact Nat.add_le_add_left (hinner u) 1)
  rw [hmaxk] at houter
  have hkn : k ≤ n := by omega
  have hpow1 : 1 ≤ (2 * n) ^ h := Nat.one_le_pow _ _ (by omega)
  have hstep : 1 + k * (1 + k * (2 * (2 * n) ^ h)) ≤ 4 * n ^ 2 * (2 * n) ^ h := by
    have hk2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
    nlinarith
  exact le_trans (Nat.add_le_add_left houter 1) hstep

def stepMatForm (n k : ℕ) (hk : k + 1 ≤ n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Formula (Fin n × Fin n)) :=
  Matrix.of fun i j =>
    if i.val ≤ k + 1 then
      if j.val ≤ k then
        if i.val = j.val then Formula.const 1
        else if i.val = j.val + 1 then
          negForm (Formula.var (⟨n - (k + 1), by omega⟩, ⟨n - (k + 1), by omega⟩))
        else if j.val + 2 ≤ i.val then
          if hkpos : 0 < k then quadEntryForm n k hk hkpos (i.val - 2 - j.val)
          else Formula.const 0
        else Formula.const 0
      else Formula.const 0
    else Formula.const 0

lemma eval_stepMatForm (n k : ℕ) (hk : k + 1 ≤ n) :
    (stepMatForm n k hk).map Formula.eval =
      stepMat (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℚ))
        k hk := by
  refine Matrix.ext fun i j => ?_
  simp only [stepMatForm, stepMat, Matrix.map_apply, Matrix.of_apply]
  by_cases hi : i.val ≤ k + 1
  · simp only [hi, ↓reduceIte]
    by_cases hj : j.val ≤ k
    · rw [ite_eq_left hj, ite_eq_left hj]
      by_cases h1 : i.val = j.val
      · simp [h1, Formula.eval]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : i.val = j.val + 1
        · simp [h2, eval_negForm, Formula.eval]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : j.val + 2 ≤ i.val
          · have hkpos : 0 < k := by omega
            simp only [h3, ↓reduceIte, dite_eq_left hkpos]
            rw [zero_sub]
            exact eval_quadEntryForm n k hk hkpos (i.val - 2 - j.val)
          · simp [h3, Formula.eval]
    · simp [hj, Formula.eval]
  · simp [hi, Formula.eval]

lemma size_stepMatForm (n k : ℕ) (hk : k + 1 ≤ n) (h : ℕ) (hn : n ≤ 2 ^ h)
    (i j : Fin (n + 1)) :
    (stepMatForm n k hk i j).size ≤ 4 * n ^ 2 * (2 * n) ^ h := by
  have h1 : 1 ≤ n := by omega
  have hpow : 1 ≤ (2 * n) ^ h := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 ≤ 4 * n ^ 2 * (2 * n) ^ h := by nlinarith
  simp only [stepMatForm, Matrix.of_apply]
  split_ifs with hi hj h1' h2' h3' hkpos
  · exact le_trans (by simp [Formula.size]) hbase
  · exact le_trans (by simp [size_negForm, Formula.size]) hbase
  · exact size_quadEntryForm n k hk hkpos (i.val - 2 - j.val) h (le_trans (by omega) hn)
  · exact le_trans (by simp [Formula.size]) hbase
  · exact le_trans (by simp [Formula.size]) hbase
  · exact le_trans (by simp [Formula.size]) hbase
  · exact le_trans (by simp [Formula.size]) hbase

def detFormula (n : ℕ) (_hn : 2 ≤ n) : Formula (Fin n × Fin n) :=
  let ms := List.ofFn fun t : Fin n => stepMatForm n (n - 1 - t.val) (by omega)
  let prodM := treeProdMat (Nat.succ_pos n) ms
  let sgn : ℚ := if Even n then 1 else -1
  Formula.mul (Formula.const sgn) (prodM ⟨n, Nat.lt_succ_self n⟩ 0)

lemma eval_detFormula (n : ℕ) (hn : 2 ≤ n) :
    (detFormula n hn).eval = det n := by
  dsimp only [detFormula]
  simp only [Formula.eval]
  set M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  have hprod := congr_fun (congr_fun
    (eval_treeProdMat (Nat.succ_pos n)
      (List.ofFn fun t : Fin n => stepMatForm n (n - 1 - t.val) (by omega)))
    ⟨n, Nat.lt_succ_self n⟩) 0
  have hmap : List.map (Matrix.map · Formula.eval)
      (List.ofFn fun t : Fin n => stepMatForm n (n - 1 - t.val) (by omega)) =
      List.ofFn fun t : Fin n => stepMat M (n - 1 - t.val) (by omega) := by
    rw [List.map_ofFn]
    refine congr_arg List.ofFn (funext fun t => ?_)
    exact eval_stepMatForm n (n - 1 - t.val) (by omega)
  simp only [Matrix.map_apply] at hprod
  rw [hmap] at hprod
  rw [hprod, prod_stepMat_det M]
  have hsgn : (MvPolynomial.C (if Even n then (1 : ℚ) else -1) :
      MvPolynomial (Fin n × Fin n) ℚ) * (-1 : MvPolynomial (Fin n × Fin n) ℚ) ^ n = 1 := by
    rw [show (-1 : MvPolynomial (Fin n × Fin n) ℚ) = MvPolynomial.C (-1) from by simp]
    rw [← map_pow (MvPolynomial.C : ℚ →+* MvPolynomial (Fin n × Fin n) ℚ) (-1) n]
    rw [← map_mul (MvPolynomial.C : ℚ →+* MvPolynomial (Fin n × Fin n) ℚ)]
    rcases Nat.even_or_odd n with he | ho
    · simp [he, Even.neg_one_pow he]
    · have hne : ¬Even n := Nat.not_even_iff_odd.mpr ho
      simp [hne, Odd.neg_one_pow ho]
  rw [← mul_assoc, hsgn, one_mul]
  rfl

lemma size_detFormula (n : ℕ) (hn : 2 ≤ n) :
    (detFormula n hn).size ≤ n ^ (15 * Nat.log 2 n) := by
  dsimp only [detFormula]
  simp only [Formula.size]
  let h := Nat.log 2 n + 1
  have hlog_pos : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have h_le : h ≤ 2 * Nat.log 2 n := by omega
  have hn_lt : n ≤ 2 ^ h := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
  let ms := List.ofFn fun t : Fin n => stepMatForm n (n - 1 - t.val) (by omega)
  have hlen : ms.length ≤ 2 ^ h := by
    simp only [ms, List.length_ofFn]
    exact hn_lt
  have hmem : ∀ A ∈ ms, ∀ i j : Fin (n + 1), (A i j).size ≤ 4 * n ^ 2 * (2 * n) ^ h := by
    intro A hA i j
    rw [List.mem_ofFn] at hA
    rcases hA with ⟨t, rfl⟩
    exact size_stepMatForm n (n - 1 - t.val) (by omega) h hn_lt i j
  have hS : 1 ≤ 4 * n ^ 2 * (2 * n) ^ h := by
    have := Nat.one_le_pow h (2 * n) (by omega)
    nlinarith
  have hsz := size_treeProdMat (Nat.succ_pos n) h (4 * n ^ 2 * (2 * n) ^ h) hS
    ms hlen hmem ⟨n, Nat.lt_succ_self n⟩ 0
  have h1_le : 1 ≤ (2 * (n + 1)) ^ h * (4 * n ^ 2 * (2 * n) ^ h) :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) hS
  have h2n : 2 * n ≤ n ^ 2 := by nlinarith
  have h2np1 : 2 * (n + 1) ≤ n ^ 3 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · decide
    · nlinarith
  have h8n2 : 8 * n ^ 2 ≤ n ^ 5 := by
    have : 8 ≤ n ^ 3 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    nlinarith
  have hstep1 : 1 + (2 * (n + 1)) ^ h * (4 * n ^ 2 * (2 * n) ^ h) ≤
      2 * ((2 * (n + 1)) ^ h * (4 * n ^ 2 * (2 * n) ^ h)) := by omega
  have hstep2 : 2 * ((2 * (n + 1)) ^ h * (4 * n ^ 2 * (2 * n) ^ h)) =
      (8 * n ^ 2) * (2 * (n + 1)) ^ h * (2 * n) ^ h := by ring
  have hstep3 : (8 * n ^ 2) * (2 * (n + 1)) ^ h * (2 * n) ^ h ≤
      n ^ 5 * (n ^ 3) ^ (2 * Nat.log 2 n) * (n ^ 2) ^ (2 * Nat.log 2 n) := by
    have hp1 : (2 * (n + 1)) ^ h ≤ (n ^ 3) ^ (2 * Nat.log 2 n) :=
      le_trans (Nat.pow_le_pow_left h2np1 h) (Nat.pow_le_pow_right (by omega) h_le)
    have hp2 : (2 * n) ^ h ≤ (n ^ 2) ^ (2 * Nat.log 2 n) :=
      le_trans (Nat.pow_le_pow_left h2n h) (Nat.pow_le_pow_right (by omega) h_le)
    exact Nat.mul_le_mul (Nat.mul_le_mul h8n2 hp1) hp2
  have hstep4 : n ^ 5 * (n ^ 3) ^ (2 * Nat.log 2 n) * (n ^ 2) ^ (2 * Nat.log 2 n) ≤
      n ^ (15 * Nat.log 2 n) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    omega
  exact le_trans (Nat.add_le_add_left hsz 1)
    (le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3 hstep4)))

end BuildFormulas

end

end DetFormulaSizeProof

theorem BR.solution : Boundless.Problems.Curated.DeterminantFormulaSize.Upper := by
  refine ⟨15, fun n hn => ?_⟩
  exact ⟨DetFormulaSizeProof.detFormula n hn,
    DetFormulaSizeProof.size_detFormula n hn,
    DetFormulaSizeProof.eval_detFormula n hn⟩

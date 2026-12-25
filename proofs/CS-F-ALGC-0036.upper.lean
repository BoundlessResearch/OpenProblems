import Boundless.Problems.Curated.HurwitzSumOfSquares
import Mathlib.Tactic

namespace CsFAlgc0036Upper

open Boundless.Problems.Curated.HurwitzSumOfSquares

private abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ

private def matMul {n : ℕ} (A B : Mat n) : Mat n :=
  fun i j => ∑ k : Fin n, A i k * B k j

private def matTrans {n : ℕ} (A : Mat n) : Mat n :=
  fun i j => A j i

private def matId (n : ℕ) : Mat n :=
  fun i j => if i = j then 1 else 0

private def matNeg {n : ℕ} (A : Mat n) : Mat n :=
  fun i j => -A i j

private def matScale {n : ℕ} (c : ℂ) (A : Mat n) : Mat n :=
  fun i j => c * A i j

private lemma matMul_assoc {n : ℕ} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma matMul_id_left {n : ℕ} (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  simp [matMul, matId]

private lemma matMul_id_right {n : ℕ} (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  simp [matMul, matId]

private lemma matTrans_id (n : ℕ) : matTrans (matId n) = matId n := by
  funext i j
  simp only [matTrans, matId]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma matTrans_mul {n : ℕ} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma matTrans_scale {n : ℕ} (c : ℂ) (A : Mat n) :
    matTrans (matScale c A) = matScale c (matTrans A) := rfl

private lemma matMul_scale_left {n : ℕ} (c : ℂ) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma matMul_scale_right {n : ℕ} (c : ℂ) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma matScale_mul {n : ℕ} (a b : ℂ) (A : Mat n) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j
  simp [matScale, mul_assoc]

private lemma matScale_one {n : ℕ} (A : Mat n) : matScale 1 A = A := by
  funext i j
  simp [matScale]

private lemma matNeg_eq_scale {n : ℕ} (A : Mat n) : matNeg A = matScale (-1) A := by
  funext i j
  simp [matNeg, matScale]

private lemma matMul_neg_left {n : ℕ} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  rw [matNeg_eq_scale, matNeg_eq_scale, matMul_scale_left]

private lemma matMul_neg_right {n : ℕ} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  rw [matNeg_eq_scale, matNeg_eq_scale, matMul_scale_right]

private lemma matNeg_neg {n : ℕ} (A : Mat n) : matNeg (matNeg A) = A := by
  funext i j
  simp [matNeg]

private lemma matTrans_neg {n : ℕ} (A : Mat n) : matTrans (matNeg A) = matNeg (matTrans A) := rfl

private def matKron {m n : ℕ} (A : Mat m) (B : Mat n) : Mat (m * n) :=
  fun i j =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    A pi.1 pj.1 * B pi.2 pj.2

private lemma matKron_mul {m n : ℕ} (A1 A2 : Mat m) (B1 B2 : Mat n) :
    matMul (matKron A1 B1) (matKron A2 B2) = matKron (matMul A1 A2) (matMul B1 B2) := by
  funext i j
  simp only [matMul, matKron]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun k : Fin (m * n) =>
      A1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
      B1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 *
      (A2 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1 *
      B2 (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm j).2))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  refine Finset.sum_congr rfl fun k2 _ => ?_
  ring

private lemma matKron_trans {m n : ℕ} (A : Mat m) (B : Mat n) :
    matTrans (matKron A B) = matKron (matTrans A) (matTrans B) := rfl

private lemma matKron_id (m n : ℕ) :
    matKron (matId m) (matId n) = matId (m * n) := by
  funext i j
  simp only [matKron, matId]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd (finProdFinEquiv.symm.injective (Prod.ext h1 h2)) hij
    · simp
    · simp
    · simp

private lemma matKron_neg_left {m n : ℕ} (A : Mat m) (B : Mat n) :
    matKron (matNeg A) B = matNeg (matKron A B) := by
  funext i j
  simp [matKron, matNeg]

private lemma matKron_neg_right {m n : ℕ} (A : Mat m) (B : Mat n) :
    matKron A (matNeg B) = matNeg (matKron A B) := by
  funext i j
  simp [matKron, matNeg]

private def mA : Mat 2 := fun i j => if i = j then 0 else 1
private def mB : Mat 2 := fun i j => if i = j then (if i = 0 then 1 else -1) else 0
private def mC : Mat 2 := fun i j => if i = j then 0 else (if i = 0 then -1 else 1)

private lemma mA_trans : matTrans mA = mA := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matTrans, mA]

private lemma mB_trans : matTrans mB = mB := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matTrans, mB]

private lemma mC_trans : matTrans mC = matNeg mC := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matTrans, matNeg, mC]

private lemma mA_sq : matMul mA mA = matId 2 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matId, mA, Fin.sum_univ_two]

private lemma mB_sq : matMul mB mB = matId 2 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matId, mB]

private lemma mC_sq : matMul mC mC = matNeg (matId 2) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matId, matNeg, mC, Fin.sum_univ_two]

private lemma mA_mB : matMul mA mB = matNeg (matMul mB mA) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matNeg, mA, mB, Fin.sum_univ_two]

private lemma mA_mC : matMul mA mC = matNeg (matMul mC mA) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matNeg, mA, mC, Fin.sum_univ_two]

private lemma mB_mC : matMul mB mC = matNeg (matMul mC mB) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matNeg, mB, mC, Fin.sum_univ_two]

private def qMat : Fin 3 → Mat (2 * 2)
  | ⟨0, _⟩ => matKron mC (matId 2)
  | ⟨1, _⟩ => matKron mA mC
  | ⟨2, _⟩ => matKron mB mC

private def rMat : Fin 3 → Mat (2 * 2)
  | ⟨0, _⟩ => matKron (matId 2) mC
  | ⟨1, _⟩ => matKron mC mA
  | ⟨2, _⟩ => matKron mC mB

private lemma qMat_trans (i : Fin 3) : matTrans (qMat i) = matNeg (qMat i) := by
  fin_cases i <;>
    simp [qMat, matKron_trans, matTrans_id, mA_trans, mB_trans, mC_trans,
      matKron_neg_left, matKron_neg_right]

private lemma rMat_trans (i : Fin 3) : matTrans (rMat i) = matNeg (rMat i) := by
  fin_cases i <;>
    simp [rMat, matKron_trans, matTrans_id, mA_trans, mB_trans, mC_trans,
      matKron_neg_left, matKron_neg_right]

private lemma qMat_sq (i : Fin 3) : matMul (qMat i) (qMat i) = matNeg (matId (2 * 2)) := by
  fin_cases i <;>
    simp [qMat, matKron_mul, matMul_id_left, mA_sq, mB_sq, mC_sq,
      matKron_neg_left, matKron_neg_right, matKron_id]

private lemma rMat_sq (i : Fin 3) : matMul (rMat i) (rMat i) = matNeg (matId (2 * 2)) := by
  fin_cases i <;>
    simp [rMat, matKron_mul, matMul_id_left, mA_sq, mB_sq, mC_sq,
      matKron_neg_left, matKron_neg_right, matKron_id]

private lemma qMat_anti {i j : Fin 3} (h : i ≠ j) :
    matMul (qMat i) (qMat j) = matNeg (matMul (qMat j) (qMat i)) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h
  all_goals
    simp only [qMat, matKron_mul, matMul_id_left, matMul_id_right, mA_mB, mA_mC, mB_mC, mC_sq,
      matKron_neg_left, matKron_neg_right, matNeg_neg]

private lemma rMat_anti {i j : Fin 3} (h : i ≠ j) :
    matMul (rMat i) (rMat j) = matNeg (matMul (rMat j) (rMat i)) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h
  all_goals
    simp only [rMat, matKron_mul, matMul_id_left, matMul_id_right, mA_mB, mA_mC, mB_mC, mC_sq,
      matKron_neg_left, matKron_neg_right, matNeg_neg]

private lemma qMat_rMat_comm (i j : Fin 3) :
    matMul (qMat i) (rMat j) = matMul (rMat j) (qMat i) := by
  fin_cases i <;> fin_cases j <;>
    simp only [qMat, rMat, matKron_mul, matMul_id_left, matMul_id_right, mA_mC, mB_mC,
      matKron_neg_left, matKron_neg_right]

private def jMat : Fin 7 → Mat (2 * (2 * 2))
  | ⟨0, _⟩ => matKron mA (qMat 0)
  | ⟨1, _⟩ => matKron mA (qMat 1)
  | ⟨2, _⟩ => matKron mA (qMat 2)
  | ⟨3, _⟩ => matKron mB (rMat 0)
  | ⟨4, _⟩ => matKron mB (rMat 1)
  | ⟨5, _⟩ => matKron mB (rMat 2)
  | ⟨6, _⟩ => matKron mC (matId (2 * 2))

private lemma jMat_trans (i : Fin 7) : matTrans (jMat i) = matNeg (jMat i) := by
  fin_cases i <;>
    simp [jMat, matKron_trans, matTrans_id, mA_trans, mB_trans, mC_trans,
      qMat_trans, rMat_trans, matKron_neg_left, matKron_neg_right]

private lemma jMat_sq (i : Fin 7) :
    matMul (jMat i) (jMat i) = matNeg (matId (2 * (2 * 2))) := by
  fin_cases i <;>
    simp [jMat, matKron_mul, matMul_id_left, mA_sq, mB_sq, mC_sq,
      qMat_sq, rMat_sq, matKron_neg_left, matKron_neg_right, matKron_id]

private lemma jMat_anti {i j : Fin 7} (h : i ≠ j) :
    matMul (jMat i) (jMat j) = matNeg (matMul (jMat j) (jMat i)) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h
  all_goals
    simp only [jMat, matKron_mul, matMul_id_left, matMul_id_right, mA_sq, mB_sq,
      mA_mB, mA_mC, mB_mC, qMat_rMat_comm, matKron_neg_left, matNeg_neg]
  all_goals
    first
    | (rw [qMat_anti (by decide)]; simp [matKron_neg_right])
    | (rw [rMat_anti (by decide)]; simp [matKron_neg_right])

private abbrev N16 := 2 * (2 * (2 * 2))

private def e16 : Fin 8 → Mat N16
  | ⟨0, _⟩ => matKron mA (jMat 0)
  | ⟨1, _⟩ => matKron mA (jMat 1)
  | ⟨2, _⟩ => matKron mA (jMat 2)
  | ⟨3, _⟩ => matKron mA (jMat 3)
  | ⟨4, _⟩ => matKron mA (jMat 4)
  | ⟨5, _⟩ => matKron mA (jMat 5)
  | ⟨6, _⟩ => matKron mA (jMat 6)
  | ⟨7, _⟩ => matKron mC (matId (2 * (2 * 2)))

private def s16 : Mat N16 := matKron mB (matId (2 * (2 * 2)))

private lemma e16_trans (i : Fin 8) : matTrans (e16 i) = matNeg (e16 i) := by
  fin_cases i <;>
    simp [e16, matKron_trans, matTrans_id, mA_trans, mC_trans, jMat_trans,
      matKron_neg_left, matKron_neg_right]

private lemma e16_sq (i : Fin 8) : matMul (e16 i) (e16 i) = matNeg (matId N16) := by
  fin_cases i <;>
    simp [e16, matKron_mul, matMul_id_left, mA_sq, mC_sq, jMat_sq,
      matKron_neg_left, matKron_neg_right, matKron_id]

private lemma e16_anti {i j : Fin 8} (h : i ≠ j) :
    matMul (e16 i) (e16 j) = matNeg (matMul (e16 j) (e16 i)) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h
  all_goals
    simp only [e16, matKron_mul, matMul_id_left, matMul_id_right, mA_sq, mA_mC,
      matKron_neg_left, matNeg_neg]
  all_goals
    rw [jMat_anti (by decide)]
    simp [matKron_neg_right]

private lemma s16_trans : matTrans s16 = s16 := by
  simp [s16, matKron_trans, mB_trans, matTrans_id]

private lemma s16_sq : matMul s16 s16 = matId N16 := by
  simp [s16, matKron_mul, mB_sq, matMul_id_left, matKron_id]

private lemma s16_e16_anti (i : Fin 8) :
    matMul s16 (e16 i) = matNeg (matMul (e16 i) s16) := by
  fin_cases i <;>
    simp only [s16, e16, matKron_mul, matMul_id_left, matMul_id_right]
  all_goals
    first
    | (rw [mA_mB]; simp [matKron_neg_left, matNeg_neg])
    | (rw [mB_mC]; simp [matKron_neg_left])

private structure HRFamily (n t : ℕ) where
  mat : Fin t → Mat n
  trans : ∀ a, matTrans (mat a) = matNeg (mat a)
  sq : ∀ a, matMul (mat a) (mat a) = matNeg (matId n)
  anti : ∀ a b, a ≠ b → matMul (mat a) (mat b) = matNeg (matMul (mat b) (mat a))

private lemma HRFamily.orth {n t : ℕ} (F : HRFamily n t) (a : Fin t) :
    matMul (F.mat a) (matTrans (F.mat a)) = matId n := by
  rw [F.trans a, matMul_neg_right, F.sq a, matNeg_neg]

private def hrBase : HRFamily 1 0 where
  mat := fun a => Fin.elim0 a
  trans := fun a => Fin.elim0 a
  sq := fun a => Fin.elim0 a
  anti := fun a => Fin.elim0 a

private def hrStep {n t : ℕ} (F : HRFamily n t) : HRFamily (N16 * n) (8 + t) where
  mat := fun k =>
    if h : k.1 < 8 then
      matKron (e16 ⟨k.1, h⟩) (matId n)
    else
      matKron s16 (F.mat ⟨k.1 - 8, by omega⟩)
  trans := by
    intro k
    split_ifs with h
    · simp [matKron_trans, e16_trans, matTrans_id, matKron_neg_left]
    · simp [matKron_trans, s16_trans, F.trans, matKron_neg_right]
  sq := by
    intro k
    split_ifs with h
    · simp [matKron_mul, e16_sq, matMul_id_left, matKron_neg_left, matKron_id]
    · simp [matKron_mul, s16_sq, F.sq, matKron_neg_right, matKron_id]
  anti := by
    intro a b hab
    split_ifs with ha hb hb
    · have hne : (⟨a.1, ha⟩ : Fin 8) ≠ ⟨b.1, hb⟩ := fun h =>
        hab (Fin.ext (Fin.mk.inj h))
      simp [matKron_mul, e16_anti hne, matMul_id_left, matKron_neg_left]
    · have h1 := s16_e16_anti ⟨a.1, ha⟩
      simp only [matKron_mul, matMul_id_left, matMul_id_right]
      rw [h1, matKron_neg_left, matNeg_neg]
    · have h1 := s16_e16_anti ⟨b.1, hb⟩
      simp only [matKron_mul, matMul_id_left, matMul_id_right]
      rw [h1, matKron_neg_left]
    · have hne : (⟨a.1 - 8, by omega⟩ : Fin t) ≠ ⟨b.1 - 8, by omega⟩ := fun h => by
        have hv : a.1 - 8 = b.1 - 8 := congrArg Fin.val h
        exact hab (Fin.ext (by omega))
      simp [matKron_mul, s16_sq, F.anti _ _ hne, matKron_neg_right]

private def hrPow : (r : ℕ) → HRFamily (16 ^ r) (8 * r)
  | 0 => hrBase
  | r + 1 =>
    have hn : N16 * 16 ^ r = 16 ^ (r + 1) := by
      show 16 * 16 ^ r = 16 ^ (r + 1)
      rw [pow_succ']
    have ht : 8 + 8 * r = 8 * (r + 1) := by ring
    let F := hrStep (hrPow r)
    hn ▸ ht ▸ F

private def prodList {n t : ℕ} (e : Fin t → Mat n) (A : Finset (Fin t)) :
    List (Fin t) → Mat n
  | [] => matId n
  | i :: is => if i ∈ A then matMul (e i) (prodList e A is) else prodList e A is

private def prodMat {n t : ℕ} (e : Fin t → Mat n) (A : Finset (Fin t)) : Mat n :=
  prodList e A (List.finRange t)

private lemma prodList_orth {n t : ℕ} (F : HRFamily n t) (A : Finset (Fin t))
    (L : List (Fin t)) :
    matMul (prodList F.mat A L) (matTrans (prodList F.mat A L)) = matId n := by
  induction L with
  | nil => simp [prodList, matTrans_id, matMul_id_left]
  | cons i is ih =>
    simp only [prodList]
    split_ifs
    · rw [matTrans_mul, matMul_assoc, ← matMul_assoc (prodList F.mat A is), ih,
        matMul_id_left, F.orth]
    · exact ih

private lemma prodList_comm_single {n t : ℕ} (F : HRFamily n t) (A : Finset (Fin t))
    (a : Fin t) (L : List (Fin t)) (hnd : L.Nodup) :
    matMul (prodList F.mat A L) (F.mat a) =
      matScale ((-1 : ℂ) ^ (L.filter (fun x => x ∈ A ∧ x ≠ a)).length)
        (matMul (F.mat a) (prodList F.mat A L)) := by
  induction L with
  | nil => simp [prodList, matMul_id_left, matMul_id_right, matScale_one]
  | cons i is ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    have ih' := ih hnd'
    simp only [prodList, List.filter_cons]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      rw [matMul_assoc, ih', matMul_scale_right, ← matMul_assoc]
      by_cases hia : i = a
      · subst hia
        simp only [ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, matMul_assoc]
      · simp only [hia, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte,
          List.length_cons, pow_succ]
        rw [F.anti i a hia, matMul_neg_left, matNeg_eq_scale, matScale_mul, matMul_assoc]
    · simp only [hi, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih'

private lemma prodMat_comm_single {n t : ℕ} (F : HRFamily n t) (A : Finset (Fin t))
    (a : Fin t) :
    matMul (prodMat F.mat A) (F.mat a) =
      matScale ((-1 : ℂ) ^ (A.erase a).card) (matMul (F.mat a) (prodMat F.mat A)) := by
  have h := prodList_comm_single F A a (List.finRange t) (List.nodup_finRange t)
  have hlen :
      ((List.finRange t).filter (fun x => x ∈ A ∧ x ≠ a)).length = (A.erase a).card := by
    have hnd : ((List.finRange t).filter (fun x => x ∈ A ∧ x ≠ a)).Nodup :=
      (List.nodup_finRange t).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp [Finset.mem_erase, and_comm]
  rw [hlen] at h
  exact h

private lemma prodList_trans {n t : ℕ} (F : HRFamily n t) (A : Finset (Fin t))
    (L : List (Fin t)) (hnd : L.Nodup) :
    matTrans (prodList F.mat A L) =
      matScale ((-1 : ℂ) ^ ((L.filter (fun x => x ∈ A)).length *
        ((L.filter (fun x => x ∈ A)).length + 1) / 2)) (prodList F.mat A L) := by
  induction L with
  | nil => simp [prodList, matTrans_id, matScale_one]
  | cons i is ih =>
    rcases List.nodup_cons.mp hnd with ⟨hni, hnd'⟩
    have ih' := ih hnd'
    simp only [prodList, List.filter_cons]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      rw [matTrans_mul, ih', F.trans i, matNeg_eq_scale, matMul_scale_left,
        matMul_scale_right, matScale_mul]
      have hcomm := prodList_comm_single F A i is hnd'
      have hfilt : is.filter (fun x => x ∈ A ∧ x ≠ i) = is.filter (fun x => x ∈ A) := by
        refine List.filter_congr fun x hx => ?_
        have hne : x ≠ i := fun h => hni (h ▸ hx)
        simp [hne]
      rw [hfilt] at hcomm
      rw [hcomm, matScale_mul]
      simp only [decide_true, ↓reduceIte, List.length_cons]
      set m := (is.filter (fun x => x ∈ A)).length
      have hexp : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
      rw [hexp, pow_add, pow_succ]
      congr 1
      ring
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih'

private lemma prodMat_trans {n t : ℕ} (F : HRFamily n t) (A : Finset (Fin t)) :
    matTrans (prodMat F.mat A) =
      matScale ((-1 : ℂ) ^ (A.card * (A.card + 1) / 2)) (prodMat F.mat A) := by
  have h := prodList_trans F A (List.finRange t) (List.nodup_finRange t)
  have hlen : ((List.finRange t).filter (fun x => x ∈ A)).length = A.card := by
    have hnd : ((List.finRange t).filter (fun x => x ∈ A)).Nodup :=
      (List.nodup_finRange t).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    simp
  rw [hlen] at h
  exact h

private lemma prodMat_comm_list {n t : ℕ} (F : HRFamily n t) (A B : Finset (Fin t))
    (L : List (Fin t)) :
    matMul (prodMat F.mat A) (prodList F.mat B L) =
      matScale ((-1 : ℂ) ^ ((L.filter (fun x => x ∈ B)).map (fun b => (A.erase b).card)).sum)
        (matMul (prodList F.mat B L) (prodMat F.mat A)) := by
  induction L with
  | nil => simp [prodList, matMul_id_left, matMul_id_right, matScale_one]
  | cons i is ih =>
    simp only [prodList, List.filter_cons]
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte]
      rw [← matMul_assoc, prodMat_comm_single, matMul_scale_left, matMul_assoc,
        ih, matMul_scale_right, matScale_mul]
      simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons, pow_add,
        matMul_assoc]
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma sum_erase_card {t : ℕ} (A B : Finset (Fin t)) :
    ∑ b ∈ B, (A.erase b).card = A.card * B.card - (A ∩ B).card := by
  have h1 : ∀ b ∈ B, (A.erase b).card + (if b ∈ A then 1 else 0) = A.card := by
    intro b _
    by_cases hb : b ∈ A
    · simp only [hb, ↓reduceIte, Finset.card_erase_add_one hb]
    · simp only [hb, ↓reduceIte, Finset.erase_eq_of_notMem hb, add_zero]
  have hsum : ∑ b ∈ B, ((A.erase b).card + (if b ∈ A then 1 else 0)) =
      ∑ _b ∈ B, A.card := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have h2 : ∑ b ∈ B, (if b ∈ A then 1 else 0) = (A ∩ B).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp [and_comm]
  rw [h2] at hsum
  omega

private lemma prodMat_anti_of_parity {n t k : ℕ} (F : HRFamily n t) (A B : Finset (Fin t))
    (hA : A.card = k) (hB : B.card = k) (hpar : (A ∩ B).card % 2 ≠ k % 2) :
    matMul (prodMat F.mat A) (matTrans (prodMat F.mat B)) =
      matNeg (matMul (prodMat F.mat B) (matTrans (prodMat F.mat A))) := by
  have hcomm := prodMat_comm_list F A B (List.finRange t)
  have hsum : (((List.finRange t).filter (fun x => x ∈ B)).map
      (fun b => (A.erase b).card)).sum = ∑ b ∈ B, (A.erase b).card := by
    have hnd : ((List.finRange t).filter (fun x => x ∈ B)).Nodup :=
      (List.nodup_finRange t).filter _
    rw [← List.sum_toFinset _ hnd]
    congr 1
    ext x
    simp
  rw [hsum, sum_erase_card, hA, hB] at hcomm
  have hle : (A ∩ B).card ≤ k * k := by
    calc (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      _ = k := hA
      _ ≤ k * k := Nat.le_mul_self k
  have hodd : (k * k - (A ∩ B).card) % 2 = 1 := by
    have hk2 : (k * k) % 2 = k % 2 := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hsq : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
        omega
      · have hsq : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
        omega
    omega
  have hm1 : (-1 : ℂ) ^ (k * k - (A ∩ B).card) = -1 := by
    rw [← Nat.div_add_mod (k * k - (A ∩ B).card) 2, hodd, pow_add, pow_mul]
    norm_num
  rw [hm1, ← matNeg_eq_scale] at hcomm
  change matMul (prodMat F.mat A) (prodMat F.mat B) =
    matNeg (matMul (prodMat F.mat B) (prodMat F.mat A)) at hcomm
  rw [prodMat_trans F B, prodMat_trans F A, hA, hB,
    matMul_scale_right, matMul_scale_right, hcomm, matNeg_eq_scale, matNeg_eq_scale,
    matScale_mul, matScale_mul]
  congr 1
  ring

private lemma mul_choose_rat (m r : ℕ) :
    (m : ℚ) * (Nat.choose m r : ℚ) =
      ((r + 1 : ℕ) : ℚ) * (Nat.choose m (r + 1) : ℚ) +
      (r : ℚ) * (Nat.choose m r : ℚ) := by
  by_cases hrm : r ≤ m
  · have hnat : (r + 1) * Nat.choose m (r + 1) = (m - r) * Nat.choose m r := by
      have h := Nat.choose_succ_right_eq m r
      linarith
    have hq : ((r + 1 : ℕ) : ℚ) * (Nat.choose m (r + 1) : ℚ) =
        ((m : ℚ) - (r : ℚ)) * (Nat.choose m r : ℚ) := by
      have hcast : (((r + 1) * Nat.choose m (r + 1) : ℕ) : ℚ) =
          (((m - r) * Nat.choose m r : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hrm] at hcast ⊢
      exact hcast
    linarith
  · have h1 : Nat.choose m r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose m (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma prod_linear_choose_expansion (d s : ℕ) :
    ∃ β : Fin (d + 1) → ℚ, ∀ m : ℕ,
      (∏ j ∈ Finset.range d, ((m : ℚ) - ((s + 2 * j : ℕ) : ℚ))) =
        ∑ r : Fin (d + 1), β r * (Nat.choose m r.1 : ℚ) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun m => ?_⟩
    simp
  | succ d ih =>
    rcases ih with ⟨β, hβ⟩
    let c : ℚ := ((s + 2 * d : ℕ) : ℚ)
    let β' : Fin (d + 2) → ℚ := fun r =>
      (if hr : r.1 ≤ d then ((r.1 : ℚ) - c) * β ⟨r.1, by omega⟩ else 0) +
      (if hr : 1 ≤ r.1 then (r.1 : ℚ) * β ⟨r.1 - 1, by omega⟩ else 0)
    refine ⟨β', fun m => ?_⟩
    rw [Finset.prod_range_succ, hβ m, Finset.sum_mul]
    have hterm : ∀ r : Fin (d + 1),
        β r * (Nat.choose m r.1 : ℚ) * ((m : ℚ) - ((s + 2 * d : ℕ) : ℚ)) =
          β r * (((r.1 : ℚ) - c) * (Nat.choose m r.1 : ℚ)) +
          β r * (((r.1 + 1 : ℕ) : ℚ) * (Nat.choose m (r.1 + 1) : ℚ)) := by
      intro r
      have hmc := mul_choose_rat m r.1
      dsimp only [c]
      calc β r * (Nat.choose m r.1 : ℚ) * ((m : ℚ) - ((s + 2 * d : ℕ) : ℚ))
          = β r * ((m : ℚ) * (Nat.choose m r.1 : ℚ) -
              ((s + 2 * d : ℕ) : ℚ) * (Nat.choose m r.1 : ℚ)) := by ring
        _ = β r * ((((r.1 + 1 : ℕ) : ℚ) * (Nat.choose m (r.1 + 1) : ℚ) +
              (r.1 : ℚ) * (Nat.choose m r.1 : ℚ)) -
              ((s + 2 * d : ℕ) : ℚ) * (Nat.choose m r.1 : ℚ)) := by rw [hmc]
        _ = β r * (((r.1 : ℚ) - ((s + 2 * d : ℕ) : ℚ)) * (Nat.choose m r.1 : ℚ)) +
              β r * (((r.1 + 1 : ℕ) : ℚ) * (Nat.choose m (r.1 + 1) : ℚ)) := by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ r : Fin (d + 1), β r * (((r.1 : ℚ) - c) * (Nat.choose m r.1 : ℚ)) =
        ∑ r : Fin (d + 2),
          (if hr : r.1 ≤ d then ((r.1 : ℚ) - c) * β ⟨r.1, by omega⟩ else 0) *
            (Nat.choose m r.1 : ℚ) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, show ¬(d + 1 ≤ d) by omega, ↓reduceDIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.1 ≤ d := Nat.le_of_lt_succ r.2
      simp only [Fin.val_castSucc, hr, ↓reduceDIte]
      ring
    have hsum2 :
        ∑ r : Fin (d + 1), β r * (((r.1 + 1 : ℕ) : ℚ) * (Nat.choose m (r.1 + 1) : ℚ)) =
        ∑ r : Fin (d + 2),
          (if hr : 1 ≤ r.1 then (r.1 : ℚ) * β ⟨r.1 - 1, by omega⟩ else 0) *
            (Nat.choose m r.1 : ℚ) := by
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, show ¬(1 ≤ 0) by omega, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : 1 ≤ r.1 + 1 := Nat.succ_pos r.1
      simp only [Fin.val_succ, hr, ↓reduceDIte, Nat.add_sub_cancel]
      have hfin : (⟨r.1, by omega⟩ : Fin (d + 1)) = r := Fin.ext rfl
      rw [hfin]
      push_cast
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [β', add_mul]

private noncomputable def csqrt (q : ℚ) : ℂ :=
  if 0 ≤ q then ((Real.sqrt (q : ℝ) : ℝ) : ℂ)
  else Complex.I * ((Real.sqrt (-(q : ℝ)) : ℝ) : ℂ)

private lemma csqrt_mul_self (q : ℚ) : csqrt q * csqrt q = (q : ℂ) := by
  unfold csqrt
  split_ifs with hq
  · have hr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    simp
  · have hr : (0 : ℝ) ≤ -(q : ℝ) := by
      have : (q : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hq
      linarith
    calc Complex.I * (Real.sqrt (-(q : ℝ)) : ℂ) * (Complex.I * (Real.sqrt (-(q : ℝ)) : ℂ))
        = (Complex.I * Complex.I) *
            ((Real.sqrt (-(q : ℝ)) * Real.sqrt (-(q : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = (-1) * ((-(q : ℝ) : ℝ) : ℂ) := by rw [Complex.I_mul_I, Real.mul_self_sqrt hr]
      _ = (q : ℂ) := by push_cast; ring

private lemma parity_rep_exists (t k : ℕ) :
    let d := k / 2
    let s := ∑ r ∈ Finset.range (d + 1), Nat.choose t r
    ∃ ξ : Finset (Fin t) → Fin s → ℂ,
      (∀ A : Finset (Fin t), A.card = k → ∑ c : Fin s, ξ A c * ξ A c = 1) ∧
      (∀ A B : Finset (Fin t), A.card = k → B.card = k → A ≠ B →
        (A ∩ B).card % 2 = k % 2 → ∑ c : Fin s, ξ A c * ξ B c = 0) := by
  intro d s
  let par : ℕ := k % 2
  obtain ⟨β0, hβ0⟩ := prod_linear_choose_expansion d par
  let denom : ℚ := ∏ j ∈ Finset.range d, ((k : ℚ) - ((par + 2 * j : ℕ) : ℚ))
  have hdenom : denom ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hj' : j < d := Finset.mem_range.mp hj
    have hlt : par + 2 * j < k := by omega
    have hltq : ((par + 2 * j : ℕ) : ℚ) < (k : ℚ) := by exact_mod_cast hlt
    linarith
  let β : Fin (d + 1) → ℚ := fun r => β0 r / denom
  let Sd : Finset (Finset (Fin t)) := Finset.univ.filter (fun C => C.card ≤ d)
  have hSd_card : Sd.card = s := by
    have hbij : Sd = (Finset.range (d + 1)).biUnion
        (fun r => Finset.univ.filter (fun C : Finset (Fin t) => C.card = r)) := by
      ext C
      simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun h => ⟨C.card, Nat.lt_succ_of_le h, rfl⟩,
        fun ⟨r, hr, hcr⟩ => hcr ▸ Nat.lt_succ_iff.mp hr⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hpow : Finset.univ.filter (fun C : Finset (Fin t) => C.card = r) =
          Finset.powersetCard r (Finset.univ : Finset (Fin t)) := by
        ext C; simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  let eqv : Fin s ≃ Sd := (Fintype.equivFinOfCardEq (by simp [hSd_card])).symm
  let ξ : Finset (Fin t) → Fin s → ℂ := fun A idx =>
    let C := (eqv idx).1
    have hC : C.card ≤ d := (Finset.mem_filter.mp (eqv idx).2).2
    if C ⊆ A then csqrt (β ⟨C.card, Nat.lt_succ_of_le hC⟩) else 0
  have hdot : ∀ A B : Finset (Fin t),
      ∑ idx : Fin s, ξ A idx * ξ B idx =
        (((∏ j ∈ Finset.range d, (((A ∩ B).card : ℚ) - ((par + 2 * j : ℕ) : ℚ))) /
          denom : ℚ) : ℂ) := by
    intro A B
    rw [Equiv.sum_comp eqv (fun x : Sd =>
      (if x.1 ⊆ A then csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩)
        else 0) *
      (if x.1 ⊆ B then csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩)
        else 0))]
    have hsum1 : ∑ x : Sd,
        (if x.1 ⊆ A then csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩)
          else 0) *
        (if x.1 ⊆ B then csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩)
          else 0) =
        ∑ C ∈ Sd.filter (fun C => C ⊆ A ∩ B),
          if hC : C.card ≤ d then (β ⟨C.card, Nat.lt_succ_of_le hC⟩ : ℂ) else 0 := by
      have hcoe : ∑ x : Sd,
          (if x.1 ⊆ A then
            csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩) else 0) *
          (if x.1 ⊆ B then
            csqrt (β ⟨x.1.card, Nat.lt_succ_of_le (Finset.mem_filter.mp x.2).2⟩) else 0) =
          ∑ C ∈ Sd,
            if hC : C.card ≤ d then
              (if C ⊆ A then csqrt (β ⟨C.card, Nat.lt_succ_of_le hC⟩) else 0) *
              (if C ⊆ B then csqrt (β ⟨C.card, Nat.lt_succ_of_le hC⟩) else 0)
            else 0 := by
        rw [← Finset.sum_coe_sort Sd (fun C =>
          if hC : C.card ≤ d then
            (if C ⊆ A then csqrt (β ⟨C.card, Nat.lt_succ_of_le hC⟩) else 0) *
            (if C ⊆ B then csqrt (β ⟨C.card, Nat.lt_succ_of_le hC⟩) else 0)
          else 0)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hCd : x.1.card ≤ d := (Finset.mem_filter.mp x.2).2
        simp only [hCd, ↓reduceDIte]
      rw [hcoe]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCd : C.card ≤ d := (Finset.mem_filter.mp hC).2
      simp only [hCd, ↓reduceDIte, Finset.subset_inter_iff]
      by_cases hA : C ⊆ A <;> by_cases hB : C ⊆ B <;> simp [hA, hB, csqrt_mul_self]
    rw [hsum1]
    have hpart : Sd.filter (fun C => C ⊆ A ∩ B) =
        (Finset.univ : Finset (Fin (d + 1))).biUnion
          (fun r => Finset.powersetCard r.1 (A ∩ B)) := by
      ext C
      simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hCd, hsub⟩
        exact ⟨⟨C.card, Nat.lt_succ_of_le hCd⟩, hsub, rfl⟩
      · intro ⟨r, hsub, hcr⟩
        exact ⟨hcr ▸ Nat.lt_succ_iff.mp r.2, hsub⟩
    rw [hpart, Finset.sum_biUnion]
    · have hinner : ∀ r : Fin (d + 1),
          ∑ C ∈ Finset.powersetCard r.1 (A ∩ B),
            (if hC : C.card ≤ d then (β ⟨C.card, Nat.lt_succ_of_le hC⟩ : ℂ) else 0) =
          ((β r * (Nat.choose (A ∩ B).card r.1 : ℚ) : ℚ) : ℂ) := by
        intro r
        have hcongr : ∑ C ∈ Finset.powersetCard r.1 (A ∩ B),
            (if hC : C.card ≤ d then (β ⟨C.card, Nat.lt_succ_of_le hC⟩ : ℂ) else 0) =
            ∑ _C ∈ Finset.powersetCard r.1 (A ∩ B), (β r : ℂ) := by
          refine Finset.sum_congr rfl fun C hC => ?_
          have hcr : C.card = r.1 := (Finset.mem_powersetCard.mp hC).2
          have hCd : C.card ≤ d := hcr ▸ Nat.lt_succ_iff.mp r.2
          simp only [hCd, ↓reduceDIte]
          congr 2
          exact Fin.ext hcr
        rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        push_cast
        ring
      simp_rw [hinner, ← Rat.cast_sum]
      congr 1
      have hdiv : ∑ r : Fin (d + 1), β r * (Nat.choose (A ∩ B).card r.1 : ℚ) =
          (∑ r : Fin (d + 1), β0 r * (Nat.choose (A ∩ B).card r.1 : ℚ)) / denom := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [β, div_mul_eq_mul_div]
      rw [hdiv, ← hβ0 (A ∩ B).card]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      have hc1 := (Finset.mem_powersetCard.mp h1).2
      have hc2 := (Finset.mem_powersetCard.mp h2).2
      exact hne (Fin.ext (hc1.symm.trans hc2))
  refine ⟨ξ, ?_, ?_⟩
  · intro A hA
    rw [hdot A A, Finset.inter_self, hA]
    have hnum : (∏ j ∈ Finset.range d, ((k : ℚ) - ((par + 2 * j : ℕ) : ℚ))) = denom := rfl
    rw [hnum, div_self hdenom, Rat.cast_one]
  · intro A B hA hB hne hpar
    rw [hdot A B]
    have hlt : (A ∩ B).card < k := by
      have hsub : A ∩ B ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
        have hAB : A ⊆ B := heq ▸ Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hAB (by omega)
      calc (A ∩ B).card < A.card := Finset.card_lt_card hsub
        _ = k := hA
    have hj_ex : ∃ j ∈ Finset.range d, par + 2 * j = (A ∩ B).card := by
      refine ⟨((A ∩ B).card - par) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    rcases hj_ex with ⟨j, hj, hjeq⟩
    have hzero :
        ∏ j ∈ Finset.range d, (((A ∩ B).card : ℚ) - ((par + 2 * j : ℕ) : ℚ)) = 0 :=
      Finset.prod_eq_zero hj (by rw [hjeq]; ring)
    rw [hzero, zero_div, Rat.cast_zero]

private lemma hasIdentity_of_hr_matrices {n m s : ℕ} (hnm : n ≤ m)
    (H : Fin m → Fin n → Fin s → ℂ)
    (horth : ∀ a : Fin m, ∀ i j : Fin n,
      ∑ k : Fin s, H a i k * H a j k = if i = j then 1 else 0)
    (hanti : ∀ a b : Fin m, a ≠ b → ∀ i j : Fin n,
      ∑ k : Fin s, (H a i k * H b j k + H b i k * H a j k) = 0) :
    HasIdentity n s := by
  let c : Fin s → Fin n → Fin n → ℂ := fun k i j =>
    H ⟨j.1, lt_of_lt_of_le j.2 hnm⟩ i k
  refine ⟨c, fun x y => ?_⟩
  have hexp : ∑ k : Fin s, (∑ i : Fin n, ∑ j : Fin n, c k i j * x i * y j) ^ 2 =
      ∑ j1 : Fin n, ∑ j2 : Fin n, y j1 * y j2 *
        ∑ i1 : Fin n, ∑ i2 : Fin n, x i1 * x i2 *
          ∑ k : Fin s, c k i1 j1 * c k i2 j2 := by
    have hsq : ∀ k : Fin s,
        (∑ i : Fin n, ∑ j : Fin n, c k i j * x i * y j) ^ 2 =
        ∑ j1 : Fin n, ∑ j2 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
          y j1 * y j2 * (x i1 * x i2 * (c k i1 j1 * c k i2 j2)) := by
      intro k
      rw [sq]
      calc (∑ i1 : Fin n, ∑ j1 : Fin n, c k i1 j1 * x i1 * y j1) *
              (∑ i2 : Fin n, ∑ j2 : Fin n, c k i2 j2 * x i2 * y j2)
          = (∑ j1 : Fin n, ∑ i1 : Fin n, c k i1 j1 * x i1 * y j1) *
              (∑ j2 : Fin n, ∑ i2 : Fin n, c k i2 j2 * x i2 * y j2) := by
            rw [Finset.sum_comm]
        _ = ∑ j1 : Fin n, ∑ j2 : Fin n,
              (∑ i1 : Fin n, c k i1 j1 * x i1 * y j1) *
              (∑ i2 : Fin n, c k i2 j2 * x i2 * y j2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j1 _ => by rw [Finset.mul_sum]
        _ = ∑ j1 : Fin n, ∑ j2 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
              y j1 * y j2 * (x i1 * x i2 * (c k i1 j1 * c k i2 j2)) := by
            refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i2 _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    simp only [Finset.mul_sum]
  rw [hexp]
  let T : Fin n → Fin n → ℂ := fun j1 j2 =>
    y j1 * y j2 * ∑ i1 : Fin n, ∑ i2 : Fin n, x i1 * x i2 *
      ∑ k : Fin s, c k i1 j1 * c k i2 j2
  have hdiag : ∀ j : Fin n, T j j = y j ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    intro j
    simp only [T, c]
    have h1 : ∀ i1 i2 : Fin n,
        ∑ k : Fin s, H ⟨j.1, lt_of_lt_of_le j.2 hnm⟩ i1 k *
          H ⟨j.1, lt_of_lt_of_le j.2 hnm⟩ i2 k = if i1 = i2 then 1 else 0 :=
      horth ⟨j.1, lt_of_lt_of_le j.2 hnm⟩
    simp_rw [h1]
    simp [sq]
  have hoff : ∀ j1 j2 : Fin n, j1 ≠ j2 → T j1 j2 + T j2 j1 = 0 := by
    intro j1 j2 hne
    have hne' : (⟨j1.1, lt_of_lt_of_le j1.2 hnm⟩ : Fin m) ≠
        ⟨j2.1, lt_of_lt_of_le j2.2 hnm⟩ := fun h =>
      hne (Fin.ext (Fin.mk.inj h))
    simp only [T, c]
    have hcomm : y j2 * y j1 = y j1 * y j2 := mul_comm _ _
    rw [hcomm, ← mul_add, ← Finset.sum_add_distrib]
    have hzero : ∑ i1 : Fin n,
        ((∑ i2 : Fin n, x i1 * x i2 *
            ∑ k : Fin s, H ⟨j1.1, lt_of_lt_of_le j1.2 hnm⟩ i1 k *
              H ⟨j2.1, lt_of_lt_of_le j2.2 hnm⟩ i2 k) +
          (∑ i2 : Fin n, x i1 * x i2 *
            ∑ k : Fin s, H ⟨j2.1, lt_of_lt_of_le j2.2 hnm⟩ i1 k *
              H ⟨j1.1, lt_of_lt_of_le j1.2 hnm⟩ i2 k)) = 0 := by
      refine Finset.sum_eq_zero fun i1 _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i2 _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib,
        hanti _ _ hne' i1 i2, mul_zero]
    rw [hzero, mul_zero]
  have htot : (∑ j1 : Fin n, ∑ j2 : Fin n, T j1 j2) +
      (∑ j1 : Fin n, ∑ j2 : Fin n, T j1 j2) =
      2 * ((∑ i : Fin n, x i ^ 2) * (∑ j : Fin n, y j ^ 2)) := by
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hpair : ∀ j1 : Fin n, ∑ j2 : Fin n, (T j1 j2 + T j2 j1) =
        2 * (y j1 ^ 2 * ∑ i : Fin n, x i ^ 2) := by
      intro j1
      rw [Finset.sum_eq_single j1]
      · rw [hdiag j1]; ring
      · intro j2 _ hne; exact hoff j1 j2 hne.symm
      · intro h; exact absurd (Finset.mem_univ j1) h
    simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have htot2 : 2 * (∑ j1 : Fin n, ∑ j2 : Fin n, T j1 j2) =
      2 * ((∑ i : Fin n, x i ^ 2) * (∑ j : Fin n, y j ^ 2)) := by
    rw [two_mul]
    exact htot
  exact (mul_left_cancel₀ h2 htot2).symm

private lemma hasIdentity_pow16 (r k : ℕ)
    (hnm : 16 ^ r ≤ Nat.choose (8 * r) k) :
    HasIdentity (16 ^ r) (16 ^ r * ∑ j ∈ Finset.range (k / 2 + 1), Nat.choose (8 * r) j) := by
  let F := hrPow r
  set t := 8 * r
  set n := 16 ^ r
  set s0 := ∑ j ∈ Finset.range (k / 2 + 1), Nat.choose t j
  obtain ⟨ξ, hξ1, hξ0⟩ := parity_rep_exists t k
  let Sk : Finset (Finset (Fin t)) := Finset.powersetCard k (Finset.univ : Finset (Fin t))
  have hSk_card : Sk.card = Nat.choose t k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eqA : Fin (Nat.choose t k) ≃ Sk :=
    (Fintype.equivFinOfCardEq (by simp [hSk_card])).symm
  let H : Fin (Nat.choose t k) → Fin n → Fin (n * s0) → ℂ := fun a i idx =>
    let p := finProdFinEquiv.symm idx
    prodMat F.mat (eqA a).1 i p.1 * ξ (eqA a).1 p.2
  have hprod : ∀ a b : Fin (Nat.choose t k), ∀ i j : Fin n,
      ∑ idx : Fin (n * s0), H a i idx * H b j idx =
        (∑ c : Fin s0, ξ (eqA a).1 c * ξ (eqA b).1 c) *
          matMul (prodMat F.mat (eqA a).1) (matTrans (prodMat F.mat (eqA b).1)) i j := by
    intro a b i j
    simp only [H]
    rw [← Equiv.sum_comp finProdFinEquiv
      (fun idx : Fin (n * s0) =>
        prodMat F.mat (eqA a).1 i (finProdFinEquiv.symm idx).1 *
          ξ (eqA a).1 (finProdFinEquiv.symm idx).2 *
        (prodMat F.mat (eqA b).1 j (finProdFinEquiv.symm idx).1 *
          ξ (eqA b).1 (finProdFinEquiv.symm idx).2))]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp only [matMul, matTrans, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  refine hasIdentity_of_hr_matrices hnm H ?_ ?_
  · intro a i j
    rw [hprod a a i j]
    have hAc : (eqA a).1.card = k := (Finset.mem_powersetCard.mp (eqA a).2).2
    rw [hξ1 _ hAc, one_mul, prodMat, prodList_orth F (eqA a).1 (List.finRange t)]
    rfl
  · intro a b hab i j
    rw [Finset.sum_add_distrib, hprod a b i j, hprod b a i j]
    have hAc : (eqA a).1.card = k := (Finset.mem_powersetCard.mp (eqA a).2).2
    have hBc : (eqA b).1.card = k := (Finset.mem_powersetCard.mp (eqA b).2).2
    have hne : (eqA a).1 ≠ (eqA b).1 := fun h =>
      hab (eqA.injective (Subtype.ext h))
    have hsym : (∑ c : Fin s0, ξ (eqA b).1 c * ξ (eqA a).1 c) =
        ∑ c : Fin s0, ξ (eqA a).1 c * ξ (eqA b).1 c :=
      Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hsym, ← mul_add]
    by_cases hpar : ((eqA a).1 ∩ (eqA b).1).card % 2 = k % 2
    · rw [hξ0 _ _ hAc hBc hne hpar, zero_mul]
    · have hanti := prodMat_anti_of_parity F (eqA a).1 (eqA b).1 hAc hBc hpar
      have hpt := congrFun (congrFun hanti i) j
      simp only [matNeg] at hpt
      rw [hpt, neg_add_cancel, mul_zero]

private lemma sum_fin_emb {n n' : ℕ} (hnn' : n ≤ n') (f : Fin n' → ℂ)
    (hf : ∀ i : Fin n', n ≤ i.1 → f i = 0) :
    ∑ i : Fin n', f i = ∑ i : Fin n, f ⟨i.1, lt_of_lt_of_le i.2 hnn'⟩ := by
  let emb : Fin n → Fin n' := fun i => ⟨i.1, lt_of_lt_of_le i.2 hnn'⟩
  have h1 :
      ∑ i : Fin n', f i = ∑ i ∈ Finset.univ.filter (fun i : Fin n' => i.1 < n), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < n
    · simp [hi]
    · simp [hi, hf i (by omega)]
  rw [h1]
  symm
  refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
  · intro i _; simp [emb]
  · intro i1 _ i2 _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _; rfl

private lemma hasIdentity_mono {n n' s : ℕ} (hnn' : n ≤ n') (h : HasIdentity n' s) :
    HasIdentity n s := by
  rcases h with ⟨c, hc⟩
  let emb : Fin n → Fin n' := fun i => ⟨i.1, lt_of_lt_of_le i.2 hnn'⟩
  refine ⟨fun k i j => c k (emb i) (emb j), fun x y => ?_⟩
  let x' : Fin n' → ℂ := fun i => if hi : i.1 < n then x ⟨i.1, hi⟩ else 0
  let y' : Fin n' → ℂ := fun j => if hj : j.1 < n then y ⟨j.1, hj⟩ else 0
  have hx_emb : ∀ i : Fin n, x' (emb i) = x i := fun i => by
    simp [x', emb, i.2]
  have hy_emb : ∀ j : Fin n, y' (emb j) = y j := fun j => by
    simp [y', emb, j.2]
  have hsumx : ∑ i : Fin n', x' i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [sum_fin_emb hnn' (fun i => x' i ^ 2) (fun i hi => by
      have : ¬ i.1 < n := by omega
      simp [x', this])]
    refine Finset.sum_congr rfl fun i _ => by rw [hx_emb i]
  have hsumy : ∑ j : Fin n', y' j ^ 2 = ∑ j : Fin n, y j ^ 2 := by
    rw [sum_fin_emb hnn' (fun j => y' j ^ 2) (fun j hj => by
      have : ¬ j.1 < n := by omega
      simp [y', this])]
    refine Finset.sum_congr rfl fun j _ => by rw [hy_emb j]
  have hbil : ∀ k : Fin s,
      ∑ i : Fin n', ∑ j : Fin n', c k i j * x' i * y' j =
        ∑ i : Fin n, ∑ j : Fin n, c k (emb i) (emb j) * x i * y j := by
    intro k
    rw [sum_fin_emb hnn' (fun i => ∑ j : Fin n', c k i j * x' i * y' j) (fun i hi => by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ i.1 < n := by omega
      simp [x', this])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_fin_emb hnn' (fun j => c k (emb i) j * x' (emb i) * y' j) (fun j hj => by
      have : ¬ j.1 < n := by omega
      simp [y', this])]
    refine Finset.sum_congr rfl fun j _ => by rw [hx_emb i, hy_emb j]
  have hmain := hc x' y'
  rw [hsumx, hsumy] at hmain
  simp_rw [hbil] at hmain
  exact hmain

private lemma hasIdentity_sq (n : ℕ) : HasIdentity n (n * n) := by
  let c : Fin (n * n) → Fin n → Fin n → ℂ := fun k i j =>
    if finProdFinEquiv.symm k = (i, j) then 1 else 0
  refine ⟨c, fun x y => ?_⟩
  rw [← finProdFinEquiv.sum_comp]
  simp only [c, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i0 j0 : Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        (if (i0, j0) = (i, j) then (1 : ℂ) else 0) * x i * y j) ^ 2 =
      x i0 ^ 2 * y j0 ^ 2 := by
    intro i0 j0
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (if (i0, j0) = (i, j) then (1 : ℂ) else 0) * x i * y j = x i0 * y j0 := by
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [h1]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma binomial_max_term (t : ℕ) :
    9 ^ t ≤ (t + 1) * (Nat.choose t ((t + 1) / 9) * 8 ^ (t - (t + 1) / 9)) := by
  set k0 := (t + 1) / 9
  have hbin : 9 ^ t = ∑ j ∈ Finset.range (t + 1), Nat.choose t j * 8 ^ (t - j) := by
    have h := add_pow (1 : ℕ) 8 t
    simp only [one_pow, one_mul] at h
    norm_num at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let f : ℕ → ℕ := fun j => Nat.choose t j * 8 ^ (t - j)
  have hstep : ∀ j : ℕ, j < t →
      (8 * (j + 1) ≤ t - j → f j ≤ f (j + 1)) ∧
      (t - j ≤ 8 * (j + 1) → f (j + 1) ≤ f j) := by
    intro j hj
    have hrec : (j + 1) * Nat.choose t (j + 1) = (t - j) * Nat.choose t j := by
      have h := Nat.choose_succ_right_eq t j
      linarith
    have hpow : 8 ^ (t - j) = 8 * 8 ^ (t - (j + 1)) := by
      have hsub : t - j = (t - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have hmul : (j + 1) * f (j + 1) * 8 = (t - j) * f j := by
      simp only [f]
      calc (j + 1) * (Nat.choose t (j + 1) * 8 ^ (t - (j + 1))) * 8
          = ((j + 1) * Nat.choose t (j + 1)) * (8 * 8 ^ (t - (j + 1))) := by ring
        _ = ((t - j) * Nat.choose t j) * 8 ^ (t - j) := by rw [hrec, ← hpow]
        _ = (t - j) * (Nat.choose t j * 8 ^ (t - j)) := by ring
    constructor
    · intro hle
      have h1 : 8 * (j + 1) * f j ≤ (t - j) * f j := Nat.mul_le_mul_right _ hle
      have h2 : 8 * (j + 1) * f j ≤ 8 * (j + 1) * f (j + 1) := by linarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    · intro hle
      have h1 : (t - j) * f j ≤ 8 * (j + 1) * f j := Nat.mul_le_mul_right _ hle
      have h2 : 8 * (j + 1) * f (j + 1) ≤ 8 * (j + 1) * f j := by linarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hinc : ∀ j, j ≤ k0 → f j ≤ f k0 := by
    intro j hjk
    have aux : ∀ d, ∀ j', j' + d = k0 → f j' ≤ f k0 := by
      intro d
      induction d with
      | zero =>
        intro j' hj
        obtain rfl : j' = k0 := by omega
        exact le_rfl
      | succ d ih =>
        intro j' hj
        have hlt : j' < t := by omega
        have hle : 8 * (j' + 1) ≤ t - j' := by omega
        exact le_trans ((hstep j' hlt).1 hle) (ih (j' + 1) (by omega))
    exact aux (k0 - j) j (by omega)
  have hdec : ∀ j, k0 ≤ j → j ≤ t → f j ≤ f k0 := by
    intro j hkj hjt
    have aux : ∀ d, ∀ j', k0 + d = j' → j' ≤ t → f j' ≤ f k0 := by
      intro d
      induction d with
      | zero =>
        intro j' hj _
        obtain rfl : j' = k0 := by omega
        exact le_rfl
      | succ d ih =>
        intro j' hj hjt'
        have hlt : k0 + d < t := by omega
        have hge : t - (k0 + d) ≤ 8 * (k0 + d + 1) := by omega
        have h1 : f (k0 + d + 1) ≤ f (k0 + d) := (hstep (k0 + d) hlt).2 hge
        have h2 : f (k0 + d) ≤ f k0 := ih (k0 + d) rfl (by omega)
        rw [← hj]
        exact le_trans h1 h2
    exact aux (j - k0) j (by omega) hjt
  rw [hbin]
  calc ∑ j ∈ Finset.range (t + 1), f j
      ≤ ∑ _j ∈ Finset.range (t + 1), f k0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjk : j ≤ k0
        · exact hinc j hjk
        · exact hdec j (by omega) hjt
    _ = (t + 1) * f k0 := by simp [Finset.sum_const]

private lemma exp_beats_poly :
    ∃ Q0 : ℕ, ∀ q : ℕ, Q0 ≤ q →
      (9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * (2 ^ 9 * 8 ^ 16) ^ q ≤ (9 ^ 18) ^ q := by
  have hbase : 26 * (2 ^ 9 * 8 ^ 16) ≤ 25 * 9 ^ 18 := by norm_num
  have hratio : ∀ q : ℕ, 26 ^ q * (2 ^ 9 * 8 ^ 16) ^ q ≤ 25 ^ q * (9 ^ 18) ^ q := by
    intro q
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hbase q
  have hbernoulli : ∀ q : ℕ, 3 ≤ q →
      Nat.choose q 3 * 25 ^ (q - 3) ≤ 26 ^ q := by
    intro q hq
    have hbin : (1 + 25) ^ q = ∑ j ∈ Finset.range (q + 1), Nat.choose q j * 25 ^ (q - j) := by
      have h := add_pow (1 : ℕ) 25 q
      simp only [one_pow, one_mul] at h
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h26 : 26 ^ q = (1 + 25) ^ q := by norm_num
    rw [h26, hbin]
    exact Finset.single_le_sum (f := fun j => Nat.choose q j * 25 ^ (q - j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  refine ⟨10 ^ 25, fun q hq => ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hch : q * (q - 1) * (q - 2) = 6 * Nat.choose q 3 := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose q 3
    have h2 : q.descFactorial 3 = q * (q - 1) * (q - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    have h3 : Nat.factorial 3 = 6 := by decide
    rw [h2, h3] at h1
    exact h1
  have hq_lb : (q - 2) ^ 3 ≤ 6 * Nat.choose q 3 := by
    have h1 : (q - 2) * (q - 2) * (q - 2) ≤ q * (q - 1) * (q - 2) := by
      gcongr <;> omega
    have h2 : (q - 2) ^ 3 = (q - 2) * (q - 2) * (q - 2) := by ring
    omega
  have hpoly : 6 * ((9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ 3) ≤ (q - 2) ^ 3 := by
    have h9 : 9 * q + 9 ≤ 10 * (q - 2) := by omega
    have hsq : (9 * q + 9) ^ 2 ≤ 100 * (q - 2) ^ 2 := by nlinarith
    have hcst0 : 6 * (100 * 2 ^ 8 * 8 ^ 14 * 25 ^ 3) ≤ 10 ^ 25 - 2 := by norm_num
    have hcst : 6 * (100 * 2 ^ 8 * 8 ^ 14 * 25 ^ 3) ≤ q - 2 :=
      le_trans hcst0 (Nat.sub_le_sub_right hq 2)
    have h3 : (q - 2) ^ 3 = (q - 2) * (q - 2) ^ 2 := by ring
    nlinarith
  have hdom : (9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ 3 ≤ Nat.choose q 3 :=
    Nat.le_of_mul_le_mul_left (le_trans hpoly hq_lb) (by decide)
  have hstep1 : (9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ q ≤ 26 ^ q := by
    have hp : 25 ^ q = 25 ^ 3 * 25 ^ (q - 3) := by
      rw [← pow_add, Nat.add_sub_of_le hq3]
    calc (9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ q
        = ((9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ 3) * 25 ^ (q - 3) := by rw [hp]; ring
      _ ≤ Nat.choose q 3 * 25 ^ (q - 3) := Nat.mul_le_mul_right _ hdom
      _ ≤ 26 ^ q := hbernoulli q hq3
  have hstep2 : 25 ^ q * ((9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * (2 ^ 9 * 8 ^ 16) ^ q) ≤
      25 ^ q * (9 ^ 18) ^ q := by
    calc 25 ^ q * ((9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * (2 ^ 9 * 8 ^ 16) ^ q)
        = ((9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * 25 ^ q) * (2 ^ 9 * 8 ^ 16) ^ q := by ring
      _ ≤ 26 ^ q * (2 ^ 9 * 8 ^ 16) ^ q := Nat.mul_le_mul_right _ hstep1
      _ ≤ 25 ^ q * (9 ^ 18) ^ q := hratio q
  exact Nat.le_of_mul_le_mul_left hstep2 (by positivity)

private lemma choose_ge_pow16 :
    ∃ R0 : ℕ, ∀ r : ℕ, R0 ≤ r → 16 ^ r ≤ Nat.choose (8 * r) ((8 * r + 1) / 9) := by
  obtain ⟨Q0, hQ0⟩ := exp_beats_poly
  refine ⟨2 * Q0 + 10, fun r hr => ?_⟩
  set t := 8 * r
  set k0 := (t + 1) / 9
  set q := t / 9
  have hq : Q0 ≤ q := by omega
  have hmax := binomial_max_term t
  have ht1 : t + 1 ≤ 9 * q + 9 := by omega
  have htk : t - k0 ≤ 8 * q + 7 := by omega
  have h9t : 9 ^ (9 * q) ≤ 9 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  have h8tk : 8 ^ (t - k0) ≤ 8 ^ (8 * q + 7) := Nat.pow_le_pow_right (by omega) htk
  have h16sq : (16 ^ r) ^ 2 = 2 ^ t := by
    calc (16 ^ r) ^ 2 = (2 ^ 4) ^ (2 * r) := by rw [← pow_mul]; norm_num; ring
      _ = 2 ^ (4 * (2 * r)) := by rw [← pow_mul]
      _ = 2 ^ t := by congr 1; omega
  have h2t : 2 ^ t ≤ 2 ^ (9 * q + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmain := hQ0 q hq
  have hbound : ((t + 1) * (16 ^ r * 8 ^ (t - k0))) ^ 2 ≤ (9 ^ t) ^ 2 := by
    calc ((t + 1) * (16 ^ r * 8 ^ (t - k0))) ^ 2
        = (t + 1) ^ 2 * (16 ^ r) ^ 2 * (8 ^ (t - k0)) ^ 2 := by ring
      _ ≤ (9 * q + 9) ^ 2 * 2 ^ (9 * q + 8) * (8 ^ (8 * q + 7)) ^ 2 := by
          rw [h16sq]
          gcongr
      _ = (9 * q + 9) ^ 2 * 2 ^ 8 * 8 ^ 14 * (2 ^ 9 * 8 ^ 16) ^ q := by
          have h2q : 2 ^ (9 * q + 8) = 2 ^ 8 * (2 ^ 9) ^ q := by
            rw [pow_add, pow_mul]; ring
          have h8q : (8 ^ (8 * q + 7)) ^ 2 = 8 ^ 14 * (8 ^ 16) ^ q := by
            rw [← pow_mul, show (8 * q + 7) * 2 = 16 * q + 14 by ring, pow_add, pow_mul]
            ring
          rw [h2q, h8q, mul_pow]
          ring
      _ ≤ (9 ^ 18) ^ q := hmain
      _ = (9 ^ (9 * q)) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (9 ^ t) ^ 2 := Nat.pow_le_pow_left h9t 2
  have hlin : (t + 1) * (16 ^ r * 8 ^ (t - k0)) ≤ 9 ^ t := by
    by_contra hlt
    push Not at hlt
    have : (9 ^ t) ^ 2 < ((t + 1) * (16 ^ r * 8 ^ (t - k0))) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by omega)
    omega
  have hcomb : ((t + 1) * 8 ^ (t - k0)) * 16 ^ r ≤
      ((t + 1) * 8 ^ (t - k0)) * Nat.choose t k0 := by
    calc ((t + 1) * 8 ^ (t - k0)) * 16 ^ r
        = (t + 1) * (16 ^ r * 8 ^ (t - k0)) := by ring
      _ ≤ 9 ^ t := hlin
      _ ≤ (t + 1) * (Nat.choose t k0 * 8 ^ (t - k0)) := hmax
      _ = ((t + 1) * 8 ^ (t - k0)) * Nat.choose t k0 := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

private lemma choose_tail_bound (r : ℕ) :
    let t := 8 * r
    let d := ((t + 1) / 9) / 2
    ((∑ j ∈ Finset.range (d + 1), Nat.choose t j : ℕ) : ℝ) ≤
      17 * ((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100) := by
  intro t d
  have h18d : 18 * d ≤ t + 1 := by omega
  have hchernoff : (∑ j ∈ Finset.range (d + 1), Nat.choose t j) * 17 ^ (t - d) ≤ 18 ^ t := by
    rw [Finset.sum_mul]
    have hbin : 18 ^ t = ∑ j ∈ Finset.range (t + 1), Nat.choose t j * 17 ^ (t - j) := by
      have h := add_pow (1 : ℕ) 17 t
      simp only [one_pow, one_mul] at h
      norm_num at h
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hbin]
    have hsub : Finset.range (d + 1) ⊆ Finset.range (t + 1) :=
      Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range (d + 1), Nat.choose t j * 17 ^ (t - d)
        ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose t j * 17 ^ (t - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ ∑ j ∈ Finset.range (t + 1), Nat.choose t j * 17 ^ (t - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hkey1 : 18 ^ 18 * 10 ≤ 476 * 17 ^ 17 := by norm_num
  have hkey2 : 476 ^ 19 ≤ 2 ^ 106 * 10 ^ 19 := by norm_num
  have hkey : (18 ^ 18) ^ 19 ≤ 2 ^ 106 * (17 ^ 17) ^ 19 := by
    have h1 : (18 ^ 18) ^ 19 * 10 ^ 19 ≤ 476 ^ 19 * (17 ^ 17) ^ 19 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hkey1 19
    have h2 : 476 ^ 19 * (17 ^ 17) ^ 19 ≤ 2 ^ 106 * (17 ^ 17) ^ 19 * 10 ^ 19 := by
      calc 476 ^ 19 * (17 ^ 17) ^ 19
          ≤ (2 ^ 106 * 10 ^ 19) * (17 ^ 17) ^ 19 := Nat.mul_le_mul_right _ hkey2
        _ = 2 ^ 106 * (17 ^ 17) ^ 19 * 10 ^ 19 := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by positivity)
  have hnat342 : ((∑ j ∈ Finset.range (d + 1), Nat.choose t j) ^ 18) ^ 19 ≤
      17 ^ 19 * 2 ^ (106 * t) := by
    set S := ∑ j ∈ Finset.range (d + 1), Nat.choose t j
    have hmul18 : S ^ 18 * 17 ^ (18 * (t - d)) ≤ 18 ^ (18 * t) := by
      have h1 := Nat.pow_le_pow_left hchernoff 18
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      simpa [mul_comm] using h1
    have hmul : (S ^ 18) ^ 19 * 17 ^ (342 * (t - d)) ≤ 18 ^ (342 * t) := by
      have h2 := Nat.pow_le_pow_left hmul18 19
      calc (S ^ 18) ^ 19 * 17 ^ (342 * (t - d))
          = (S ^ 18 * 17 ^ (18 * (t - d))) ^ 19 := by
            rw [mul_pow]; congr 1; rw [← pow_mul]; congr 1; ring
        _ ≤ (18 ^ (18 * t)) ^ 19 := h2
        _ = 18 ^ (342 * t) := by rw [← pow_mul]; congr 1; ring
    have hexp17 : 323 * t ≤ 19 + 342 * (t - d) := by omega
    have h17cmp : 17 ^ (323 * t) ≤ 17 ^ 19 * 17 ^ (342 * (t - d)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp17
    have h18cmp : 18 ^ (342 * t) ≤ 2 ^ (106 * t) * 17 ^ (323 * t) := by
      calc 18 ^ (342 * t)
          = ((18 ^ 18) ^ 19) ^ t := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (2 ^ 106 * (17 ^ 17) ^ 19) ^ t := Nat.pow_le_pow_left hkey t
        _ = 2 ^ (106 * t) * 17 ^ (323 * t) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
    have hcomb : 17 ^ (342 * (t - d)) * (S ^ 18) ^ 19 ≤
        17 ^ (342 * (t - d)) * (17 ^ 19 * 2 ^ (106 * t)) := by
      calc 17 ^ (342 * (t - d)) * (S ^ 18) ^ 19
          = (S ^ 18) ^ 19 * 17 ^ (342 * (t - d)) := by ring
        _ ≤ 18 ^ (342 * t) := hmul
        _ ≤ 2 ^ (106 * t) * 17 ^ (323 * t) := h18cmp
        _ ≤ 2 ^ (106 * t) * (17 ^ 19 * 17 ^ (342 * (t - d))) :=
            Nat.mul_le_mul_left _ h17cmp
        _ = 17 ^ (342 * (t - d)) * (17 ^ 19 * 2 ^ (106 * t)) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  let S := ∑ j ∈ Finset.range (d + 1), Nat.choose t j
  have hreal19 : (((S : ℝ) ^ (18 : ℕ)) ^ (19 : ℕ)) ≤
      ((17 * ((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100)) ^ (18 : ℕ)) ^ (19 : ℕ) := by
    have hr1 : ((S : ℝ) ^ (18 : ℕ)) ^ (19 : ℕ) ≤
        (17 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (106 * t) := by exact_mod_cast hnat342
    have h17 : (17 : ℝ) ^ (19 : ℕ) ≤ ((17 : ℝ) ^ (18 : ℕ)) ^ (19 : ℕ) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (106 * t) ≤
        ((((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100)) ^ (18 : ℕ)) ^ (19 : ℕ) := by
      have h16 : ((16 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ ((4 * r : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        push_cast
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, ← pow_mul]
      rw [h16, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 18,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 19,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) (106 * t)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have ht : (t : ℝ) = 8 * (r : ℝ) := by exact_mod_cast rfl
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      push_cast
      linarith
    rw [mul_pow, mul_pow]
    calc ((S : ℝ) ^ (18 : ℕ)) ^ (19 : ℕ)
        ≤ (17 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (106 * t) := hr1
      _ ≤ ((17 : ℝ) ^ (18 : ℕ)) ^ (19 : ℕ) *
            ((((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100)) ^ (18 : ℕ)) ^ (19 : ℕ) :=
          mul_le_mul h17 hpow2 (by positivity) (by positivity)
  have hreal18 : (S : ℝ) ^ (18 : ℕ) ≤
      (17 * ((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100)) ^ (18 : ℕ) :=
    le_of_pow_le_pow_left₀ (by norm_num : (19 : ℕ) ≠ 0) (by positivity) hreal19
  exact le_of_pow_le_pow_left₀ (by norm_num : (18 : ℕ) ≠ 0) (by positivity) hreal18

private lemma exists_pow16_cover (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℕ, n ≤ 16 ^ r ∧ 16 ^ r ≤ 16 * n := by
  have hex : ∃ r : ℕ, n ≤ 16 ^ r := by
    refine ⟨n, ?_⟩
    induction n with
    | zero => omega
    | succ m ih =>
      rw [pow_succ']
      have h1 : 1 ≤ 16 ^ m := Nat.one_le_pow _ _ (by omega)
      omega
  classical
  have hr : n ≤ 16 ^ Nat.find hex := Nat.find_spec hex
  refine ⟨Nat.find hex, hr, ?_⟩
  cases hrf : Nat.find hex with
  | zero =>
    have : 16 ^ 0 = 1 := rfl
    omega
  | succ r' =>
    have hlt : 16 ^ r' < n := by
      have hnot := Nat.find_min hex (show r' < Nat.find hex by omega)
      omega
    rw [pow_succ']
    omega

end CsFAlgc0036Upper

theorem BR.solution : Boundless.Problems.Curated.HurwitzSumOfSquares.Upper := by
  obtain ⟨R0, hR0⟩ := CsFAlgc0036Upper.choose_ge_pow16
  let C1 : ℝ := ((16 ^ R0 : ℕ) : ℝ) ^ (2 : ℕ)
  let C2 : ℝ := 17 * (16 : ℝ) ^ ((162 : ℝ) / 100)
  refine ⟨max C1 C2, fun n hn => ?_⟩
  by_cases hsmall : n ≤ 16 ^ R0
  · refine ⟨n * n, CsFAlgc0036Upper.hasIdentity_sq n, ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((162 : ℝ) / 100) :=
      Real.one_le_rpow hn1 (by norm_num)
    have hnsq : ((n * n : ℕ) : ℝ) ≤ C1 := by
      dsimp only [C1]
      have hnat : n * n ≤ (16 ^ R0) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hsmall hsmall
      exact_mod_cast hnat
    calc ((n * n : ℕ) : ℝ) ≤ C1 * 1 := by linarith
      _ ≤ max C1 C2 * (n : ℝ) ^ ((162 : ℝ) / 100) :=
          mul_le_mul (le_max_left _ _) hpow1 (by positivity) (by positivity)
  · push Not at hsmall
    obtain ⟨r, hr1, hr2⟩ := CsFAlgc0036Upper.exists_pow16_cover n hn
    have hrR0 : R0 ≤ r := by
      by_contra hlt
      push Not at hlt
      have : 16 ^ r ≤ 16 ^ R0 := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
      omega
    have hch := hR0 r hrR0
    have hid16 := CsFAlgc0036Upper.hasIdentity_pow16 r ((8 * r + 1) / 9) hch
    have hid := CsFAlgc0036Upper.hasIdentity_mono hr1 hid16
    refine ⟨_, hid, ?_⟩
    have htail := CsFAlgc0036Upper.choose_tail_bound r
    have h16pos : (0 : ℝ) < ((16 ^ r : ℕ) : ℝ) := by positivity
    have hsplit : ((16 ^ r : ℕ) : ℝ) * ((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100) =
        ((16 ^ r : ℕ) : ℝ) ^ ((162 : ℝ) / 100) := by
      conv_lhs =>
        lhs
        rw [← Real.rpow_one ((16 ^ r : ℕ) : ℝ)]
      rw [← Real.rpow_add h16pos]
      norm_num
    have h16n : ((16 ^ r : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast hr2
    have hpow_le : ((16 ^ r : ℕ) : ℝ) ^ ((162 : ℝ) / 100) ≤
        (16 : ℝ) ^ ((162 : ℝ) / 100) * (n : ℝ) ^ ((162 : ℝ) / 100) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h16n (by norm_num)
    rw [Nat.cast_mul]
    calc ((16 ^ r : ℕ) : ℝ) *
          ((∑ j ∈ Finset.range (((8 * r + 1) / 9) / 2 + 1), Nat.choose (8 * r) j : ℕ) : ℝ)
        ≤ ((16 ^ r : ℕ) : ℝ) * (17 * ((16 ^ r : ℕ) : ℝ) ^ ((62 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 17 * ((16 ^ r : ℕ) : ℝ) ^ ((162 : ℝ) / 100) := by rw [← hsplit]; ring
      _ ≤ C2 * (n : ℝ) ^ ((162 : ℝ) / 100) := by
          dsimp only [C2]
          linarith [mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 17)]
      _ ≤ max C1 C2 * (n : ℝ) ^ ((162 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

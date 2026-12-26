import Boundless.Problems.Curated.FirstFitIntervalRatio
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Boundless.Problems.Curated.FirstFitIntervalRatio

private def isC (bs : List Bool) (k : ℕ) : Bool :=
  bs.getD k false

private def isS (bs : List Bool) (k : ℕ) : Bool :=
  k < bs.length && !(isC bs k) &&
    (isC bs (k + 1) || (0 < k && isC bs (k - 1)))

private def isQ (bs : List Bool) (k : ℕ) : Bool :=
  k < bs.length && !(isC bs k) && !(isS bs k)

private def qLeft (bs : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if isQ bs k then qLeft bs k + 1 else 0

private def qRightAux (bs : List Bool) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if isQ bs k then qRightAux bs (k + 1) fuel + 1 else 0

private def qRight (bs : List Bool) (k : ℕ) : ℕ :=
  qRightAux bs (k + 1) bs.length

private lemma qRightAux_eq (bs : List Bool) (j m n : ℕ)
    (hm : bs.length ≤ j + m) (hn : bs.length ≤ j + n) :
    qRightAux bs j m = qRightAux bs j n := by
  induction m generalizing j n with
  | zero =>
    have hj : ¬ j < bs.length := by omega
    cases n with
    | zero => rfl
    | succ n =>
      have hq : isQ bs j = false := by simp [isQ, hj]
      simp [qRightAux, hq]
  | succ m ih =>
    cases n with
    | zero =>
      have hj : ¬ j < bs.length := by omega
      have hq : isQ bs j = false := by simp [isQ, hj]
      simp [qRightAux, hq]
    | succ n =>
      simp only [qRightAux]
      by_cases hq : isQ bs j = true
      · simp only [hq, ↓reduceIte]
        rw [ih (j + 1) n (by omega) (by omega)]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]

private lemma qRightAux_step (bs : List Bool) (j : ℕ) :
    qRightAux bs j bs.length =
      if isQ bs j then qRightAux bs (j + 1) bs.length + 1 else 0 := by
  by_cases hlen : bs.length = 0
  · have hq : isQ bs j = false := by simp [isQ, hlen]
    simp [hlen, qRightAux, hq]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen
    by_cases hq : isQ bs j = true
    · have hj : j < bs.length := by
        simp only [isQ, Bool.and_eq_true, decide_eq_true_eq] at hq
        exact hq.1.1
      have hm1 : qRightAux bs j bs.length = qRightAux bs (j + 1) m + 1 := by
        rw [hm]
        simp [qRightAux, hq]
      rw [hm1]
      simp only [hq, ↓reduceIte]
      have heq := qRightAux_eq bs (j + 1) m bs.length (by rw [hm]; omega) (by omega)
      rw [heq]
    · have hqf : isQ bs j = false := Bool.eq_false_iff.mpr hq
      rw [hm]
      simp [qRightAux, hqf]

private lemma qRight_succ (bs : List Bool) (k : ℕ) :
    qRight bs k = if isQ bs (k + 1) then qRight bs (k + 1) + 1 else 0 :=
  qRightAux_step bs (k + 1)

private def cRaw (a b : ℕ) : ℚ :=
  (1 - (1 / 2 : ℚ) ^ a) * (1 - (1 / 2 : ℚ) ^ b)

private def runDelta (bs : List Bool) (k : ℕ) : ℚ :=
  if isC bs k then 1
  else if isQ bs k then -cRaw (qLeft bs k + 1) (qRight bs k + 1)
  else 0

private lemma cRaw_zero_left (b : ℕ) : cRaw 0 b = 0 := by
  simp [cRaw]

private lemma cRaw_zero_right (a : ℕ) : cRaw a 0 = 0 := by
  simp [cRaw]

private lemma cRaw_identity (a b : ℕ) :
    (5 / 2 : ℚ) * (-cRaw (a + 1) (b + 1)) -
      (-cRaw a (b + 2) - cRaw (a + 2) b) ≤ -(1 / 2 : ℚ) := by
  simp only [cRaw]
  set x : ℚ := (1 / 2 : ℚ) ^ a
  set y : ℚ := (1 / 2 : ℚ) ^ b
  have hx0 : 0 ≤ x := pow_nonneg (by norm_num) a
  have hy0 : 0 ≤ y := pow_nonneg (by norm_num) b
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have h1 : (1 / 2 : ℚ) ^ (a + 1) = (1 / 2 : ℚ) * x := by rw [pow_succ]; ring
  have h2 : (1 / 2 : ℚ) ^ (a + 2) = (1 / 4 : ℚ) * x := by rw [pow_succ, pow_succ]; ring
  have h3 : (1 / 2 : ℚ) ^ (b + 1) = (1 / 2 : ℚ) * y := by rw [pow_succ]; ring
  have h4 : (1 / 2 : ℚ) ^ (b + 2) = (1 / 4 : ℚ) * y := by rw [pow_succ, pow_succ]; ring
  rw [h1, h2, h3, h4]
  linarith [hxy]

private lemma isC_not_isQ_adj (bs : List Bool) (k : ℕ) :
    isC bs k = true → (0 < k → isQ bs (k - 1) = false) ∧ isQ bs (k + 1) = false := by
  intro hc
  constructor
  · intro hk
    by_cases hkm : k - 1 < bs.length
    · have hkm1 : k - 1 + 1 = k := by omega
      by_cases hc' : isC bs (k - 1) = true
      · simp [isQ, hc']
      · have hs : isS bs (k - 1) = true := by
          simp [isS, hkm, hc', hkm1, hc]
        simp [isQ, hs]
    · simp [isQ, hkm]
  · by_cases hkp : k + 1 < bs.length
    · by_cases hc' : isC bs (k + 1) = true
      · simp [isQ, hc']
      · have hs : isS bs (k + 1) = true := by
          simp [isS, hkp, hc', hc]
        simp [isQ, hs]
    · simp [isQ, hkp]

private lemma isQ_not_isC_adj {bs : List Bool} {k : ℕ} (hq : isQ bs k = true) :
    (0 < k → isC bs (k - 1) = false) ∧ isC bs (k + 1) = false := by
  constructor
  · intro hk
    by_contra hc
    have hc' : isC bs (k - 1) = true := Bool.eq_true_of_not_eq_false hc
    have hq' := (isC_not_isQ_adj bs (k - 1) hc').2
    have hkm1 : k - 1 + 1 = k := by omega
    rw [hkm1, hq] at hq'
    cases hq'
  · by_contra hc
    have hc' : isC bs (k + 1) = true := Bool.eq_true_of_not_eq_false hc
    have hq' := (isC_not_isQ_adj bs (k + 1) hc').1 (by omega)
    simp only [Nat.add_sub_cancel] at hq'
    rw [hq] at hq'
    cases hq'

private lemma runDelta_nonneg_of_not_isQ {bs : List Bool} {k : ℕ} (h : isQ bs k = false) :
    0 ≤ runDelta bs k := by
  unfold runDelta
  split
  · norm_num
  · simp [h] at *

private lemma runDelta_of_isQ_left {bs : List Bool} {k : ℕ} (hq : isQ bs k = true) :
    (if 0 < k then runDelta bs (k - 1) else 0) = -cRaw (qLeft bs k) (qRight bs k + 2) := by
  cases k with
  | zero => simp [qLeft, cRaw_zero_left]
  | succ j =>
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    have hnc : isC bs j = false := (isQ_not_isC_adj hq).1 (Nat.zero_lt_succ j)
    by_cases hqj : isQ bs j = true
    · unfold runDelta
      rw [hnc]
      simp only [Bool.false_eq_true, ↓reduceIte, hqj]
      have hql : qLeft bs (j + 1) = qLeft bs j + 1 := by simp [qLeft, hqj]
      have hqr : qRight bs j = qRight bs (j + 1) + 1 := by rw [qRight_succ, hq]; simp
      rw [hql, hqr]
    · have hqf : isQ bs j = false := Bool.eq_false_iff.mpr hqj
      have hql : qLeft bs (j + 1) = 0 := by simp [qLeft, hqf]
      unfold runDelta
      rw [hnc, hqf, hql]
      simp [cRaw_zero_left]

private lemma runDelta_of_isQ_right {bs : List Bool} {k : ℕ} (hq : isQ bs k = true) :
    runDelta bs (k + 1) = -cRaw (qLeft bs k + 2) (qRight bs k) := by
  have hnc : isC bs (k + 1) = false := (isQ_not_isC_adj hq).2
  by_cases hqp : isQ bs (k + 1) = true
  · unfold runDelta
    rw [hnc]
    simp only [Bool.false_eq_true, ↓reduceIte, hqp]
    have hql : qLeft bs (k + 1) = qLeft bs k + 1 := by simp [qLeft, hq]
    have hqr : qRight bs k = qRight bs (k + 1) + 1 := by rw [qRight_succ, hqp]; simp
    rw [hql, hqr]
  · have hqf : isQ bs (k + 1) = false := Bool.eq_false_iff.mpr hqp
    have hqr : qRight bs k = 0 := by rw [qRight_succ, hqf]; simp
    unfold runDelta
    rw [hnc, hqf, hqr]
    simp [cRaw_zero_right]

private lemma cRaw_ge_neg_half (b : ℕ) : -(1 / 2 : ℚ) ≤ -cRaw 1 b := by
  simp only [cRaw, pow_one]
  have hy0 : 0 ≤ (1 / 2 : ℚ) ^ b := pow_nonneg (by norm_num) b
  have hy1 : (1 / 2 : ℚ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private lemma runDelta_adj_ge_neg_half_of_isS {bs : List Bool} {k : ℕ} (hs : isS bs k = true) :
    -(1 / 2 : ℚ) ≤ (if 0 < k then runDelta bs (k - 1) else 0) ∧
    -(1 / 2 : ℚ) ≤ runDelta bs (k + 1) := by
  constructor
  · by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte]
      by_cases hq : isQ bs (k - 1) = true
      · have hqs : isQ bs k = false := by simp [isQ, hs]
        have hqr : qRight bs (k - 1) = 0 := by
          have hk1 : k - 1 + 1 = k := by omega
          rw [qRight_succ, hk1]
          simp [hqs]
        have hnc : isC bs (k - 1) = false := by
          by_contra hc
          have hc' := Bool.eq_true_of_not_eq_false hc
          simp [isQ, hc'] at hq
        unfold runDelta
        rw [hnc]
        simp only [Bool.false_eq_true, ↓reduceIte, hq, hqr, Nat.zero_add, cRaw, pow_one]
        have hx0 : 0 ≤ (1 / 2 : ℚ) ^ (qLeft bs (k - 1) + 1) := pow_nonneg (by norm_num) _
        have hx1 : (1 / 2 : ℚ) ^ (qLeft bs (k - 1) + 1) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      · have hqf := Bool.eq_false_iff.mpr hq
        linarith [runDelta_nonneg_of_not_isQ hqf]
    · simp only [hk, ↓reduceIte]; norm_num
  · by_cases hq : isQ bs (k + 1) = true
    · have hqs : isQ bs k = false := by simp [isQ, hs]
      have hql : qLeft bs (k + 1) = 0 := by simp [qLeft, hqs]
      have hnc : isC bs (k + 1) = false := by
        by_contra hc
        have hc' := Bool.eq_true_of_not_eq_false hc
        simp [isQ, hc'] at hq
      unfold runDelta
      rw [hnc]
      simp only [Bool.false_eq_true, ↓reduceIte, hq, hql, Nat.zero_add]
      exact cRaw_ge_neg_half (qRight bs (k + 1) + 1)
    · have hqf := Bool.eq_false_iff.mpr hq
      linarith [runDelta_nonneg_of_not_isQ hqf]

private lemma runDelta_cert (bs : List Bool) {k : ℕ} (hk : k < bs.length) :
    (5 / 2 : ℚ) * runDelta bs k -
      ((if 0 < k then runDelta bs (k - 1) else 0) + runDelta bs (k + 1)) ≤
      3 * (if isC bs k then 1 else 0) - 1 / 2 := by
  by_cases hc : isC bs k = true
  · have hrk : runDelta bs k = 1 := by simp [runDelta, hc]
    have hnl : 0 ≤ (if 0 < k then runDelta bs (k - 1) else 0) := by
      split
      · exact runDelta_nonneg_of_not_isQ ((isC_not_isQ_adj bs k hc).1 ‹_›)
      · rfl
    have hnr : 0 ≤ runDelta bs (k + 1) :=
      runDelta_nonneg_of_not_isQ ((isC_not_isQ_adj bs k hc).2)
    simp only [hc, ↓reduceIte]
    rw [hrk]
    linarith
  · have hcf : isC bs k = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : isS bs k = true
    · have hqf : isQ bs k = false := by simp [isQ, hs]
      have hrk : runDelta bs k = 0 := by simp [runDelta, hcf, hqf]
      rw [hrk]
      have hbounds := runDelta_adj_ge_neg_half_of_isS hs
      simp only [isS, hk, hcf, Bool.not_false,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs.2 with hright | ⟨hk0, hleft⟩
      · have hcr : runDelta bs (k + 1) = 1 := by simp [runDelta, hright]
        linarith [hbounds.1]
      · have hcl : (if 0 < k then runDelta bs (k - 1) else 0) = 1 := by
          simp [hk0, runDelta, hleft]
        linarith [hbounds.2]
    · have hsf : isS bs k = false := Bool.eq_false_iff.mpr hs
      have hq : isQ bs k = true := by simp [isQ, hk, hcf, hsf]
      have hrk : runDelta bs k = -cRaw (qLeft bs k + 1) (qRight bs k + 1) := by
        simp [runDelta, hcf, hq]
      rw [hrk, runDelta_of_isQ_left hq, runDelta_of_isQ_right hq]
      linarith [cRaw_identity (qLeft bs k) (qRight bs k)]

private def leftVal (L : List (ℤ × ℚ)) (k : ℕ) : ℚ :=
  if 0 < k then (L.getD (k - 1) (0, 0)).2 else 0

private def rightVal (L : List (ℤ × ℚ)) (k : ℕ) : ℚ :=
  (L.getD (k + 1) (0, 0)).2

private def potAt (L : List (ℤ × ℚ)) (k : ℕ) : ℚ :=
  (5 / 2 : ℚ) * (L.getD k (0, 0)).2 - (leftVal L k + rightVal L k)

private lemma mem_filter_nonneg {L : List (ℤ × ℚ)} {z : ℤ × ℚ}
    (hz : z ∈ L.filter (fun x => decide (0 ≤ x.2))) : 0 ≤ z.2 := by
  simp only [List.mem_filter, decide_eq_true_eq] at hz
  exact hz.2

private lemma leftVal_filter_nonneg (L : List (ℤ × ℚ)) (k : ℕ) :
    0 ≤ leftVal (L.filter (fun x => decide (0 ≤ x.2))) k := by
  unfold leftVal
  split
  · simp only [List.getD_eq_getElem?_getD]
    cases h : (L.filter (fun x => decide (0 ≤ x.2)))[k - 1]? with
    | none => simp
    | some z =>
      have hz : z ∈ L.filter (fun x => decide (0 ≤ x.2)) := List.mem_of_getElem? h
      exact mem_filter_nonneg hz
  · rfl

private lemma zero_val_filter_nonneg (L : List (ℤ × ℚ)) :
    0 ≤ ((L.filter (fun x => decide (0 ≤ x.2))).getD 0 (0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : (L.filter (fun x => decide (0 ≤ x.2)))[0]? with
  | none => simp
  | some z =>
    have hz : z ∈ L.filter (fun x => decide (0 ≤ x.2)) := List.mem_of_getElem? h
    exact mem_filter_nonneg hz

private def fIdx (L : List (ℤ × ℚ)) (k : ℕ) : ℕ :=
  ((L.take k).filter (fun x => decide (0 ≤ x.2))).length

private lemma fIdx_lt (L : List (ℤ × ℚ)) (k : ℕ) (hk : k < L.length)
    (hnonneg : 0 ≤ (L[k]).2) :
    fIdx L k < (L.filter (fun x => decide (0 ≤ x.2))).length := by
  unfold fIdx
  induction L generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero =>
      have ha0 : 0 ≤ a.2 := by simpa using hnonneg
      simp [ha0]
    | succ j =>
      by_cases ha : 0 ≤ a.2
      · simp [List.take_succ_cons, ha]
        have := ih j (by simpa using hk) (by simpa using hnonneg)
        omega
      · simp [List.take_succ_cons, ha]
        exact ih j (by simpa using hk) (by simpa using hnonneg)

private lemma filter_pos_spec (L : List (ℤ × ℚ)) (k : ℕ) (hk : k < L.length)
    (hnonneg : 0 ≤ (L[k]).2) :
    (L.filter (fun x => decide (0 ≤ x.2)))[fIdx L k]'(fIdx_lt L k hk hnonneg) = L[k] ∧
      (fIdx L k = 0 → ∀ i (hi : i < k), (L[i]).2 < 0) ∧
      leftVal L k ≤ leftVal (L.filter (fun x => decide (0 ≤ x.2))) (fIdx L k) ∧
      rightVal L k ≤ rightVal (L.filter (fun x => decide (0 ≤ x.2))) (fIdx L k) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    by_cases ha : 0 ≤ a.2
    · have hfilt : (a :: as).filter (fun x => decide (0 ≤ x.2)) =
          a :: as.filter (fun x => decide (0 ≤ x.2)) := by
        simp [ha]
      cases k with
      | zero =>
        have hf0 : fIdx (a :: as) 0 = 0 := by simp [fIdx]
        refine ⟨by simp [hf0, hfilt], fun _ i hi => by omega,
          by simp [hf0, leftVal], ?_⟩
        simp only [hf0, hfilt, rightVal, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ]
        cases as with
        | nil => simp
        | cons b bs =>
          by_cases hb : 0 ≤ b.2
          · simp [hb]
          · have hlt : b.2 < 0 := lt_of_not_ge hb
            have hr := zero_val_filter_nonneg (b :: bs)
            simp only [List.getD_eq_getElem?_getD] at hr
            simp only [List.getElem?_cons_zero, Option.getD_some]
            linarith
      | succ j =>
        have hf1 : fIdx (a :: as) (j + 1) = fIdx as j + 1 := by
          simp [fIdx, List.take_succ_cons, ha]
        have hj : j < as.length := by simpa using hk
        have hjn : 0 ≤ (as[j]).2 := by simpa using hnonneg
        obtain ⟨heq, hzero, hjl, hjr⟩ := ih j hj hjn
        refine ⟨?_, fun h0 => by omega, ?_, ?_⟩
        · simpa [hf1, hfilt] using heq
        · simp only [hf1, hfilt, leftVal, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
          cases hj0 : fIdx as j with
          | zero =>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
            cases j with
            | zero => simp
            | succ j2 =>
              have hneg := hzero hj0 j2 (Nat.lt_succ_self j2)
              simp only [List.getElem?_cons_succ,
                List.getElem?_eq_getElem (by omega : j2 < as.length), Option.getD_some]
              linarith
          | succ m =>
            have hjp : 0 < fIdx as j := by omega
            unfold leftVal at hjl
            simp only [hjp, ↓reduceIte] at hjl
            cases j with
            | zero =>
              simp [fIdx] at hj0
            | succ j2 =>
              simp only [hj0, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
                List.getElem?_cons_succ] at hjl ⊢
              exact hjl
        · unfold rightVal at hjr ⊢
          simpa [hf1, hfilt, List.getD_eq_getElem?_getD] using hjr
    · have hfilt : (a :: as).filter (fun x => decide (0 ≤ x.2)) =
          as.filter (fun x => decide (0 ≤ x.2)) := by
        simp [ha]
      cases k with
      | zero =>
        exfalso
        exact ha (by simpa using hnonneg)
      | succ j =>
        have hf1 : fIdx (a :: as) (j + 1) = fIdx as j := by
          simp [fIdx, List.take_succ_cons, ha]
        have hj : j < as.length := by simpa using hk
        have hjn : 0 ≤ (as[j]).2 := by simpa using hnonneg
        obtain ⟨heq, hzero, hjl, hjr⟩ := ih j hj hjn
        refine ⟨by simpa [hf1, hfilt] using heq, ?_, ?_, ?_⟩
        · intro h0 i hi
          rw [hf1] at h0
          cases i with
          | zero => exact lt_of_not_ge (by simpa using ha)
          | succ m => exact hzero h0 m (by omega)
        · cases j with
          | zero =>
            simp only [hf1, hfilt, leftVal, Nat.zero_lt_succ, ↓reduceIte, Nat.sub_self,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
            have hlt' : a.2 < 0 := lt_of_not_ge ha
            have hn := leftVal_filter_nonneg as (fIdx as 0)
            unfold leftVal at hn
            simp only [List.getD_eq_getElem?_getD] at hn
            linarith
          | succ m =>
            simp only [hf1, hfilt]
            unfold leftVal at hjl ⊢
            simpa [List.getD_eq_getElem?_getD] using hjl
        · unfold rightVal at hjr ⊢
          simpa [hf1, hfilt, List.getD_eq_getElem?_getD] using hjr

private def propStep (cov : ℤ → Bool) (L : List (ℤ × ℚ)) : List (ℤ × ℚ) :=
  let bs := L.map (fun x => cov x.1)
  L.mapIdx (fun k x => (x.1, x.2 + runDelta bs k))

private def nextState (cov : ℤ → Bool) (L : List (ℤ × ℚ)) : List (ℤ × ℚ) :=
  (propStep cov L).filter (fun x => decide (0 ≤ x.2))

private lemma potAt_propStep_le (cov : ℤ → Bool) (L : List (ℤ × ℚ)) {k : ℕ}
    (hk : k < L.length) :
    potAt (propStep cov L) k - potAt L k ≤
      3 * (if cov (L[k].1) then 1 else 0) - 1 / 2 := by
  set bs := L.map (fun x => cov x.1)
  have hbs_len : bs.length = L.length := by simp [bs]
  have hk_bs : k < bs.length := by omega
  have hisc : isC bs k = cov (L[k].1) := by
    simp [isC, bs, List.getD_eq_getElem?_getD, hk]
  have hcur : ((propStep cov L).getD k (0, 0)).2 =
      (L.getD k (0, 0)).2 + runDelta bs k := by
    simp [propStep, bs, List.getD_eq_getElem?_getD, hk]
  have hleft : leftVal (propStep cov L) k =
      leftVal L k + (if 0 < k then runDelta bs (k - 1) else 0) := by
    unfold leftVal
    split
    · rename_i hk0
      have hkm : k - 1 < L.length := by omega
      simp [propStep, bs, List.getD_eq_getElem?_getD, hkm]
    · simp
  have hright : rightVal (propStep cov L) k = rightVal L k + runDelta bs (k + 1) := by
    unfold rightVal
    by_cases hkp : k + 1 < L.length
    · simp [propStep, bs, List.getD_eq_getElem?_getD, hkp]
    · have hge : bs.length ≤ k + 1 := by omega
      have hnc : isC bs (k + 1) = false := by
        simp [isC, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      have hnq : isQ bs (k + 1) = false := by
        have hnot : ¬ k + 1 < bs.length := by omega
        simp [isQ, hnot]
      have hrd : runDelta bs (k + 1) = 0 := by simp [runDelta, hnc, hnq]
      have hgeL : L.length ≤ k + 1 := by omega
      have hgeP : (propStep cov L).length ≤ k + 1 := by simp [propStep, hgeL]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgeL,
        List.getElem?_eq_none hgeP, hrd]
  unfold potAt
  rw [hcur, hleft, hright]
  have hcert := runDelta_cert bs hk_bs
  rw [hisc] at hcert
  linarith

private lemma pairwise_fst_filter {p : ℤ × ℚ → Bool} {L : List (ℤ × ℚ)}
    (h : L.Pairwise (fun a b => a.1 < b.1)) :
    (L.filter p).Pairwise (fun a b => a.1 < b.1) :=
  h.filter p

private lemma pairwise_fst_propStep (cov : ℤ → Bool) {L : List (ℤ × ℚ)}
    (h : L.Pairwise (fun a b => a.1 < b.1)) :
    (propStep cov L).Pairwise (fun a b => a.1 < b.1) := by
  unfold propStep
  rw [List.pairwise_iff_getElem] at h ⊢
  intro i j hi hj hij
  have hi' : i < L.length := by simpa using hi
  have hj' : j < L.length := by simpa using hj
  simpa using h i j hi' hj' hij

private lemma pairwise_fst_nextState (cov : ℤ → Bool) {L : List (ℤ × ℚ)}
    (h : L.Pairwise (fun a b => a.1 < b.1)) :
    (nextState cov L).Pairwise (fun a b => a.1 < b.1) :=
  pairwise_fst_filter (pairwise_fst_propStep cov h)

private lemma list_pairwise_fst_inj {L : List (ℤ × ℚ)} (h : L.Pairwise (fun a b => a.1 < b.1))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (heq : L[i].1 = L[j].1) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := (List.pairwise_iff_getElem.mp h) i j hi hj hij
    omega
  · have := (List.pairwise_iff_getElem.mp h) j i hj hi hji
    omega

private lemma nextState_nonneg {cov : ℤ → Bool} {L : List (ℤ × ℚ)} {x : ℤ × ℚ}
    (hx : x ∈ nextState cov L) : 0 ≤ x.2 :=
  mem_filter_nonneg hx

private lemma nextState_step {cov : ℤ → Bool} {L : List (ℤ × ℚ)}
    (hsort : L.Pairwise (fun a b => a.1 < b.1))
    {k' : ℕ} (hk' : k' < (nextState cov L).length) :
    ∃ k, ∃ (_ : k < L.length), (nextState cov L)[k'].1 = L[k].1 ∧
      potAt (nextState cov L) k' - potAt L k ≤
        3 * (if cov (L[k].1) then 1 else 0) - 1 / 2 := by
  set P := propStep cov L
  have hmem : (nextState cov L)[k'] ∈ nextState cov L := List.getElem_mem hk'
  have hfilt : (nextState cov L)[k'] ∈ P.filter (fun x => decide (0 ≤ x.2)) := hmem
  rw [List.mem_filter, decide_eq_true_eq] at hfilt
  obtain ⟨k, hkP, hkP_eq⟩ := List.getElem_of_mem hfilt.1
  have hkL : k < L.length := by simpa [P, propStep] using hkP
  have hnonneg : 0 ≤ (P[k]).2 := by rw [hkP_eq]; exact hfilt.2
  have hf_lt := fIdx_lt P k hkP hnonneg
  obtain ⟨hf_eq, _, hfl, hfr⟩ := filter_pos_spec P k hkP hnonneg
  have hsort' := pairwise_fst_nextState cov hsort
  have hk'_eq : fIdx P k = k' := by
    apply list_pairwise_fst_inj hsort' hf_lt hk'
    exact congrArg Prod.fst hf_eq |>.trans (congrArg Prod.fst hkP_eq)
  refine ⟨k, hkL, ?_, ?_⟩
  · have hP1 : P[k].1 = L[k].1 := by simp [P, propStep]
    rw [← hP1, ← hkP_eq]
  · have hpot_le : potAt (nextState cov L) k' ≤ potAt P k := by
      unfold potAt
      have hcur : ((nextState cov L).getD k' (0, 0)).2 = (P.getD k (0, 0)).2 := by
        have hf_lt' : fIdx P k < (nextState cov L).length := hf_lt
        rw [← hk'_eq]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hf_lt', List.getElem?_eq_getElem hkP, Option.getD_some]
        exact congrArg Prod.snd hf_eq
      rw [hk'_eq] at hfl hfr
      change leftVal P k ≤ leftVal (nextState cov L) k' at hfl
      change rightVal P k ≤ rightVal (nextState cov L) k' at hfr
      rw [hcur]
      linarith
    have hprop := potAt_propStep_le cov L hkL
    linarith

private lemma propStep_stay_of_nonneg {cov : ℤ → Bool} {L : List (ℤ × ℚ)}
    (hL : ∀ x ∈ L, 0 ≤ x.2) {k : ℕ} (hk : k < L.length)
    (hr : 0 ≤ runDelta (L.map (fun x => cov x.1)) k) :
    ∃ k', ∃ (_ : k' < (nextState cov L).length), (nextState cov L)[k'].1 = L[k].1 := by
  set P := propStep cov L
  have hkP : k < P.length := by simpa [P, propStep] using hk
  have hLk : 0 ≤ L[k].2 := hL L[k] (List.getElem_mem hk)
  have hPk : 0 ≤ P[k].2 := by
    simp only [P, propStep, List.getElem_mapIdx]
    linarith
  have hf_lt := fIdx_lt P k hkP hPk
  obtain ⟨hf_eq, _, _, _⟩ := filter_pos_spec P k hkP hPk
  refine ⟨fIdx P k, hf_lt, ?_⟩
  have heq : (nextState cov L)[fIdx P k] = P[k] := hf_eq
  rw [heq]
  simp [P, propStep]

private lemma runDelta_nonneg_of_cov_or_adj {bs : List Bool} {k : ℕ} (hk : k < bs.length)
    (h : isC bs k = true ∨ (k + 1 < bs.length ∧ isC bs (k + 1) = true) ∨
      (0 < k ∧ isC bs (k - 1) = true)) :
    0 ≤ runDelta bs k := by
  rcases h with hc | ⟨_, hcr⟩ | ⟨hk0, hcl⟩
  · simp [runDelta, hc]
  · by_cases hc : isC bs k = true
    · simp [runDelta, hc]
    · have hcf := Bool.eq_false_iff.mpr hc
      have hs : isS bs k = true := by simp [isS, hk, hcf, hcr]
      have hqf : isQ bs k = false := by simp [isQ, hs]
      exact runDelta_nonneg_of_not_isQ hqf
  · by_cases hc : isC bs k = true
    · simp [runDelta, hc]
    · have hcf := Bool.eq_false_iff.mpr hc
      have hs : isS bs k = true := by simp [isS, hk, hcf, hk0, hcl]
      have hqf : isQ bs k = false := by simp [isQ, hs]
      exact runDelta_nonneg_of_not_isQ hqf

private lemma finset_card_le_one_color {n : ℕ} {l r : Fin n → ℤ} {f : Fin n → ℕ} {w : ℕ}
    (hcl : CliqueAtMost l r w) (e : ℤ) (cov : ℕ → ℤ → Bool)
    (hcov : ∀ h, cov h e = true → ∃ i : Fin n, f i = h ∧ l i ≤ e ∧ e ≤ r i)
    (m : ℕ) :
    ((Finset.range (m + 1)).filter (fun h => cov h e = true)).card ≤ w := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hS0 : (Finset.range (m + 1)).filter (fun h => cov h e = true) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _ hh
      obtain ⟨i, _⟩ := hcov h hh
      exact Fin.elim0 i
    simp [hS0]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  set S := (Finset.range (m + 1)).filter (fun h => cov h e = true)
  let witness : ℕ → Fin n := fun h =>
    if hh : cov h e = true then Classical.choose (hcov h hh) else ⟨0, hnpos⟩
  have hwit : ∀ h ∈ S, f (witness h) = h ∧ l (witness h) ≤ e ∧ e ≤ r (witness h) := by
    intro h hh
    have hch : cov h e = true := (Finset.mem_filter.mp hh).2
    simp only [witness, hch, ↓reduceDIte]
    exact Classical.choose_spec (hcov h hch)
  have hsub : S.image witness ⊆ Finset.univ.filter (fun i : Fin n => l i ≤ e ∧ e ≤ r i) := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hwit h hh).2
  have hcard : S.card = (S.image witness).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have h1 := (hwit a ha).1
    have h2 := (hwit b hb).1
    rw [← h1, ← h2, hab]
  rw [hcard]
  exact le_trans (Finset.card_le_card hsub) (hcl e)

private def buildState (cols0 : List ℤ) (covBool : ℕ → ℤ → Bool) : ℕ → List (ℤ × ℚ)
  | 0 => (cols0.filter (covBool 0)).map (fun p => (p, 0))
  | h + 1 => nextState (covBool (h + 1)) (buildState cols0 covBool h)

theorem BR.solution : Upper := by
  intro n l r f w hlr hff hcl i₀
  have hw1 : 1 ≤ w := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n => l i ≤ l i₀ ∧ l i₀ ≤ r i) := by
      simp [hlr i₀]
    exact le_trans (Finset.card_pos.mpr ⟨i₀, hmem⟩) (hcl (l i₀))
  let cols0 : List ℤ := (Finset.univ.image l).sort (· ≤ ·)
  have hcols0_sort : cols0.Pairwise (· < ·) := by
    have hle : cols0.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hnd : cols0.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hcols0_mem : ∀ i : Fin n, l i ∈ cols0 := by
    intro i
    simp [cols0]
  let covBool : ℕ → ℤ → Bool :=
    fun h p => (List.finRange n).any (fun i => decide (f i = h ∧ l i ≤ p ∧ p ≤ r i))
  have hcov_iff : ∀ h p, covBool h p = true ↔ ∃ i : Fin n, f i = h ∧ l i ≤ p ∧ p ≤ r i := by
    intro h p
    simp [covBool, List.any_eq_true, List.mem_finRange, decide_eq_true_eq]
  let state := buildState cols0 covBool
  have hstate_sort : ∀ h, (state h).Pairwise (fun a b => a.1 < b.1) := by
    intro h
    induction h with
    | zero =>
      simp only [state, buildState, List.pairwise_map]
      exact hcols0_sort.filter _
    | succ h ih =>
      exact pairwise_fst_nextState (covBool (h + 1)) ih
  have hstate_nonneg : ∀ h, ∀ x ∈ state h, 0 ≤ x.2 := by
    intro h
    induction h with
    | zero =>
      intro x hx
      simp only [state, buildState, List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      rfl
    | succ h _ =>
      intro x hx
      exact nextState_nonneg hx
  have hgrundy : ∀ (v : Fin n) (c : ℕ), c ≤ f v →
      ∃ u : Fin n, f u = c ∧ Overlap l r v u := by
    intro v c hc
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact ⟨v, rfl, hlr v, hlr v⟩
    · obtain ⟨u, _, huv, hfu⟩ := (hff v).2 c hlt
      exact ⟨u, hfu, huv⟩
  have htall : ∀ h (v : Fin n), h ≤ f v →
      ∃ k, ∃ (_ : k < (state h).length), l v ≤ (state h)[k].1 ∧ (state h)[k].1 ≤ r v := by
    intro h
    induction h with
    | zero =>
      intro v _
      obtain ⟨u, hfu, huv⟩ := hgrundy v 0 (Nat.zero_le _)
      let p : ℤ := max (l v) (l u)
      have hp_col : p ∈ cols0 := by
        rcases le_total (l v) (l u) with hvu | huv'
        · simp [p, max_eq_right hvu, hcols0_mem u]
        · simp [p, max_eq_left huv', hcols0_mem v]
      have hp_in_v : l v ≤ p ∧ p ≤ r v := ⟨le_max_left _ _, max_le (hlr v) huv.2⟩
      have hp_in_u : l u ≤ p ∧ p ≤ r u := ⟨le_max_right _ _, max_le huv.1 (hlr u)⟩
      have hpcov : covBool 0 p = true := (hcov_iff 0 p).mpr ⟨u, hfu, hp_in_u⟩
      have hmem : (p, (0 : ℚ)) ∈ state 0 := by
        simp [state, buildState, List.mem_map, List.mem_filter, hp_col, hpcov]
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      refine ⟨k, hk, ?_⟩
      simpa [hkeq] using hp_in_v
    | succ h ih =>
      intro v hv
      have hv_h : h ≤ f v := Nat.le_of_succ_le hv
      obtain ⟨u, hfu, huv⟩ := hgrundy v (h + 1) hv
      have hu_h : h ≤ f u := by omega
      obtain ⟨iv0, hiv0, hv_in⟩ := ih v hv_h
      obtain ⟨iu0, hiu0, hu_in⟩ := ih u hu_h
      let S := (Finset.range (state h).length) ×ˢ (Finset.range (state h).length)
      let P := S.filter (fun p =>
        l v ≤ ((state h)[p.1]?.elim 0 Prod.fst) ∧
        ((state h)[p.1]?.elim 0 Prod.fst) ≤ r v ∧
        l u ≤ ((state h)[p.2]?.elim 0 Prod.fst) ∧
        ((state h)[p.2]?.elim 0 Prod.fst) ≤ r u)
      have hPne : P.Nonempty := by
        refine ⟨(iv0, iu0), ?_⟩
        simp [P, S, hiv0, hiu0, hv_in, hu_in]
      obtain ⟨⟨iv, iu⟩, hmem, hmin⟩ := P.exists_min_image
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) |>.natAbs) hPne
      have hmem' := Finset.mem_filter.mp hmem
      have hiv : iv < (state h).length := by
        have := (Finset.mem_product.mp hmem'.1).1
        simpa using this
      have hiu : iu < (state h).length := by
        have := (Finset.mem_product.mp hmem'.1).2
        simpa using this
      have hvin : l v ≤ (state h)[iv].1 ∧ (state h)[iv].1 ≤ r v := by
        simpa [hiv] using And.intro hmem'.2.1 hmem'.2.2.1
      have huin : l u ≤ (state h)[iu].1 ∧ (state h)[iu].1 ≤ r u := by
        simpa [hiu] using hmem'.2.2.2
      have hdist : Int.natAbs ((iv : ℤ) - (iu : ℤ)) ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Int.natAbs ((iv : ℤ) - (iu : ℤ)) := by omega
        rcases lt_or_gt_of_ne (by omega : iv ≠ iu) with hlt | hgt'
        · have hm : iv + 1 < iu := by omega
          have hm_len : iv + 1 < (state h).length := by omega
          have hord1 := (List.pairwise_iff_getElem.mp (hstate_sort h))
            iv (iv + 1) hiv hm_len (by omega)
          have hord2 := (List.pairwise_iff_getElem.mp (hstate_sort h)) (iv + 1) iu hm_len hiu hm
          have hmid : (state h)[iv + 1].1 ≤ r v ∨ l u ≤ (state h)[iv + 1].1 := by
            have := huv.2
            omega
          rcases hmid with hrv | hlu
          · have hmem1 : (iv + 1, iu) ∈ P := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hm_len, Finset.mem_range.mpr hiu⟩, ?_⟩
              simp [hm_len, hiu, hrv, huin.1, huin.2]
              omega
            have hle := hmin (iv + 1, iu) hmem1
            omega
          · have hmem1 : (iv, iv + 1) ∈ P := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hiv, Finset.mem_range.mpr hm_len⟩, ?_⟩
              simp [hiv, hm_len, hvin.1, hvin.2, hlu]
              omega
            have hle := hmin (iv, iv + 1) hmem1
            omega
        · have hm : iu + 1 < iv := by omega
          have hm_len : iu + 1 < (state h).length := by omega
          have hord1 := (List.pairwise_iff_getElem.mp (hstate_sort h))
            iu (iu + 1) hiu hm_len (by omega)
          have hord2 := (List.pairwise_iff_getElem.mp (hstate_sort h)) (iu + 1) iv hm_len hiv hm
          have hmid : l v ≤ (state h)[iu + 1].1 ∨ (state h)[iu + 1].1 ≤ r u := by
            have := huv.1
            omega
          rcases hmid with hlv | hru
          · have hmem1 : (iu + 1, iu) ∈ P := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hm_len, Finset.mem_range.mpr hiu⟩, ?_⟩
              simp [hm_len, hiu, hlv, huin.1, huin.2]
              omega
            have hle := hmin (iu + 1, iu) hmem1
            omega
          · have hmem1 : (iv, iu + 1) ∈ P := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hiv, Finset.mem_range.mpr hm_len⟩, ?_⟩
              simp [hiv, hm_len, hvin.1, hvin.2, hru]
              omega
            have hle := hmin (iv, iu + 1) hmem1
            omega
      set bs := (state h).map (fun x => covBool (h + 1) x.1)
      have hbs_len : bs.length = (state h).length := by simp [bs]
      have hiu_cov : isC bs iu = true := by
        have hc : covBool (h + 1) ((state h)[iu]).1 = true :=
          (hcov_iff (h + 1) ((state h)[iu]).1).mpr ⟨u, hfu, huin⟩
        simp [isC, bs, List.getD_eq_getElem?_getD, hiu, hc]
      have hcond : isC bs iv = true ∨ (iv + 1 < bs.length ∧ isC bs (iv + 1) = true) ∨
          (0 < iv ∧ isC bs (iv - 1) = true) := by
        rcases (show iv = iu ∨ iu = iv + 1 ∨ iv = iu + 1 by omega) with rfl | rfl | rfl
        · exact Or.inl hiu_cov
        · exact Or.inr (Or.inl ⟨by omega, hiu_cov⟩)
        · exact Or.inr (Or.inr ⟨by omega, by simpa using hiu_cov⟩)
      have hr_nonneg := runDelta_nonneg_of_cov_or_adj (by omega : iv < bs.length) hcond
      obtain ⟨k', hk', hkeq⟩ := propStep_stay_of_nonneg (hstate_nonneg h) hiv hr_nonneg
      have hk'_st : k' < (state (h + 1)).length := hk'
      have hkeq' : (state (h + 1))[k'].1 = (state h)[iv].1 := hkeq
      exact ⟨k', hk'_st, by rw [hkeq']; exact hvin⟩
  obtain ⟨k_top, hk_top, _⟩ := htall (f i₀) i₀ (le_refl _)
  have hne_top : (state (f i₀)).attach.toFinset.Nonempty := by
    refine ⟨⟨(state (f i₀))[k_top], List.getElem_mem hk_top⟩, by simp⟩
  obtain ⟨⟨e_pair, he_mem⟩, _, he_max⟩ :=
    Finset.exists_max_image (state (f i₀)).attach.toFinset (fun x => x.1.2) hne_top
  let e := e_pair.1
  obtain ⟨k_fin, hk_fin, hke_eq⟩ := List.getElem_of_mem he_mem
  have hfinal_pot : 0 ≤ potAt (state (f i₀)) k_fin := by
    unfold potAt
    have hcur : ((state (f i₀)).getD k_fin (0, 0)).2 = e_pair.2 := by
      simp [List.getD_eq_getElem?_getD, hk_fin, hke_eq]
    have hleft : leftVal (state (f i₀)) k_fin ≤ e_pair.2 := by
      unfold leftVal
      split
      · rename_i hk0
        have hkm : k_fin - 1 < (state (f i₀)).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
        exact he_max ⟨(state (f i₀))[k_fin - 1], List.getElem_mem hkm⟩ (by simp)
      · exact hstate_nonneg (f i₀) e_pair he_mem
    have hright : rightVal (state (f i₀)) k_fin ≤ e_pair.2 := by
      unfold rightVal
      by_cases hkp : k_fin + 1 < (state (f i₀)).length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp, Option.getD_some]
        exact he_max ⟨(state (f i₀))[k_fin + 1], List.getElem_mem hkp⟩ (by simp)
      · have hge : (state (f i₀)).length ≤ k_fin + 1 := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
        exact hstate_nonneg (f i₀) e_pair he_mem
    have h0 := hstate_nonneg (f i₀) e_pair he_mem
    rw [hcur]
    linarith
  have h_fst : ∀ {a b : ℕ} (hab : a = b) {k : ℕ} (ha : k < (state a).length),
      (state a)[k].1 = ((state b)[k]'(hab ▸ ha)).1 := by
    intro a b hab k ha
    subst hab
    rfl
  have htele : ∀ h ≤ f i₀, ∃ k, ∃ (_ : k < (state h).length), (state h)[k].1 = e ∧
      potAt (state (f i₀)) k_fin - potAt (state h) k ≤
        3 * ((Finset.range (f i₀ + 1)).filter
          (fun j => h + 1 ≤ j ∧ covBool j e = true)).card -
          (1 / 2 : ℚ) * ((f i₀ - h : ℕ) : ℚ) := by
    intro h
    have hback : ∀ d : ℕ, d ≤ f i₀ →
        ∃ k, ∃ (_ : k < (state (f i₀ - d)).length), (state (f i₀ - d))[k].1 = e ∧
        potAt (state (f i₀)) k_fin - potAt (state (f i₀ - d)) k ≤
          3 * ((Finset.range (f i₀ + 1)).filter
            (fun j => f i₀ - d + 1 ≤ j ∧ covBool j e = true)).card -
            (1 / 2 : ℚ) * (d : ℚ) := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨k_fin, by simpa using hk_fin, ?_, ?_⟩
        · simp [hke_eq, e]
        · have hEmp : (Finset.range (f i₀ + 1)).filter
              (fun j => f i₀ - 0 + 1 ≤ j ∧ covBool j e = true) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
              iff_false, not_and]
            intro hj hge _
            omega
          rw [hEmp]
          simp
      | succ d ih =>
        intro hd
        have hd0 : d ≤ f i₀ := by omega
        obtain ⟨k_cur, hk_cur, hk_cur_e, hbound⟩ := ih hd0
        have heq_succ : f i₀ - d = (f i₀ - (d + 1)) + 1 := by omega
        have hk_cur1 : k_cur < (state ((f i₀ - (d + 1)) + 1)).length := heq_succ ▸ hk_cur
        have hk_cur_e1 : (state ((f i₀ - (d + 1)) + 1))[k_cur].1 = e :=
          (h_fst heq_succ hk_cur).symm.trans hk_cur_e
        obtain ⟨k_prev, hk_prev, hk_prev_e, hstep⟩ :=
          nextState_step (hstate_sort (f i₀ - (d + 1))) hk_cur1
        have hcur_eq : (nextState (covBool (f i₀ - (d + 1) + 1))
            (state (f i₀ - (d + 1))))[k_cur].1 = (state ((f i₀ - (d + 1)) + 1))[k_cur].1 := rfl
        have hke_fin : (state (f i₀ - (d + 1)))[k_prev].1 = e :=
          hk_prev_e.symm.trans (hcur_eq.trans hk_cur_e1)
        refine ⟨k_prev, hk_prev, hke_fin, ?_⟩
        · have hset : (Finset.range (f i₀ + 1)).filter
                (fun j => f i₀ - (d + 1) + 1 ≤ j ∧ covBool j e = true) =
              (if covBool (f i₀ - (d + 1) + 1) e = true then {f i₀ - (d + 1) + 1} else ∅) ∪
              (Finset.range (f i₀ + 1)).filter
                (fun j => f i₀ - d + 1 ≤ j ∧ covBool j e = true) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
            by_cases hc : covBool (f i₀ - (d + 1) + 1) e = true
            · simp only [hc, ↓reduceIte, Finset.mem_singleton]
              constructor
              · rintro ⟨hj1, hj2, hcj⟩
                rcases eq_or_lt_of_le hj2 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨hj1, by omega, hcj⟩
              · rintro (rfl | ⟨hj1, hj2, hcj⟩)
                · exact ⟨by omega, le_refl _, hc⟩
                · exact ⟨hj1, by omega, hcj⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_or]
              constructor
              · rintro ⟨hj1, hj2, hcj⟩
                rcases eq_or_lt_of_le hj2 with rfl | hlt
                · exact absurd hcj hc
                · exact ⟨hj1, by omega, hcj⟩
              · rintro ⟨hj1, hj2, hcj⟩
                exact ⟨hj1, by omega, hcj⟩
          have hcard : ((Finset.range (f i₀ + 1)).filter
                (fun j => f i₀ - (d + 1) + 1 ≤ j ∧ covBool j e = true)).card =
              (if covBool (f i₀ - (d + 1) + 1) e = true then 1 else 0) +
              ((Finset.range (f i₀ + 1)).filter
                (fun j => f i₀ - d + 1 ≤ j ∧ covBool j e = true)).card := by
            rw [hset, Finset.card_union_of_disjoint]
            · split <;> simp
            · split
              · simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_range]
                rintro ⟨_, hge, _⟩
                omega
              · simp
          have hcov_eq : covBool (f i₀ - (d + 1) + 1) ((state (f i₀ - (d + 1)))[k_prev]).1 =
              covBool (f i₀ - (d + 1) + 1) e :=
            congrArg (covBool (f i₀ - (d + 1) + 1)) hke_fin
          have hpot_eq : potAt (nextState (covBool (f i₀ - (d + 1) + 1))
              (state (f i₀ - (d + 1)))) k_cur = potAt (state (f i₀ - d)) k_cur := by
            change potAt (state ((f i₀ - (d + 1)) + 1)) k_cur = potAt (state (f i₀ - d)) k_cur
            rw [heq_succ]
          rw [hcov_eq, hpot_eq] at hstep
          rw [hcard]
          push_cast
          linarith
    intro hh
    have hd : f i₀ - h ≤ f i₀ := by omega
    obtain ⟨k, hk, hke, hb⟩ := hback (f i₀ - h) hd
    have heq : f i₀ - (f i₀ - h) = h := by omega
    have hpot_eq : potAt (state h) k = potAt (state (f i₀ - (f i₀ - h))) k := by rw [heq]
    have hset_eq : (Finset.range (f i₀ + 1)).filter (fun j => h + 1 ≤ j ∧ covBool j e = true) =
        (Finset.range (f i₀ + 1)).filter
          (fun j => f i₀ - (f i₀ - h) + 1 ≤ j ∧ covBool j e = true) := by rw [heq]
    refine ⟨k, heq ▸ hk, (h_fst heq hk).symm.trans hke, ?_⟩
    rw [hpot_eq, hset_eq]
    exact hb
  obtain ⟨k0, hk0, hk0_e, htot⟩ := htele 0 (Nat.zero_le _)
  have hpot0 : potAt (state 0) k0 = 0 := by
    have hz : ∀ k (hk : k < (state 0).length), ((state 0)[k]).2 = 0 := by
      intro k hk
      have hmem := List.getElem_mem hk
      simp only [state, buildState, List.mem_map] at hmem
      obtain ⟨p, _, hp⟩ := hmem
      exact congrArg Prod.snd hp.symm
    have hcur0 : ((state 0).getD k0 (0, 0)).2 = 0 := by
      simp [List.getD_eq_getElem?_getD, hk0, hz k0 hk0]
    have hl0 : leftVal (state 0) k0 = 0 := by
      unfold leftVal
      split
      · rename_i hk0'
        have hkm : k0 - 1 < (state 0).length := by omega
        simp [List.getD_eq_getElem?_getD, hkm, hz (k0 - 1) hkm]
      · rfl
    have hr0 : rightVal (state 0) k0 = 0 := by
      unfold rightVal
      by_cases hkp : k0 + 1 < (state 0).length
      · simp [List.getD_eq_getElem?_getD, hkp, hz (k0 + 1) hkp]
      · have hge : (state 0).length ≤ k0 + 1 := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    unfold potAt
    rw [hcur0, hl0, hr0]
    ring
  have hcov0 : covBool 0 e = true := by
    have hmem : (state 0)[k0] ∈ state 0 := List.getElem_mem hk0
    change (state 0)[k0] ∈ (cols0.filter (covBool 0)).map (fun p => (p, 0)) at hmem
    simp only [List.mem_map, List.mem_filter] at hmem
    obtain ⟨p, ⟨_, hcovp⟩, hp⟩ := hmem
    have hp1 : p = e := by rw [← hk0_e]; exact congrArg Prod.fst hp
    rw [hp1] at hcovp
    exact hcovp
  have hcnt : ((Finset.range (f i₀ + 1)).filter
      (fun j => 1 ≤ j ∧ covBool j e = true)).card + 1 ≤ w := by
    have hdisj : ((Finset.range (f i₀ + 1)).filter (fun j => covBool j e = true)) =
        insert 0 ((Finset.range (f i₀ + 1)).filter (fun j => 1 ≤ j ∧ covBool j e = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hcj⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨hj, by omega, hcj⟩
      · rintro (rfl | ⟨hj, _, hcj⟩)
        · exact ⟨Nat.zero_lt_succ _, hcov0⟩
        · exact ⟨hj, hcj⟩
    have h0notin : 0 ∉ (Finset.range (f i₀ + 1)).filter
        (fun j => 1 ≤ j ∧ covBool j e = true) := by
      simp
    have hle := finset_card_le_one_color hcl e covBool (fun h hh => (hcov_iff h e).mp hh) (f i₀)
    rw [hdisj, Finset.card_insert_of_notMem h0notin] at hle
    exact hle
  have hcnt_q : (((Finset.range (f i₀ + 1)).filter
      (fun j => 1 ≤ j ∧ covBool j e = true)).card : ℚ) ≤ (w : ℚ) - 1 := by
    have hle : ((Finset.range (f i₀ + 1)).filter
        (fun j => 1 ≤ j ∧ covBool j e = true)).card ≤ w - 1 := by omega
    have hcast : (((Finset.range (f i₀ + 1)).filter
        (fun j => 1 ≤ j ∧ covBool j e = true)).card : ℚ) ≤ ((w - 1 : ℕ) : ℚ) :=
      Nat.cast_le.mpr hle
    have hw_cast : ((w - 1 : ℕ) : ℚ) = (w : ℚ) - 1 := Nat.cast_sub hw1
    linarith
  rw [hpot0, Nat.zero_add, Nat.sub_zero] at htot
  have hrat : (f i₀ : ℚ) ≤ 6 * ((w : ℚ) - 1) := by linarith
  have hf_le : f i₀ + 1 ≤ 6 * w := by
    have : ((f i₀ + 1 : ℕ) : ℚ) ≤ (6 * w : ℕ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  omega

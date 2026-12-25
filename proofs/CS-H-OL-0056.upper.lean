import Boundless.Problems.Zip.EdgeWeightedOnlineMatching
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset MeasureTheory
open Boundless.Problems.Zip.EdgeWeightedOnlineMatching

private def triInst (m : ℕ) (π : Equiv.Perm (Fin m)) : List (Fin m → NNReal) :=
  (List.finRange m).map fun t j => if t.val ≤ (π j).val then 1 else 0

private lemma triInst_length (m : ℕ) (π : Equiv.Perm (Fin m)) :
    (triInst m π).length = m := by
  simp [triInst]

private lemma triInst_getElem (m : ℕ) (π : Equiv.Perm (Fin m))
    (i : ℕ) (hi : i < (triInst m π).length) (j : Fin m) :
    ((triInst m π)[i]'hi) j = if i ≤ (π j).val then 1 else 0 := by
  have him : i < m := lt_of_lt_of_eq hi (triInst_length m π)
  have h1 : (triInst m π)[i]'hi =
      (fun t : Fin m => fun k : Fin m => if t.val ≤ (π k).val then (1 : NNReal) else 0)
        ((List.finRange m)[i]'(by simp [him])) := by
    unfold triInst
    exact List.getElem_map _
  rw [h1, List.getElem_finRange]
  rfl

private lemma triInst_get (m : ℕ) (π : Equiv.Perm (Fin m))
    (t : Fin (triInst m π).length) (j : Fin m) :
    (triInst m π).get t j = if t.val ≤ (π j).val then 1 else 0 := by
  rw [List.get_eq_getElem]
  exact triInst_getElem m π t.val t.isLt j

private def optMatch (m : ℕ) (π : Equiv.Perm (Fin m)) :
    Fin (triInst m π).length → Fin (m + 1) :=
  fun t => (π.symm ⟨t.val, lt_of_lt_of_eq t.isLt (triInst_length m π)⟩).castSucc

private lemma optMatch_isMatching (m : ℕ) (π : Equiv.Perm (Fin m)) :
    IsMatching (optMatch m π) := by
  intro s t hst _
  unfold optMatch at hst
  have hinj : π.symm ⟨s.val, lt_of_lt_of_eq s.isLt (triInst_length m π)⟩ =
      π.symm ⟨t.val, lt_of_lt_of_eq t.isLt (triInst_length m π)⟩ :=
    Fin.castSucc_inj.mp hst
  have hfin := π.symm.injective hinj
  have hv : s.val = t.val := congrArg (Fin.val (n := m)) hfin
  exact Fin.ext hv

private lemma matchWeight_optMatch (m : ℕ) (π : Equiv.Perm (Fin m)) :
    matchWeight (triInst m π) (optMatch m π) = (m : NNReal) := by
  unfold matchWeight
  have hterm : ∀ t : Fin (triInst m π).length,
      (if h : (optMatch m π t).val < m then
        (triInst m π).get t ⟨(optMatch m π t).val, h⟩ else 0) = 1 := by
    intro t
    have hlt : (optMatch m π t).val < m :=
      (π.symm ⟨t.val, lt_of_lt_of_eq t.isLt (triInst_length m π)⟩).isLt
    simp only [hlt, dite_true]
    rw [triInst_get]
    have hjeq : (⟨(optMatch m π t).val, hlt⟩ : Fin m) =
        π.symm ⟨t.val, lt_of_lt_of_eq t.isLt (triInst_length m π)⟩ := Fin.ext rfl
    rw [hjeq, Equiv.apply_symm_apply]
    simp
  simp_rw [hterm]
  simp [triInst_length]

private lemma triInst_take_eq_of_symm_agree {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)} {k : ℕ}
    (hagree : ∀ s : Fin m, s.val < k → π₁.symm s = π₂.symm s) :
    (triInst m π₁).take (k + 1) = (triInst m π₂).take (k + 1) := by
  apply List.ext_getElem
  · simp [triInst_length]
  · intro i h1 h2
    have hi_le : i ≤ k := by
      have := h1
      simp only [List.length_take, triInst_length, lt_min_iff] at this
      omega
    have hi_m : i < m := by
      have := h1
      simp only [List.length_take, triInst_length, lt_min_iff] at this
      exact this.2
    rw [List.getElem_take, List.getElem_take]
    funext j
    have he1 : ((triInst m π₁)[i]'(by rw [triInst_length]; exact hi_m)) j =
        if i ≤ (π₁ j).val then 1 else 0 :=
      triInst_getElem m π₁ i (by rw [triInst_length]; exact hi_m) j
    have he2 : ((triInst m π₂)[i]'(by rw [triInst_length]; exact hi_m)) j =
        if i ≤ (π₂ j).val then 1 else 0 :=
      triInst_getElem m π₂ i (by rw [triInst_length]; exact hi_m) j
    rw [he1, he2]
    have hiff : i ≤ (π₁ j).val ↔ i ≤ (π₂ j).val := by
      suffices hlt : (π₁ j).val < i ↔ (π₂ j).val < i by omega
      constructor
      · intro h
        have h1s : π₁.symm (π₁ j) = j := π₁.symm_apply_apply j
        have h2s : π₂.symm (π₁ j) = j := (hagree (π₁ j) (by omega)).symm.trans h1s
        have hpi2 : π₂ j = π₁ j := by
          calc π₂ j = π₂ (π₂.symm (π₁ j)) := congrArg π₂ h2s.symm
            _ = π₁ j := Equiv.apply_symm_apply π₂ (π₁ j)
        rw [hpi2]
        exact h
      · intro h
        have h2s : π₂.symm (π₂ j) = j := π₂.symm_apply_apply j
        have h1s : π₁.symm (π₂ j) = j := (hagree (π₂ j) (by omega)).trans h2s
        have hpi1 : π₁ j = π₂ j := by
          calc π₁ j = π₁ (π₁.symm (π₂ j)) := congrArg π₁ h1s.symm
            _ = π₂ j := Equiv.apply_symm_apply π₁ (π₂ j)
        rw [hpi1]
        exact h
    simp [hiff]

private def detChoice {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) : Fin (m + 1) :=
  D ((triInst m π).take (t.val + 1))

private def matchedBefore {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : ℕ) : Finset (Fin m) :=
  univ.filter fun j => t ≤ (π j).val ∧ ∃ s : Fin m, s.val < t ∧ detChoice D π s = j.castSucc

private def matchedAfter {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) : Finset (Fin m) :=
  univ.filter fun j => t.val ≤ (π j).val ∧ ∃ s : Fin m, s.val ≤ t.val ∧ detChoice D π s = j.castSucc

private lemma matchedBefore_zero {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) : matchedBefore D π 0 = ∅ := by
  ext j
  simp [matchedBefore]

private lemma matchedAfter_card_le_succ {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) :
    (matchedAfter D π t).card ≤ (matchedBefore D π t.val).card + 1 := by
  by_cases hlt : (detChoice D π t).val < m
  · let c : Fin m := ⟨(detChoice D π t).val, hlt⟩
    have hsub : matchedAfter D π t ⊆ insert c (matchedBefore D π t.val) := by
      intro j hj
      simp only [matchedAfter, mem_filter, mem_univ, true_and] at hj
      rcases hj with ⟨hge, s, hs_le, hs_eq⟩
      by_cases hst : s.val = t.val
      · have hs_t : s = t := Fin.ext hst
        subst hs_t
        rw [mem_insert]
        left
        apply Fin.ext
        exact (congrArg Fin.val hs_eq).symm
      · rw [mem_insert]
        right
        simp only [matchedBefore, mem_filter, mem_univ, true_and]
        exact ⟨hge, s, by omega, hs_eq⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · have hsub : matchedAfter D π t ⊆ matchedBefore D π t.val := by
      intro j hj
      simp only [matchedAfter, mem_filter, mem_univ, true_and] at hj
      rcases hj with ⟨hge, s, hs_le, hs_eq⟩
      have hs_ne : s.val ≠ t.val := by
        intro hst
        have hs_t : s = t := Fin.ext hst
        subst hs_t
        have hv := congrArg Fin.val hs_eq
        exact hlt (hv ▸ j.isLt)
      simp only [matchedBefore, mem_filter, mem_univ, true_and]
      exact ⟨hge, s, by omega, hs_eq⟩
    exact (card_le_card hsub).trans (Nat.le_succ _)

private lemma matchedAfter_card_le_rem {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) :
    (matchedAfter D π t).card ≤ m - t.val := by
  have hsub : matchedAfter D π t ⊆ univ.filter fun j : Fin m => t.val ≤ (π j).val := by
    intro j hj
    simp only [matchedAfter, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard : (univ.filter fun j : Fin m => t.val ≤ (π j).val).card = m - t.val := by
    have hbij : (univ.filter fun j : Fin m => t.val ≤ (π j).val).card =
        (univ.filter fun r : Fin m => t.val ≤ r.val).card := by
      refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
      · intro a _ b _ hab; exact π.injective hab
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr
        exact ⟨π.symm r,
          by simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]; exact hr,
          by simp⟩
    rw [hbij]
    have hbij2 : (univ.filter fun r : Fin m => t.val ≤ r.val).card = (Finset.Ico t.val m).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr; simp [hr, r.isLt]
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        simp only [mem_Ico] at hn
        exact ⟨⟨n, hn.2⟩, by simp only [mem_filter, mem_univ, true_and]; exact hn.1, rfl⟩
    rw [hbij2, Nat.card_Ico]
  exact (card_le_card hsub).trans (le_of_eq hcard)

private lemma matchedBefore_succ_eq_erase {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) :
    matchedBefore D π (t.val + 1) = (matchedAfter D π t).erase (π.symm t) := by
  ext j
  simp only [matchedBefore, matchedAfter, mem_erase, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hge, s, hs, hch⟩
    refine ⟨?_, by omega, s, by omega, hch⟩
    intro hj
    subst hj
    rw [Equiv.apply_symm_apply] at hge
    omega
  · rintro ⟨hne, hge, s, hs, hch⟩
    have hpi_ne : π j ≠ t := by
      intro hp
      apply hne
      rw [← hp, Equiv.symm_apply_apply]
    have hval_ne : (π j).val ≠ t.val := fun h => hpi_ne (Fin.ext h)
    exact ⟨by omega, s, by omega, hch⟩

private lemma matchedAfter_card_split {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (t : Fin m) :
    ((matchedBefore D π (t.val + 1)).card : ℝ) +
      (if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0) =
      ((matchedAfter D π t).card : ℝ) := by
  rw [matchedBefore_succ_eq_erase]
  by_cases hmem : π.symm t ∈ matchedAfter D π t
  · simp only [hmem, ite_true]
    have hnat : ((matchedAfter D π t).erase (π.symm t)).card + 1 = (matchedAfter D π t).card :=
      Finset.card_erase_add_one hmem
    exact_mod_cast hnat
  · simp only [hmem, ite_false, add_zero]
    rw [Finset.erase_eq_of_notMem hmem]

private lemma gain_triInst_eq {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1))
    (π : Equiv.Perm (Fin m)) :
    ((gain (triInst m π) (fun t => D ((triInst m π).take (t.val + 1))) : NNReal) : ℝ) =
      ∑ t : Fin m, if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0 := by
  unfold gain
  push_cast
  have hterm : ∀ j : Fin m,
      (((univ.filter fun t : Fin (triInst m π).length =>
          D ((triInst m π).take (t.val + 1)) = j.castSucc).sup
          (fun t => (triInst m π).get t j) : NNReal) : ℝ) =
        if j ∈ matchedAfter D π (π j) then (1 : ℝ) else 0 := by
    intro j
    by_cases hj : j ∈ matchedAfter D π (π j)
    · simp only [hj, ite_true]
      simp only [matchedAfter, mem_filter, mem_univ, true_and] at hj
      rcases hj with ⟨_, s, hs_le, hs_eq⟩
      let s' : Fin (triInst m π).length := ⟨s.val, by rw [triInst_length]; exact s.isLt⟩
      have hge1 : (1 : NNReal) ≤ (univ.filter fun t : Fin (triInst m π).length =>
          D ((triInst m π).take (t.val + 1)) = j.castSucc).sup
          (fun t => (triInst m π).get t j) := by
        have hmem : s' ∈ univ.filter fun t : Fin (triInst m π).length =>
            D ((triInst m π).take (t.val + 1)) = j.castSucc := by
          simp only [mem_filter, mem_univ, true_and]
          exact hs_eq
        have hval : (triInst m π).get s' j = 1 := by
          rw [triInst_get]
          simp [s', hs_le]
        rw [← hval]
        exact Finset.le_sup (f := fun t => (triInst m π).get t j) hmem
      have hle1 : (univ.filter fun t : Fin (triInst m π).length =>
          D ((triInst m π).take (t.val + 1)) = j.castSucc).sup
          (fun t => (triInst m π).get t j) ≤ 1 := by
        apply Finset.sup_le
        intro t _
        rw [triInst_get]
        split_ifs <;> norm_num
      have heq1 : (univ.filter fun t : Fin (triInst m π).length =>
          D ((triInst m π).take (t.val + 1)) = j.castSucc).sup
          (fun t => (triInst m π).get t j) = 1 := le_antisymm hle1 hge1
      rw [heq1]
      simp
    · simp only [hj, ite_false]
      have hle0 : (univ.filter fun t : Fin (triInst m π).length =>
          D ((triInst m π).take (t.val + 1)) = j.castSucc).sup
          (fun t => (triInst m π).get t j) = 0 := by
        apply le_antisymm _ (bot_le)
        apply Finset.sup_le
        intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        rw [triInst_get]
        split_ifs with htle
        · exfalso
          apply hj
          simp only [matchedAfter, mem_filter, mem_univ, true_and]
          let t' : Fin m := ⟨t.val, lt_of_lt_of_eq t.isLt (triInst_length m π)⟩
          exact ⟨le_rfl, t', htle, ht⟩
        · exact le_rfl
      rw [hle0]
      simp
  simp_rw [hterm]
  refine Finset.sum_bij (fun j _ => π j) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _ b _ hab; exact π.injective hab
  · intro t _; exact ⟨π.symm t, mem_univ _, by simp⟩
  · intro j _; simp

private lemma sum_dropped_eq_avg {m : ℕ} (D : List (Fin m → NNReal) → Fin (m + 1)) (t : Fin m) :
    ((m - t.val : ℕ) : ℝ) *
      (∑ π : Equiv.Perm (Fin m), if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0) =
    ∑ π : Equiv.Perm (Fin m), ((matchedAfter D π t).card : ℝ) := by
  have hswap_eq : ∀ r : Fin m, t.val ≤ r.val →
      (∑ π : Equiv.Perm (Fin m), if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0) =
      (∑ π : Equiv.Perm (Fin m), if π.symm r ∈ matchedAfter D π t then (1 : ℝ) else 0) := by
    intro r htr
    let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      Equiv.mulLeft (Equiv.swap t r)
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro π _
    have happ : ∀ j : Fin m, e π j = Equiv.swap t r (π j) := fun _ => rfl
    have hsymm : ∀ s : Fin m, (e π).symm s = π.symm (Equiv.swap t r s) := by
      intro s
      change (Equiv.swap t r * π).symm s = _
      simp [Equiv.Perm.mul_def]
    have hagree : ∀ s : Fin m, s.val < t.val → (e π).symm s = π.symm s := by
      intro s hst
      rw [hsymm]
      have h1 : s ≠ t := fun h => by subst h; omega
      have h2 : s ≠ r := fun h => by subst h; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hch : ∀ s : Fin m, s.val ≤ t.val → detChoice D (e π) s = detChoice D π s := by
      intro s hst
      unfold detChoice
      congr 1
      apply triInst_take_eq_of_symm_agree
      intro u hu
      exact hagree u (by omega)
    have hset : matchedAfter D (e π) t = matchedAfter D π t := by
      ext j
      simp only [matchedAfter, mem_filter, mem_univ, true_and]
      have hge : t.val ≤ (e π j).val ↔ t.val ≤ (π j).val := by
        rw [happ j]
        by_cases h1 : π j = t
        · rw [h1, Equiv.swap_apply_left]; simp [htr]
        · by_cases h2 : π j = r
          · rw [h2, Equiv.swap_apply_right]; simp [htr]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      constructor
      · rintro ⟨hg, s, hs, hc⟩
        exact ⟨hge.mp hg, s, hs, (hch s hs).symm.trans hc⟩
      · rintro ⟨hg, s, hs, hc⟩
        exact ⟨hge.mpr hg, s, hs, (hch s hs).trans hc⟩
    have hmem_t : (e π).symm t = π.symm r := by
      rw [hsymm, Equiv.swap_apply_left]
    rw [hset, hmem_t]
  have hcard_r : (univ.filter fun r : Fin m => t.val ≤ r.val).card = m - t.val := by
    have hbij : (univ.filter fun r : Fin m => t.val ≤ r.val).card = (Finset.Ico t.val m).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr; simp [hr, r.isLt]
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        simp only [mem_Ico] at hn
        exact ⟨⟨n, hn.2⟩, by simp only [mem_filter, mem_univ, true_and]; exact hn.1, rfl⟩
    rw [hbij, Nat.card_Ico]
  calc ((m - t.val : ℕ) : ℝ) *
        (∑ π : Equiv.Perm (Fin m), if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0)
      = ∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
          (∑ π : Equiv.Perm (Fin m), if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0) := by
        rw [Finset.sum_const, hcard_r, nsmul_eq_mul]
    _ = ∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
          (∑ π : Equiv.Perm (Fin m), if π.symm r ∈ matchedAfter D π t then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr
        exact hswap_eq r hr
    _ = ∑ π : Equiv.Perm (Fin m),
          ∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
            (if π.symm r ∈ matchedAfter D π t then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin m), ((matchedAfter D π t).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro π _
        have hnat : (∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
            if π.symm r ∈ matchedAfter D π t then (1 : ℕ) else 0) = (matchedAfter D π t).card := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun r _ => π.symm r) ?_ ?_ ?_
          · intro r hr; simp only [mem_filter] at hr; exact hr.2
          · intro a _ b _ hab; exact π.symm.injective hab
          · intro j hj
            have hge : t.val ≤ (π j).val := by
              simp only [matchedAfter, mem_filter, mem_univ, true_and] at hj
              exact hj.1
            exact ⟨π j,
              by
                simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
                exact ⟨hge, hj⟩,
              by simp⟩
        have hcast : (∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
            if π.symm r ∈ matchedAfter D π t then (1 : ℝ) else 0) =
            ((∑ r ∈ univ.filter (fun r : Fin m => t.val ≤ r.val),
              if π.symm r ∈ matchedAfter D π t then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> simp
        rw [hcast, hnat]

private lemma harmonic_double_sum (m k : ℕ) (hk : k ≤ m) :
    (∑ t : Fin m, if t.val < m - k then
        ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ)
      else (1 : ℝ)) =
      (m : ℝ) - (k : ℝ) * ∑ j ∈ Finset.Icc (k + 1) m, (1 : ℝ) / (j : ℝ) := by
  have h1 : (∑ t : Fin m, if t.val < m - k then
        ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ) else (1 : ℝ)) =
      (∑ t ∈ Finset.range (m - k),
        ∑ s ∈ Finset.range (t + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ)) + (k : ℝ) := by
    have hsplit : (∑ t : Fin m, if t.val < m - k then
        ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ) else (1 : ℝ)) =
        (∑ t ∈ univ.filter (fun t : Fin m => t.val < m - k),
          ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ)) +
        (∑ _t ∈ univ.filter (fun t : Fin m => ¬ t.val < m - k), (1 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : Fin m => t.val < m - k)]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        simp [ht]
      · apply Finset.sum_congr rfl
        intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        simp [ht]
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_filter, mem_univ, true_and] at ht; exact mem_range.mpr ht
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn; exact ⟨⟨n, by have := mem_range.mp hn; omega⟩, by simp [mem_range.mp hn], rfl⟩
      · intro _ _; rfl
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (univ.filter fun t : Fin m => ¬ t.val < m - k).card = k := by
        have hbij : (univ.filter fun t : Fin m => ¬ t.val < m - k).card =
            (Finset.Ico (m - k) m).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht
            simp only [mem_filter, mem_univ, true_and, not_lt] at ht
            exact mem_Ico.mpr ⟨ht, t.isLt⟩
          · intro a _ b _ hab; exact Fin.ext hab
          · intro n hn
            simp only [mem_Ico] at hn
            exact ⟨⟨n, hn.2⟩, by simp; omega, rfl⟩
        rw [hbij, Nat.card_Ico]
        omega
      rw [hcard]
  rw [h1]
  have h2 : (∑ t ∈ Finset.range (m - k),
      ∑ s ∈ Finset.range (t + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ)) =
      ∑ s ∈ Finset.range (m - k), (((m - k - s : ℕ) : ℝ) / ((m - s : ℕ) : ℝ)) := by
    have hinner : ∀ t ∈ Finset.range (m - k),
        ∑ s ∈ Finset.range (t + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ) =
        ∑ s ∈ Finset.range (m - k), if s ≤ t then (1 : ℝ) / ((m - s : ℕ) : ℝ) else 0 := by
      intro t ht
      rw [← Finset.sum_filter]
      have hflt : (Finset.range (m - k)).filter (fun s => s ≤ t) = Finset.range (t + 1) := by
        ext s
        simp only [mem_filter, mem_range]
        have := mem_range.mp ht
        omega
      rw [hflt]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : ((Finset.range (m - k)).filter fun t => s ≤ t).card = m - k - s := by
      have hEq : (Finset.range (m - k)).filter (fun t => s ≤ t) = Finset.Ico s (m - k) := by
        ext t
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [hEq, Nat.card_Ico]
    rw [hflt]
    ring
  rw [h2]
  have h3 : (∑ s ∈ Finset.range (m - k), (((m - k - s : ℕ) : ℝ) / ((m - s : ℕ) : ℝ))) =
      ∑ j ∈ Finset.Icc (k + 1) m, (((j - k : ℕ) : ℝ) / (j : ℝ)) := by
    refine Finset.sum_bij (fun s _ => m - s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_range] at hs; simp only [mem_Icc]; omega
    · intro a ha b hb hab; simp only [mem_range] at ha hb; omega
    · intro j hj
      simp only [mem_Icc] at hj
      exact ⟨m - j, mem_range.mpr (by omega), by omega⟩
    · intro s hs
      simp only [mem_range] at hs
      have heq : m - k - s = m - s - k := by omega
      rw [heq]
  rw [h3]
  have h4 : (∑ j ∈ Finset.Icc (k + 1) m, (((j - k : ℕ) : ℝ) / (j : ℝ))) =
      ((m - k : ℕ) : ℝ) - (k : ℝ) * ∑ j ∈ Finset.Icc (k + 1) m, (1 : ℝ) / (j : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc (k + 1) m,
        (((j - k : ℕ) : ℝ) / (j : ℝ)) = 1 - (k : ℝ) * ((1 : ℝ) / (j : ℝ)) := by
      intro j hj
      simp only [mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj_sub : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [hj_sub]
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum, Nat.card_Icc]
    have hcard : m + 1 - (k + 1) = m - k := by omega
    rw [hcard, nsmul_eq_mul, mul_one]
  rw [h4]
  have hm_sub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [hm_sub]
  ring

private lemma harmonic_ge_log (m k : ℕ) (hk : k ≤ m) :
    Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Icc (k + 1) m, (1 : ℝ) / (j : ℝ) := by
  have hstep : ∀ j : ℕ, 1 ≤ j →
      Real.log (((j + 1 : ℕ) : ℝ)) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hdiv : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + (1 : ℝ) / (j : ℝ) := by
      push_cast
      field_simp
    rw [← Real.log_div (by positivity) (ne_of_gt hj_pos), hdiv]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (1 : ℝ) / (j : ℝ))
    linarith
  have htele :
      ∑ j ∈ Finset.Icc (k + 1) m, (Real.log (((j + 1 : ℕ) : ℝ)) - Real.log (j : ℝ)) =
      Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)) := by
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp
    | succ m' ih =>
      by_cases hkm : k ≤ m'
      · have hIcc : Finset.Icc (k + 1) (m' + 1) = insert (m' + 1) (Finset.Icc (k + 1) m') := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hkm]
        ring
      · have hkeq : k = m' + 1 := by omega
        subst hkeq
        simp
  rw [Real.log_div (by positivity) (by positivity), ← htele]
  apply Finset.sum_le_sum
  intro j hj
  simp only [mem_Icc] at hj
  exact hstep j (by omega)

private lemma det_avg_gain_bound {m : ℕ}
    (D : List (Fin m → NNReal) → Fin (m + 1)) (k : ℕ) (hk : k ≤ m) :
    (∑ π : Equiv.Perm (Fin m),
      ((gain (triInst m π) (fun t => D ((triInst m π).take (t.val + 1))) : NNReal) : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ((m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a : ℕ → ℝ := fun t => (∑ π : Equiv.Perm (Fin m), ((matchedBefore D π t).card : ℝ)) / N
  let ap : Fin m → ℝ := fun t => (∑ π : Equiv.Perm (Fin m), ((matchedAfter D π t).card : ℝ)) / N
  let g : Fin m → ℝ := fun t =>
    (∑ π : Equiv.Perm (Fin m), if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0) / N
  have ha0 : a 0 = 0 := by simp [a, matchedBefore_zero]
  have hap_le1 : ∀ t : Fin m, ap t ≤ a t.val + 1 := by
    intro t
    dsimp only [ap, a]
    have hsum : (∑ π : Equiv.Perm (Fin m), ((matchedAfter D π t).card : ℝ)) ≤
        (∑ π : Equiv.Perm (Fin m), ((matchedBefore D π t.val).card : ℝ)) + N := by
      have hstep : ∀ π : Equiv.Perm (Fin m),
          ((matchedAfter D π t).card : ℝ) ≤ ((matchedBefore D π t.val).card : ℝ) + 1 := by
        intro π
        exact_mod_cast matchedAfter_card_le_succ D π t
      calc ∑ π, ((matchedAfter D π t).card : ℝ)
          ≤ ∑ π, (((matchedBefore D π t.val).card : ℝ) + 1) :=
            Finset.sum_le_sum fun π _ => hstep π
        _ = (∑ π, ((matchedBefore D π t.val).card : ℝ)) + N := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hN_pos)
    rw [add_div, div_self (ne_of_gt hN_pos)] at hdiv
    exact hdiv
  have hap_le2 : ∀ t : Fin m, ap t ≤ ((m - t.val : ℕ) : ℝ) := by
    intro t
    dsimp only [ap]
    have hsum : (∑ π : Equiv.Perm (Fin m), ((matchedAfter D π t).card : ℝ)) ≤
        N * ((m - t.val : ℕ) : ℝ) := by
      calc ∑ π, ((matchedAfter D π t).card : ℝ)
          ≤ ∑ _π : Equiv.Perm (Fin m), ((m - t.val : ℕ) : ℝ) :=
            Finset.sum_le_sum fun π _ => by exact_mod_cast matchedAfter_card_le_rem D π t
        _ = N * ((m - t.val : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_iff₀ hN_pos]
    linarith
  have hg_eq : ∀ t : Fin m, ((m - t.val : ℕ) : ℝ) * g t = ap t := by
    intro t
    dsimp only [g, ap]
    rw [← mul_div_assoc, sum_dropped_eq_avg]
  have ha_step : ∀ t : Fin m, a (t.val + 1) + g t = ap t := by
    intro t
    dsimp only [a, g, ap]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact matchedAfter_card_split D π t
  have hg_le_one : ∀ t : Fin m, g t ≤ 1 := by
    intro t
    have hrem : (0 : ℝ) < ((m - t.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - t.val)
    have h1 := hg_eq t
    have h2 := hap_le2 t
    nlinarith
  have ha_ratio_le : ∀ t : ℕ, t < m →
      a t / ((m - t : ℕ) : ℝ) ≤ ∑ s ∈ Finset.range t, (1 : ℝ) / ((m - s : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [ha0, zero_div]
      simp
    | succ t' ih =>
      intro hlt
      have ht' : t' < m := by omega
      let tf : Fin m := ⟨t', ht'⟩
      have hrem1 : (0 : ℝ) < ((m - t' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - t')
      have hrem2 : (0 : ℝ) < ((m - (t' + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - (t' + 1))
      have hrem_eq : ((m - t' : ℕ) : ℝ) - 1 = ((m - (t' + 1) : ℕ) : ℝ) := by
        have : m - t' = m - (t' + 1) + 1 := by omega
        rw [this]; push_cast; ring
      have hstep_eq : a (t' + 1) / ((m - (t' + 1) : ℕ) : ℝ) = g tf := by
        have h1 : ((m - t' : ℕ) : ℝ) * g tf = ap tf := hg_eq tf
        have h2 : a (t' + 1) + g tf = ap tf := ha_step tf
        have h3 : a (t' + 1) = ((m - (t' + 1) : ℕ) : ℝ) * g tf := by
          rw [← hrem_eq, sub_mul, one_mul, h1]
          linarith
        rw [h3, mul_div_cancel_left₀ _ (ne_of_gt hrem2)]
      have hg_le : g tf ≤ a t' / ((m - t' : ℕ) : ℝ) + (1 : ℝ) / ((m - t' : ℕ) : ℝ) := by
        have h1 := hg_eq tf
        have h2 := hap_le1 tf
        rw [← add_div, le_div_iff₀ hrem1]
        change g tf * ((m - tf.val : ℕ) : ℝ) ≤ _
        linarith
      rw [hstep_eq, Finset.sum_range_succ]
      linarith [ih ht']
  have hg_le_harm : ∀ t : Fin m,
      g t ≤ ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ) := by
    intro t
    have hrem : (0 : ℝ) < ((m - t.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - t.val)
    have h1 := hg_eq t
    have h2 := hap_le1 t
    have h3 : g t ≤ a t.val / ((m - t.val : ℕ) : ℝ) + (1 : ℝ) / ((m - t.val : ℕ) : ℝ) := by
      rw [← add_div, le_div_iff₀ hrem]
      linarith
    rw [Finset.sum_range_succ]
    linarith [ha_ratio_le t.val t.isLt]
  have hsum_g : ∑ t : Fin m, g t ≤
      (m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    calc ∑ t : Fin m, g t
        ≤ ∑ t : Fin m, if t.val < m - k then
            ∑ s ∈ Finset.range (t.val + 1), (1 : ℝ) / ((m - s : ℕ) : ℝ) else (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs
          · exact hg_le_harm t
          · exact hg_le_one t
      _ = (m : ℝ) - (k : ℝ) * ∑ j ∈ Finset.Icc (k + 1) m, (1 : ℝ) / (j : ℝ) :=
          harmonic_double_sum m k hk
      _ ≤ (m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hlog := harmonic_ge_log m k hk
          nlinarith
  have hgain_sum :
      (∑ π : Equiv.Perm (Fin m),
        ((gain (triInst m π) (fun t => D ((triInst m π).take (t.val + 1))) : NNReal) : ℝ)) =
      N * ∑ t : Fin m, g t := by
    have h1 : (∑ π : Equiv.Perm (Fin m),
        ((gain (triInst m π) (fun t => D ((triInst m π).take (t.val + 1))) : NNReal) : ℝ)) =
        ∑ π : Equiv.Perm (Fin m), ∑ t : Fin m,
          if π.symm t ∈ matchedAfter D π t then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro π _
      exact gain_triInst_eq D π
    rw [h1, Finset.sum_comm]
    dsimp only [g]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_div_cancel₀ _ (ne_of_gt hN_pos)]
  rw [hgain_sum]
  exact mul_le_mul_of_nonneg_left hsum_g (le_of_lt hN_pos)

private lemma aemeasurable_gain {m : ℕ} (A : Algorithm m) (hmeas : A.Measurable)
    (σ : List (Fin m → NNReal)) :
    Measurable fun ω : ℝ => (gain σ (decision A ω σ) : ENNReal) := by
  let decVec : ℝ → (Fin σ.length → Fin (m + 1)) := fun ω t => decision A ω σ t
  have hdec_meas : Measurable decVec := by
    apply Measurable.of_eval
    intro t
    apply measurable_to_countable'
    intro j
    exact hmeas (σ.take (t.val + 1)) j
  have hfin_meas : Measurable (fun c : Fin σ.length → Fin (m + 1) => (gain σ c : ENNReal)) :=
    measurable_of_finite _
  exact hfin_meas.comp hdec_meas

theorem BR.solution : Boundless.Problems.Zip.EdgeWeightedOnlineMatching.Upper := by
  intro c hc hach
  rcases hach with ⟨A, hA⟩
  have hδ : 0 < c - (1 - Real.exp (-1)) := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  let k : ℕ := Nat.ceil ((Real.exp 1 + 1) / (Real.exp 1 * (c - (1 - Real.exp (-1))))) + 2
  let m : ℕ := Nat.ceil (((k + 1 : ℕ) : ℝ) * Real.exp 1)
  have hk_pos : 0 < k := by omega
  have hm_ge : (((k + 1 : ℕ) : ℝ) * Real.exp 1) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < ((k + 1 : ℕ) : ℝ) * Real.exp 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkm : k ≤ m := by
    have hk_le_r : (k : ℝ) ≤ (m : ℝ) := by
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ((k + 1 : ℕ) : ℝ) * 1 ≤ ((k + 1 : ℕ) : ℝ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hge1 (by positivity)
      linarith
    exact_mod_cast hk_le_r
  have hm_pos : 0 < m := by omega
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log he_pos
    rw [le_div_iff₀ (by positivity)]
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hratio_lt : (m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) <
      c * (m : ℝ) := by
    have hstep1 : (m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
        (m : ℝ) - (k : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hk_big : (Real.exp 1 + 1) / (Real.exp 1 * (c - (1 - Real.exp (-1)))) < (k : ℝ) := by
      have hc1 : (Real.exp 1 + 1) / (Real.exp 1 * (c - (1 - Real.exp (-1)))) ≤
          (Nat.ceil ((Real.exp 1 + 1) / (Real.exp 1 * (c - (1 - Real.exp (-1))))) : ℝ) :=
        Nat.le_ceil _
      have hc2 :
          ((Nat.ceil ((Real.exp 1 + 1) / (Real.exp 1 * (c - (1 - Real.exp (-1))))) : ℕ) : ℝ) +
          2 = (k : ℝ) := by
        dsimp [k]; push_cast; rfl
      linarith
    have hprod : Real.exp 1 + 1 < (k : ℝ) * (Real.exp 1 * (c - (1 - Real.exp (-1)))) := by
      exact (div_lt_iff₀ (by positivity)).mp hk_big
    have hm_bound : (m : ℝ) < (k : ℝ) * Real.exp 1 + Real.exp 1 + 1 := by
      push_cast at hm_lt
      linarith
    have hmul_inv : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [he_inv, mul_inv_cancel₀ (ne_of_gt he_pos)]
    have hstrict : (m : ℝ) - (k : ℝ) < c * (m : ℝ) := by
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have h1 : (1 - c) * (m : ℝ) < (k : ℝ) := by
        have h1c_le : 1 - c < Real.exp (-1) := by linarith
        by_cases h1c : 0 ≤ 1 - c
        · by_cases h0 : 1 - c = 0
          · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
            rw [h0, zero_mul]
            exact hkR
          · have hpos1c : 0 < 1 - c := lt_of_le_of_ne h1c (Ne.symm h0)
            have h1m : (1 - c) * (m : ℝ) < (1 - c) * ((k : ℝ) * Real.exp 1 + Real.exp 1 + 1) :=
              mul_lt_mul_of_pos_left hm_bound hpos1c
            have h2m : (1 - c) * ((k : ℝ) * Real.exp 1 + Real.exp 1 + 1) ≤ (k : ℝ) := by
              have h3 : (Real.exp (-1) - (1 - c)) * ((k : ℝ) * Real.exp 1) =
                  (k : ℝ) * (Real.exp 1 * (c - (1 - Real.exp (-1)))) := by ring
              have h4 : (1 - c) * (Real.exp 1 + 1) ≤ Real.exp (-1) * (Real.exp 1 + 1) := by
                nlinarith
              have h5 : Real.exp (-1) * (Real.exp 1 + 1) = 1 + Real.exp (-1) := by
                rw [mul_add, mul_one, mul_comm, hmul_inv]
              have h6 : Real.exp (-1) ≤ 1 := by
                rw [he_inv]
                exact inv_le_one_of_one_le₀ hge1
              have h7 : (1 - c) * ((k : ℝ) * Real.exp 1) =
                  (k : ℝ) - (k : ℝ) * (Real.exp 1 * (c - (1 - Real.exp (-1)))) := by
                have : Real.exp (-1) * ((k : ℝ) * Real.exp 1) = (k : ℝ) := by
                  calc Real.exp (-1) * ((k : ℝ) * Real.exp 1)
                      = (k : ℝ) * (Real.exp 1 * Real.exp (-1)) := by ring
                    _ = (k : ℝ) := by rw [hmul_inv, mul_one]
                linarith
              nlinarith
            linarith
        · push Not at h1c
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
      linarith
    linarith
  rcases hA m with ⟨hmeas, hgain_lb⟩
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lb : ENNReal.ofReal (N * (c * (m : ℝ))) ≤
      ∑ π : Equiv.Perm (Fin m), expectedGain (A m) (triInst m π) := by
    have hcm_nn : 0 ≤ c * (m : ℝ) := by
      have hc_pos : 0 < c := by
        have : Real.exp (-1) ≤ 1 := by rw [he_inv]; exact inv_le_one_of_one_le₀ hge1
        linarith
      positivity
    calc ENNReal.ofReal (N * (c * (m : ℝ)))
        = ∑ _π : Equiv.Perm (Fin m), ENNReal.ofReal (c * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ π : Equiv.Perm (Fin m), expectedGain (A m) (triInst m π) := by
          apply Finset.sum_le_sum
          intro π _
          have hlb := hgain_lb (triInst m π) (optMatch m π) (optMatch_isMatching m π)
          rw [matchWeight_optMatch] at hlb
          simpa using hlb
  have hsum_eq_int :
      (∑ π : Equiv.Perm (Fin m), expectedGain (A m) (triInst m π)) =
      ∫⁻ ω in Set.Icc (0 : ℝ) 1,
        ∑ π : Equiv.Perm (Fin m),
          (gain (triInst m π) (decision (A m) ω (triInst m π)) : ENNReal) := by
    unfold expectedGain
    rw [← lintegral_finsetSum]
    intro π _
    exact aemeasurable_gain (A m) hmeas (triInst m π)
  let ub : ℝ := N * ((m : ℝ) - (k : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
  have hub_pt : ∀ ω : ℝ,
      (∑ π : Equiv.Perm (Fin m),
        (gain (triInst m π) (decision (A m) ω (triInst m π)) : ENNReal)) ≤
      ENNReal.ofReal ub := by
    intro ω
    have hsum_nn :
        (∑ π : Equiv.Perm (Fin m),
          (gain (triInst m π) (decision (A m) ω (triInst m π)) : ENNReal)) =
        ENNReal.ofReal
          (∑ π : Equiv.Perm (Fin m),
            ((gain (triInst m π) (decision (A m) ω (triInst m π)) : NNReal) : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.coe_nonneg _)]
      apply Finset.sum_congr rfl
      intro π _
      rw [ENNReal.ofReal_coe_nnreal]
    rw [hsum_nn]
    apply ENNReal.ofReal_le_ofReal
    exact det_avg_gain_bound (A m ω) k hkm
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hsum_ub :
      (∑ π : Equiv.Perm (Fin m), expectedGain (A m) (triInst m π)) ≤ ENNReal.ofReal ub := by
    rw [hsum_eq_int]
    calc ∫⁻ ω in Set.Icc (0 : ℝ) 1,
          ∑ π : Equiv.Perm (Fin m),
            (gain (triInst m π) (decision (A m) ω (triInst m π)) : ENNReal)
        ≤ ∫⁻ _ω in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ub :=
          lintegral_mono hub_pt
      _ = ENNReal.ofReal ub * volume (Set.Icc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal ub := by rw [hvol, mul_one]
  have hcontr : ENNReal.ofReal (N * (c * (m : ℝ))) ≤ ENNReal.ofReal ub := hsum_lb.trans hsum_ub
  have hlt_real : ub < N * (c * (m : ℝ)) := mul_lt_mul_of_pos_left hratio_lt hN_pos
  have hub_nn : 0 ≤ ub := by
    have h0 : (0 : ℝ) ≤ ∑ π : Equiv.Perm (Fin m),
        ((gain (triInst m π) (fun t => A m 0 ((triInst m π).take (t.val + 1))) : NNReal) : ℝ) :=
      Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    exact h0.trans (det_avg_gain_bound (A m 0) k hkm)
  have hle_real : N * (c * (m : ℝ)) ≤ ub :=
    (ENNReal.ofReal_le_ofReal_iff hub_nn).mp hcontr
  linarith

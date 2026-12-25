import Boundless.Problems.Zip.BlockSensitivityVsSensitivity
import Mathlib.Tactic.Ring

open Finset
open Boundless.Problems.Zip
open Boundless.Problems.Zip.BlockSensitivityVsSensitivity

private def rubIdx (m : ℕ) (b p : Fin (2 * m)) : Fin (2 * m * (2 * m)) :=
  ⟨b.val * (2 * m) + p.val, by
    have hb : b.val + 1 ≤ 2 * m := b.isLt
    have hp : p.val < 2 * m := p.isLt
    calc b.val * (2 * m) + p.val < b.val * (2 * m) + (2 * m) := Nat.add_lt_add_left hp _
      _ = (b.val + 1) * (2 * m) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 * m * (2 * m) := Nat.mul_le_mul_right _ hb⟩

private def rubBlk (m : ℕ) (i : Fin (2 * m * (2 * m))) : Fin (2 * m) :=
  ⟨i.val / (2 * m), Nat.div_lt_of_lt_mul i.isLt⟩

private def rubPos (m : ℕ) (hm : 0 < m) (i : Fin (2 * m * (2 * m))) : Fin (2 * m) :=
  ⟨i.val % (2 * m), Nat.mod_lt _ (by omega)⟩

private lemma rubIdx_blk (m : ℕ) (hm : 0 < m) (b p : Fin (2 * m)) :
    rubBlk m (rubIdx m b p) = b := by
  apply Fin.ext
  change (b.val * (2 * m) + p.val) / (2 * m) = b.val
  rw [Nat.mul_comm b.val (2 * m), Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.isLt, Nat.add_zero]

private lemma rubIdx_pos (m : ℕ) (hm : 0 < m) (b p : Fin (2 * m)) :
    rubPos m hm (rubIdx m b p) = p := by
  apply Fin.ext
  change (b.val * (2 * m) + p.val) % (2 * m) = p.val
  rw [Nat.mul_comm b.val (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]

private lemma rubIdx_blk_pos (m : ℕ) (hm : 0 < m) (i : Fin (2 * m * (2 * m))) :
    rubIdx m (rubBlk m i) (rubPos m hm i) = i := by
  apply Fin.ext
  change (i.val / (2 * m)) * (2 * m) + i.val % (2 * m) = i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i.val (2 * m)

private lemma rubIdx_inj (m : ℕ) (hm : 0 < m) {b1 p1 b2 p2 : Fin (2 * m)}
    (h : rubIdx m b1 p1 = rubIdx m b2 p2) : b1 = b2 ∧ p1 = p2 := by
  have hb := congrArg (rubBlk m) h
  have hp := congrArg (rubPos m hm) h
  rw [rubIdx_blk m hm, rubIdx_blk m hm] at hb
  rw [rubIdx_pos, rubIdx_pos] at hp
  exact ⟨hb, hp⟩

private def inPair (t : Fin m) (p : Fin (2 * m)) : Bool :=
  decide (p.val = 2 * t.val ∨ p.val = 2 * t.val + 1)

private def blockWins (m : ℕ) (x : Fin (2 * m * (2 * m)) → Bool) (b : Fin (2 * m)) : Bool :=
  decide (∃ t : Fin m, ∀ p : Fin (2 * m), x (rubIdx m b p) = inPair t p)

private def rubF (m : ℕ) (x : Fin (2 * m * (2 * m)) → Bool) : Bool :=
  decide (∃ b : Fin (2 * m), blockWins m x b = true)

private lemma blockWins_iff (m : ℕ) (x : Fin (2 * m * (2 * m)) → Bool) (b : Fin (2 * m)) :
    blockWins m x b = true ↔ ∃ t : Fin m, ∀ p : Fin (2 * m), x (rubIdx m b p) = inPair t p := by
  unfold blockWins
  simp

private lemma rubF_iff (m : ℕ) (x : Fin (2 * m * (2 * m)) → Bool) :
    rubF m x = true ↔ ∃ b : Fin (2 * m), blockWins m x b = true := by
  unfold rubF
  simp

private lemma flip_singleton_ne {n : ℕ} (x : Fin n → Bool) (i j : Fin n) (h : j ≠ i) :
    BlockSensitivityVsSensitivity.flip x {i} j = x j := by
  unfold BlockSensitivityVsSensitivity.flip
  simp [h]

private lemma flip_singleton_eq {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    BlockSensitivityVsSensitivity.flip x {i} i = !(x i) := by
  unfold BlockSensitivityVsSensitivity.flip
  simp

private lemma blockWins_flip_other (m : ℕ) (hm : 0 < m) (x : Fin (2 * m * (2 * m)) → Bool)
    (i : Fin (2 * m * (2 * m))) (b : Fin (2 * m)) (hne : rubBlk m i ≠ b) :
    blockWins m (BlockSensitivityVsSensitivity.flip x {i}) b = blockWins m x b := by
  apply Bool.eq_iff_iff.mpr
  rw [blockWins_iff, blockWins_iff]
  have hagree : ∀ p : Fin (2 * m),
      BlockSensitivityVsSensitivity.flip x {i} (rubIdx m b p) = x (rubIdx m b p) := by
    intro p
    apply flip_singleton_ne
    intro heq
    apply hne
    rw [← heq, rubIdx_blk m hm]
  simp only [hagree]

private lemma inPair_pair_true {m : ℕ} (t : Fin m) :
    inPair t ⟨2 * t.val, by omega⟩ = true ∧ inPair t ⟨2 * t.val + 1, by omega⟩ = true := by
  unfold inPair
  simp

private lemma inPair_other_false {m : ℕ} {t1 t2 : Fin m} (hne : t1 ≠ t2) :
    inPair t1 ⟨2 * t2.val, by omega⟩ = false ∧
    inPair t1 ⟨2 * t2.val + 1, by omega⟩ = false := by
  have hval : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
  unfold inPair
  constructor <;> simp <;> omega

private lemma blockWins_true_flip_same (m : ℕ) (hm : 0 < m) (x : Fin (2 * m * (2 * m)) → Bool)
    (i : Fin (2 * m * (2 * m))) (b : Fin (2 * m)) (hb : rubBlk m i = b)
    (hw : blockWins m x b = true) :
    blockWins m (BlockSensitivityVsSensitivity.flip x {i}) b = false := by
  cases h : blockWins m (BlockSensitivityVsSensitivity.flip x {i}) b
  · rfl
  · exfalso
    rw [blockWins_iff] at hw h
    rcases hw with ⟨t1, ht1⟩
    rcases h with ⟨t2, ht2⟩
    have hi_eq : rubIdx m b (rubPos m hm i) = i := by
      rw [← hb]
      exact rubIdx_blk_pos m hm i
    by_cases ht : t1 = t2
    · subst ht
      have h1 := ht1 (rubPos m hm i)
      have h2 := ht2 (rubPos m hm i)
      rw [hi_eq, flip_singleton_eq] at h2
      rw [hi_eq] at h1
      rw [h1] at h2
      cases inPair t1 (rubPos m hm i) <;> simp at h2
    · let q0 : Fin (2 * m) := ⟨2 * t2.val, by omega⟩
      let q1 : Fin (2 * m) := ⟨2 * t2.val + 1, by omega⟩
      have hqne : q0 ≠ q1 := by
        intro hq
        have := congrArg Fin.val hq
        simp [q0, q1] at this
      have hpick : ∃ q : Fin (2 * m), (q = q0 ∨ q = q1) ∧ rubIdx m b q ≠ i := by
        by_cases h0 : rubIdx m b q0 = i
        · refine ⟨q1, Or.inr rfl, ?_⟩
          intro h1
          have := (rubIdx_inj m hm (h0.trans h1.symm)).2
          exact hqne this
        · exact ⟨q0, Or.inl rfl, h0⟩
      rcases hpick with ⟨q, hq, hq_ne⟩
      have hx1 := ht1 q
      have hx2 := ht2 q
      rw [flip_singleton_ne x i (rubIdx m b q) hq_ne, hx1] at hx2
      have hf := inPair_other_false ht
      have ht2_true := inPair_pair_true t2
      rcases hq with rfl | rfl
      · rw [hf.1, ht2_true.1] at hx2
        exact Bool.false_ne_true hx2
      · rw [hf.2, ht2_true.2] at hx2
        exact Bool.false_ne_true hx2

private lemma blockWins_false_unique_flip (m : ℕ) (hm : 0 < m)
    (x : Fin (2 * m * (2 * m)) → Bool) (b : Fin (2 * m))
    (i j : Fin (2 * m * (2 * m))) (hi : rubBlk m i = b) (hj : rubBlk m j = b)
    (hwi : blockWins m (BlockSensitivityVsSensitivity.flip x {i}) b = true)
    (hwj : blockWins m (BlockSensitivityVsSensitivity.flip x {j}) b = true) :
    i = j := by
  have _ := hj
  by_contra hne
  rw [blockWins_iff] at hwi hwj
  rcases hwi with ⟨t1, ht1⟩
  rcases hwj with ⟨t2, ht2⟩
  have hi_eq : rubIdx m b (rubPos m hm i) = i := by
    rw [← hi]
    exact rubIdx_blk_pos m hm i
  by_cases ht : t1 = t2
  · subst ht
    have h1 := ht1 (rubPos m hm i)
    have h2 := ht2 (rubPos m hm i)
    rw [hi_eq, flip_singleton_eq] at h1
    rw [hi_eq, flip_singleton_ne x j i hne] at h2
    rw [h2] at h1
    cases inPair t1 (rubPos m hm i) <;> simp at h1
  · let p0 : Fin (2 * m) := ⟨2 * t1.val, by omega⟩
    let p1 : Fin (2 * m) := ⟨2 * t1.val + 1, by omega⟩
    let q0 : Fin (2 * m) := ⟨2 * t2.val, by omega⟩
    let q1 : Fin (2 * m) := ⟨2 * t2.val + 1, by omega⟩
    have htval : t1.val ≠ t2.val := fun h => ht (Fin.ext h)
    have hdiff : ∀ q : Fin (2 * m),
        (q = p0 ∨ q = p1 ∨ q = q0 ∨ q = q1) →
        rubIdx m b q = i ∨ rubIdx m b q = j := by
      intro q hq
      by_contra hboth
      push Not at hboth
      have h1 := ht1 q
      have h2 := ht2 q
      rw [flip_singleton_ne x i (rubIdx m b q) hboth.1] at h1
      rw [flip_singleton_ne x j (rubIdx m b q) hboth.2] at h2
      have heq : inPair t1 q = inPair t2 q := h1.symm.trans h2
      have h1t := inPair_pair_true t1
      have h2t := inPair_pair_true t2
      have h12 := inPair_other_false ht
      have h21 := inPair_other_false (Ne.symm ht)
      rcases hq with rfl | rfl | rfl | rfl
      · rw [h1t.1, h21.1] at heq
        exact Bool.false_ne_true heq.symm
      · rw [h1t.2, h21.2] at heq
        exact Bool.false_ne_true heq.symm
      · rw [h12.1, h2t.1] at heq
        exact Bool.false_ne_true heq
      · rw [h12.2, h2t.2] at heq
        exact Bool.false_ne_true heq
    have hd0 := hdiff p0 (Or.inl rfl)
    have hd1 := hdiff p1 (Or.inr (Or.inl rfl))
    have hd2 := hdiff q0 (Or.inr (Or.inr (Or.inl rfl)))
    rcases hd0 with h0i | h0j <;> rcases hd1 with h1i | h1j <;> rcases hd2 with h2i | h2j
    · have := congrArg Fin.val (rubIdx_inj m hm (h0i.trans h1i.symm)).2
      simp [p0, p1] at this
    · have := congrArg Fin.val (rubIdx_inj m hm (h0i.trans h1i.symm)).2
      simp [p0, p1] at this
    · have := congrArg Fin.val (rubIdx_inj m hm (h0i.trans h2i.symm)).2
      simp [p0, q0] at this
      omega
    · have := congrArg Fin.val (rubIdx_inj m hm (h1j.trans h2j.symm)).2
      simp [p1, q0] at this
      omega
    · have := congrArg Fin.val (rubIdx_inj m hm (h1i.trans h2i.symm)).2
      simp [p1, q0] at this
      omega
    · have := congrArg Fin.val (rubIdx_inj m hm (h0j.trans h2j.symm)).2
      simp [p0, q0] at this
      omega
    · have := congrArg Fin.val (rubIdx_inj m hm (h0j.trans h1j.symm)).2
      simp [p0, p1] at this
    · have := congrArg Fin.val (rubIdx_inj m hm (h0j.trans h1j.symm)).2
      simp [p0, p1] at this

private lemma sensAt_rubF_le (m : ℕ) (hm : 0 < m) (x : Fin (2 * m * (2 * m)) → Bool) :
    sensAt (rubF m) x ≤ 2 * m := by
  unfold sensAt
  cases hfx : rubF m x
  · have hall : ∀ b : Fin (2 * m), blockWins m x b = false := by
      intro b
      cases hb : blockWins m x b
      · rfl
      · exfalso
        have : rubF m x = true := (rubF_iff m x).mpr ⟨b, hb⟩
        rw [hfx] at this
        exact Bool.false_ne_true this
    have hinj : Set.InjOn (rubBlk m)
        ↑(univ.filter fun i => rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ false) := by
      intro i hi j hj hblk
      simp only [mem_coe, mem_filter, mem_univ, true_and, ne_eq,
        Bool.not_eq_false] at hi hj
      rw [rubF_iff] at hi hj
      rcases hi with ⟨bi, hbi⟩
      rcases hj with ⟨bj, hbj⟩
      have hbi_eq : rubBlk m i = bi := by
        by_contra hne
        rw [blockWins_flip_other m hm x i bi hne, hall bi] at hbi
        exact Bool.false_ne_true hbi
      have hbj_eq : rubBlk m j = bj := by
        by_contra hne
        rw [blockWins_flip_other m hm x j bj hne, hall bj] at hbj
        exact Bool.false_ne_true hbj
      subst hbi_eq
      rw [← hblk] at hbj_eq
      subst hbj_eq
      exact blockWins_false_unique_flip m hm x (rubBlk m i) i j rfl hblk.symm hbi hbj
    calc (univ.filter fun i => rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ false).card
        = ((univ.filter fun i =>
            rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ false).image (rubBlk m)).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (univ : Finset (Fin (2 * m))).card := card_le_card (subset_univ _)
      _ = 2 * m := by simp
  · rw [rubF_iff] at hfx
    rcases hfx with ⟨b0, hb0⟩
    by_cases htwo : ∃ b1 : Fin (2 * m), b1 ≠ b0 ∧ blockWins m x b1 = true
    · rcases htwo with ⟨b1, hne, hb1⟩
      have hzero : (univ.filter fun i =>
          rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ true) = ∅ := by
        rw [filter_eq_empty_iff]
        intro i _
        push Not
        rw [rubF_iff]
        by_cases hib : rubBlk m i = b0
        · refine ⟨b1, ?_⟩
          rw [blockWins_flip_other m hm x i b1 (by rw [hib]; exact hne.symm)]
          exact hb1
        · refine ⟨b0, ?_⟩
          rw [blockWins_flip_other m hm x i b0 hib]
          exact hb0
      rw [hzero]
      simp
    · push Not at htwo
      have hsub : ∀ i ∈ (univ.filter fun i =>
          rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ true),
          rubBlk m i = b0 := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hne
        apply hi
        rw [rubF_iff]
        refine ⟨b0, ?_⟩
        rw [blockWins_flip_other m hm x i b0 hne]
        exact hb0
      have hinj : Set.InjOn (rubPos m hm)
          ↑(univ.filter fun i => rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ true) := by
        intro i hi j hj hpos
        simp only [mem_coe] at hi hj
        have hbi := hsub i hi
        have hbj := hsub j hj
        calc i = rubIdx m (rubBlk m i) (rubPos m hm i) := (rubIdx_blk_pos m hm i).symm
          _ = rubIdx m (rubBlk m j) (rubPos m hm j) := by rw [hbi, hbj, hpos]
          _ = j := rubIdx_blk_pos m hm j
      calc (univ.filter fun i => rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ true).card
          = ((univ.filter fun i =>
              rubF m (BlockSensitivityVsSensitivity.flip x {i}) ≠ true).image (rubPos m hm)).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (univ : Finset (Fin (2 * m))).card := card_le_card (subset_univ _)
        _ = 2 * m := by simp

private def rubWitnessX (m : ℕ) (hm : 0 < m) : Fin (2 * m * (2 * m)) → Bool :=
  fun i => decide (rubBlk m i = ⟨0, by omega⟩ ∧
    ((rubPos m hm i).val = 0 ∨ (rubPos m hm i).val = 1))

private lemma rubWitnessX_blockWins (m : ℕ) (hm : 0 < m) (b : Fin (2 * m)) :
    blockWins m (rubWitnessX m hm) b = decide (b = ⟨0, by omega⟩) := by
  by_cases hb : b = ⟨0, by omega⟩
  · subst hb
    simp only [decide_true]
    rw [blockWins_iff]
    refine ⟨⟨0, hm⟩, fun p => ?_⟩
    unfold rubWitnessX inPair
    rw [rubIdx_blk m hm, rubIdx_pos]
    simp
  · simp only [hb, decide_false]
    cases h : blockWins m (rubWitnessX m hm) b
    · rfl
    · exfalso
      rw [blockWins_iff] at h
      rcases h with ⟨t, ht⟩
      have h0 := ht ⟨2 * t.val, by omega⟩
      unfold rubWitnessX inPair at h0
      rw [rubIdx_blk m hm, rubIdx_pos] at h0
      simp [hb] at h0

private lemma sensAt_rubWitnessX (m : ℕ) (hm : 0 < m) :
    sensAt (rubF m) (rubWitnessX m hm) = 2 * m := by
  apply le_antisymm (sensAt_rubF_le m hm _)
  unfold sensAt
  let b0 : Fin (2 * m) := ⟨0, by omega⟩
  have hfx : rubF m (rubWitnessX m hm) = true := by
    rw [rubF_iff]
    exact ⟨b0, by rw [rubWitnessX_blockWins]; simp [b0]⟩
  have hsub : (univ : Finset (Fin (2 * m))).image (rubIdx m b0) ⊆
      univ.filter (fun i =>
        rubF m (BlockSensitivityVsSensitivity.flip (rubWitnessX m hm) {i}) ≠
        rubF m (rubWitnessX m hm)) := by
    intro i hi
    rcases mem_image.mp hi with ⟨p, _, rfl⟩
    simp only [mem_filter, mem_univ, true_and, hfx, ne_eq]
    intro htrue
    rw [rubF_iff] at htrue
    rcases htrue with ⟨b, hb⟩
    by_cases hbb : b = b0
    · subst hbb
      have hfalse := blockWins_true_flip_same m hm (rubWitnessX m hm) (rubIdx m b0 p) b0
        (rubIdx_blk m hm b0 p) (by rw [rubWitnessX_blockWins]; simp [b0])
      rw [hfalse] at hb
      exact Bool.false_ne_true hb
    · rw [blockWins_flip_other m hm _ _ b (by rw [rubIdx_blk m hm]; exact Ne.symm hbb)] at hb
      rw [rubWitnessX_blockWins] at hb
      simp [b0, hbb] at hb
  calc 2 * m = (univ : Finset (Fin (2 * m))).card := by simp
    _ = ((univ : Finset (Fin (2 * m))).image (rubIdx m b0)).card := by
        rw [card_image_of_injective]
        intro p1 p2 heq
        exact (rubIdx_inj m hm heq).2
    _ ≤ (univ.filter fun i =>
          rubF m (BlockSensitivityVsSensitivity.flip (rubWitnessX m hm) {i}) ≠
          rubF m (rubWitnessX m hm)).card :=
        card_le_card hsub

private lemma sens_rubF (m : ℕ) (hm : 0 < m) : sens (rubF m) = 2 * m := by
  unfold sens
  apply le_antisymm
  · exact Finset.sup_le fun x _ => sensAt_rubF_le m hm x
  · calc 2 * m = sensAt (rubF m) (rubWitnessX m hm) := (sensAt_rubWitnessX m hm).symm
      _ ≤ univ.sup (sensAt (rubF m)) := Finset.le_sup (f := sensAt (rubF m)) (mem_univ _)

private lemma blockSensAtLeast_rubF (m : ℕ) (hm : 0 < m) :
    BlockSensAtLeast (rubF m) (2 * m * m) := by
  refine ⟨fun _ => false, fun j =>
    let b : Fin (2 * m) := ⟨j.val / m, Nat.div_lt_of_lt_mul (by
      have := j.isLt
      calc j.val < 2 * m * m := this
        _ = m * (2 * m) := Nat.mul_comm _ _)⟩
    let t : Fin m := ⟨j.val % m, Nat.mod_lt _ hm⟩
    {rubIdx m b ⟨2 * t.val, by omega⟩, rubIdx m b ⟨2 * t.val + 1, by omega⟩}, ?_, ?_⟩
  · intro j
    dsimp only
    constructor
    · exact insert_nonempty _ _
    · have hf0 : rubF m (fun _ => false) = false := by
        cases h : rubF m (fun _ => false)
        · rfl
        · exfalso
          rw [rubF_iff] at h
          rcases h with ⟨b, hb⟩
          rw [blockWins_iff] at hb
          rcases hb with ⟨t, ht⟩
          have h0 := ht ⟨2 * t.val, by omega⟩
          have ht0 := (inPair_pair_true t).1
          rw [ht0] at h0
          exact Bool.false_ne_true h0
      rw [hf0]
      let b : Fin (2 * m) := ⟨j.val / m, Nat.div_lt_of_lt_mul (by
        have := j.isLt
        calc j.val < 2 * m * m := this
          _ = m * (2 * m) := Nat.mul_comm _ _)⟩
      let t : Fin m := ⟨j.val % m, Nat.mod_lt _ hm⟩
      have ht : rubF m (BlockSensitivityVsSensitivity.flip (fun _ => false)
          {rubIdx m b ⟨2 * t.val, by omega⟩, rubIdx m b ⟨2 * t.val + 1, by omega⟩}) = true := by
        rw [rubF_iff]
        refine ⟨b, ?_⟩
        rw [blockWins_iff]
        refine ⟨t, fun p => ?_⟩
        unfold BlockSensitivityVsSensitivity.flip inPair
        simp only [mem_insert, mem_singleton, Bool.not_false]
        by_cases hp : p.val = 2 * t.val ∨ p.val = 2 * t.val + 1
        · have hmem : rubIdx m b p = rubIdx m b ⟨2 * t.val, by omega⟩ ∨
              rubIdx m b p = rubIdx m b ⟨2 * t.val + 1, by omega⟩ := by
            rcases hp with h1 | h2
            · left; congr 1; exact Fin.ext h1
            · right; congr 1; exact Fin.ext h2
          simp only [hp, decide_true, hmem, ite_true]
        · have hnot : ¬ (rubIdx m b p = rubIdx m b ⟨2 * t.val, by omega⟩ ∨
              rubIdx m b p = rubIdx m b ⟨2 * t.val + 1, by omega⟩) := by
            rintro (h1 | h2)
            · apply hp
              left
              exact congrArg Fin.val (rubIdx_inj m hm h1).2
            · apply hp
              right
              exact congrArg Fin.val (rubIdx_inj m hm h2).2
          simp only [hp, decide_false, hnot, ite_false]
      change rubF m (BlockSensitivityVsSensitivity.flip (fun _ => false)
          {rubIdx m b ⟨2 * t.val, by omega⟩, rubIdx m b ⟨2 * t.val + 1, by omega⟩}) ≠ false
      rw [ht]
      exact Bool.false_ne_true.symm
  · intro j1 j2 hne
    dsimp only
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    apply hne
    simp only [mem_insert, mem_singleton] at ha1 ha2
    have hdiv : j1.val / m = j2.val / m := by
      rcases ha1 with rfl | rfl <;> rcases ha2 with h | h <;>
        exact congrArg Fin.val (rubIdx_inj m hm h).1
    have hmod : j1.val % m = j2.val % m := by
      rcases ha1 with rfl | rfl <;> rcases ha2 with h | h <;>
        have hv := congrArg Fin.val (rubIdx_inj m hm h).2 <;>
        dsimp only at hv <;> omega
    apply Fin.ext
    have e1 := Nat.div_add_mod j1.val m
    have e2 := Nat.div_add_mod j2.val m
    rw [← e1, ← e2, hdiv, hmod]

theorem BR.solution : Boundless.Problems.Zip.BlockSensitivityVsSensitivity.Lower := by
  intro N
  let m : ℕ := max N 1
  have hm : 0 < m := by omega
  refine ⟨2 * m * (2 * m), rubF m, 2 * m * m, ?_, blockSensAtLeast_rubF m hm, ?_⟩
  · rw [sens_rubF m hm]
    omega
  · rw [sens_rubF m hm]
    have : (2 * m) ^ 2 = 2 * (2 * m * m) := by ring
    exact le_of_eq this

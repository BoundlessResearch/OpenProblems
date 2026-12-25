import Boundless.Problems.Curated.SortingNetworkSizeSixteen

namespace SortingNetworkSizeSixteenProof

open Boundless.Problems.Curated.SortingNetworkSizeSixteen

private def mkComp (a b : Nat) (ha : a < 16 := by decide) (hb : b < 16 := by decide) :
    Fin 16 × Fin 16 :=
  (⟨a, ha⟩, ⟨b, hb⟩)

private def cube8Lo : List (Fin 16 × Fin 16) :=
  [ mkComp 0 1, mkComp 2 3, mkComp 4 5, mkComp 6 7, mkComp 0 2, mkComp 1 3, mkComp 4 6, mkComp 5 7, mkComp 0 4, mkComp 1 5, mkComp 2 6, mkComp 3 7 ]

private def cube8Hi : List (Fin 16 × Fin 16) :=
  [ mkComp 8 9, mkComp 10 11, mkComp 12 13, mkComp 14 15, mkComp 8 10, mkComp 9 11, mkComp 12 14, mkComp 13 15, mkComp 8 12, mkComp 9 13, mkComp 10 14, mkComp 11 15 ]

private def cross8 : List (Fin 16 × Fin 16) :=
  [ mkComp 0 8, mkComp 1 9, mkComp 2 10, mkComp 3 11, mkComp 4 12, mkComp 5 13, mkComp 6 14, mkComp 7 15 ]

private def stage2 : List (Fin 16 × Fin 16) :=
  [ mkComp 1 2, mkComp 13 14, mkComp 3 12, mkComp 4 8, mkComp 7 11 ]

private def stage3 : List (Fin 16 × Fin 16) :=
  [ mkComp 1 4, mkComp 11 14, mkComp 5 10, mkComp 6 9, mkComp 2 8, mkComp 7 13 ]

private def stage4 : List (Fin 16 × Fin 16) :=
  [ mkComp 5 8, mkComp 7 10, mkComp 3 6, mkComp 9 12 ]

private def stage5 : List (Fin 16 × Fin 16) :=
  [ mkComp 3 5, mkComp 10 12, mkComp 6 8, mkComp 7 9, mkComp 2 4, mkComp 11 13 ]

private def stage6 : List (Fin 16 × Fin 16) :=
  [ mkComp 7 8, mkComp 5 6, mkComp 9 10 ]

private def stage7 : List (Fin 16 × Fin 16) :=
  [ mkComp 6 7, mkComp 8 9, mkComp 3 4, mkComp 11 12 ]

private def net60 : List (Fin 16 × Fin 16) :=
  cube8Lo ++ cube8Hi ++ cross8 ++ stage2 ++ stage3 ++ stage4 ++ stage5 ++ stage6 ++ stage7

private theorem net60_length : net60.length ≤ 60 := by
  decide

private theorem net60_valid : ∀ c ∈ net60, c.1 < c.2 := by
  decide

private def applyCompBool (c : Fin 16 × Fin 16) (v : Fin 16 → Bool) : Fin 16 → Bool :=
  fun k => if k = c.1 then (v c.1 && v c.2) else if k = c.2 then (v c.1 || v c.2) else v k

private def applyNetBool (N : List (Fin 16 × Fin 16)) (v : Fin 16 → Bool) : Fin 16 → Bool :=
  N.foldl (fun w c => applyCompBool c w) v

private def geBool (t x : Nat) : Bool := Nat.ble t x

private theorem geBool_eq_true (t x : Nat) : geBool t x = true ↔ t ≤ x :=
  Iff.of_eq Nat.ble_eq

private theorem geBool_min (t a b : Nat) :
    geBool t (min a b) = (geBool t a && geBool t b) := by
  cases ha : geBool t a <;> cases hb : geBool t b
  · have hna : ¬ t ≤ a := fun h => by rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnm : ¬ t ≤ min a b := fun h => hna (le_trans h (min_le_left a b))
    cases hm : geBool t (min a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (min a b)).mp hm))
  · have hna : ¬ t ≤ a := fun h => by rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnm : ¬ t ≤ min a b := fun h => hna (le_trans h (min_le_left a b))
    cases hm : geBool t (min a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (min a b)).mp hm))
  · have hnb : ¬ t ≤ b := fun h => by rw [(geBool_eq_true t b).mpr h] at hb; exact Bool.noConfusion hb
    have hnm : ¬ t ≤ min a b := fun h => hnb (le_trans h (min_le_right a b))
    cases hm : geBool t (min a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (min a b)).mp hm))
  · have hta : t ≤ a := (geBool_eq_true t a).mp ha
    have htb : t ≤ b := (geBool_eq_true t b).mp hb
    exact (geBool_eq_true t (min a b)).mpr (le_min hta htb)

private theorem geBool_max (t a b : Nat) :
    geBool t (max a b) = (geBool t a || geBool t b) := by
  cases ha : geBool t a <;> cases hb : geBool t b
  · have hna : ¬ t ≤ a := fun h => by rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnb : ¬ t ≤ b := fun h => by rw [(geBool_eq_true t b).mpr h] at hb; exact Bool.noConfusion hb
    have hnm : ¬ t ≤ max a b := fun h => by
      rcases le_max_iff.mp h with h1 | h2
      · exact hna h1
      · exact hnb h2
    cases hm : geBool t (max a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (max a b)).mp hm))
  · have htb : t ≤ b := (geBool_eq_true t b).mp hb
    exact (geBool_eq_true t (max a b)).mpr (le_trans htb (le_max_right a b))
  · have hta : t ≤ a := (geBool_eq_true t a).mp ha
    exact (geBool_eq_true t (max a b)).mpr (le_trans hta (le_max_left a b))
  · have hta : t ≤ a := (geBool_eq_true t a).mp ha
    exact (geBool_eq_true t (max a b)).mpr (le_trans hta (le_max_left a b))

private theorem applyComp_thresh (c : Fin 16 × Fin 16) (v : Fin 16 → Nat) (t : Nat) :
    (fun k => geBool t (applyComparator c v k)) =
      applyCompBool c (fun k => geBool t (v k)) := by
  funext k
  unfold applyComparator applyCompBool
  by_cases h1 : k = c.1
  · simp only [h1, ↓reduceIte, geBool_min]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k = c.2
    · simp only [h2, ↓reduceIte, geBool_max]
    · simp only [h2, ↓reduceIte]

private theorem applyNet_thresh (N : List (Fin 16 × Fin 16)) (v : Fin 16 → Nat) (t : Nat) :
    (fun k => geBool t (applyNetwork N v k)) =
      applyNetBool N (fun k => geBool t (v k)) := by
  unfold applyNetwork applyNetBool
  induction N generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih (applyComparator c v), applyComp_thresh]

private def applyCompBits (c : Fin 16 × Fin 16) (x : Nat) : Nat :=
  if x.testBit c.1.val && !(x.testBit c.2.val) then
    (x ^^^ (1 <<< c.1.val)) ^^^ (1 <<< c.2.val)
  else
    x

private def applyNetBits (N : List (Fin 16 × Fin 16)) (x : Nat) : Nat :=
  N.foldl (fun w c => applyCompBits c w) x

private theorem testBit_one_shiftLeft (a k : Nat) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_applyCompBits (c : Fin 16 × Fin 16) (h : c.1 < c.2) (x : Nat) (k : Fin 16) :
    (applyCompBits c x).testBit k.val = applyCompBool c (fun i => x.testBit i.val) k := by
  have hne : c.1 ≠ c.2 := ne_of_lt h
  have hval_ne : c.1.val ≠ c.2.val := fun heq => hne (Fin.ext heq)
  unfold applyCompBits applyCompBool
  cases ha : x.testBit c.1.val <;> cases hb : x.testBit c.2.val
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = c.1
    · subst hk1; simp [ha]
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k = c.2
      · subst hk2; simp [ha, hb]
      · simp only [hk2, ↓reduceIte]
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = c.1
    · subst hk1; simp [ha]
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k = c.2
      · subst hk2; simp [ha, hb]
      · simp only [hk2, ↓reduceIte]
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft]
    by_cases hk1 : k = c.1
    · subst hk1; simp [ha, hb, hval_ne.symm]
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k = c.2
      · subst hk2; simp [ha, hb, hval_ne]
      · simp only [hk2, ↓reduceIte]
        have h1v : c.1.val ≠ k.val := fun e => hk1 (Fin.ext e.symm)
        have h2v : c.2.val ≠ k.val := fun e => hk2 (Fin.ext e.symm)
        simp [h1v, h2v]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk1 : k = c.1
    · subst hk1; simp [ha, hb]
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k = c.2
      · subst hk2; simp [ha, hb]
      · simp only [hk2, ↓reduceIte]

private theorem applyNetBits_eq (N : List (Fin 16 × Fin 16)) (hN : ∀ c ∈ N, c.1 < c.2) (x : Nat) :
    (fun k : Fin 16 => (applyNetBits N x).testBit k.val) =
      applyNetBool N (fun k : Fin 16 => x.testBit k.val) := by
  unfold applyNetBits applyNetBool
  induction N generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc : c.1 < c.2 := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1 < d.2 := fun d hd => hN d (List.Mem.tail c hd)
    rw [ih hcs (applyCompBits c x)]
    congr 1
    funext k
    exact testBit_applyCompBits c hc x k

private theorem applyNetBits_append (N1 N2 : List (Fin 16 × Fin 16)) (x : Nat) :
    applyNetBits (N1 ++ N2) x = applyNetBits N2 (applyNetBits N1 x) := by
  unfold applyNetBits
  exact List.foldl_append

private def encode16 (b : Fin 16 → Bool) : Nat :=
  (List.finRange 16).foldl (fun acc i => if b i then acc ||| (1 <<< i.val) else acc) 0

private theorem testBit_encode16_aux (b : Fin 16 → Bool) (l : List (Fin 16)) (acc : Nat)
    (k : Fin 16) :
    (l.foldl (fun a i => if b i then a ||| (1 <<< i.val) else a) acc).testBit k.val =
      (acc.testBit k.val || (k ∈ l && b k)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hbx : b x = true
    · simp only [hbx, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hkx : k = x
      · subst hkx; simp [hbx]
      · have hne : x.val ≠ k.val := fun e => hkx (Fin.ext e.symm)
        simp [hkx, hne]
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
      by_cases hkx : k = x
      · subst hkx; simp [hbx]
      · simp [hkx]

private theorem testBit_encode16 (b : Fin 16 → Bool) (k : Fin 16) :
    (encode16 b).testBit k.val = b k := by
  unfold encode16
  rw [testBit_encode16_aux]
  have hmem : k ∈ List.finRange 16 := List.mem_finRange k
  simp [hmem]

private theorem encode16_lt_aux (b : Fin 16 → Bool) (l : List (Fin 16)) (acc : Nat)
    (hacc : acc < 2 ^ 16) :
    l.foldl (fun a i => if b i then a ||| (1 <<< i.val) else a) acc < 2 ^ 16 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hbx : b x = true
    · simp only [hbx, ↓reduceIte]
      have hx : 1 <<< x.val < 2 ^ 16 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) x.isLt
      exact Nat.or_lt_two_pow hacc hx
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
      exact hacc

private theorem encode16_lt (b : Fin 16 → Bool) : encode16 b < 65536 :=
  encode16_lt_aux b (List.finRange 16) 0 (by decide)

private theorem testBit_add_mul256_lt (lo hi j : Nat) (hj : j < 8) :
    (lo + hi * 256).testBit j = lo.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 8 = 2 ^ j * 2 ^ (8 - j) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hdiv : (lo + hi * 256) / 2 ^ j = lo / 2 ^ j + hi * 2 ^ (8 - j) := by
    have h256 : hi * 256 = (hi * 2 ^ (8 - j)) * 2 ^ j := by
      have : 256 = 2 ^ 8 := by decide
      rw [this, hpow]
      have hcomm : hi * (2 ^ j * 2 ^ (8 - j)) = (hi * 2 ^ (8 - j)) * 2 ^ j := by
        rw [Nat.mul_comm (2 ^ j) (2 ^ (8 - j)), ← Nat.mul_assoc]
      exact hcomm
    rw [h256, Nat.add_mul_div_right _ _ hpos]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (8 - j) := by
    have h1 : 8 - j = (7 - j) + 1 := by omega
    rw [h1, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  have hmul2 : hi * (2 * q) = (hi * q) * 2 := by
    rw [Nat.mul_comm 2 q, ← Nat.mul_assoc]
  rw [hmul2, Nat.add_mul_mod_self_right]

private theorem testBit_add_mul256_ge (lo hi j : Nat) (hlo : lo < 256) (hj : 8 ≤ j) :
    (lo + hi * 256).testBit j = hi.testBit (j - 8) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ j = 256 * 2 ^ (j - 8) := by
    have h1 : j = 8 + (j - 8) := by omega
    conv_lhs => rw [h1, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdiv : (lo + hi * 256) / 256 = hi := by omega
  rw [hdiv]

private theorem cube8Lo_step_split (c : Fin 16 × Fin 16) (hc : c.1.val < 8 ∧ c.2.val < 8)
    (lo hi : Nat) (hlo : lo < 256) :
    applyCompBits c (lo + hi * 256) = applyCompBits c lo + hi * 256 := by
  have hxor_shift : ∀ (m i : Nat), i < 8 → m < 256 →
      (m + hi * 256) ^^^ (1 <<< i) = (m ^^^ (1 <<< i)) + hi * 256 := by
    intro m i hi8 hm
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hj : j < 8
    · rw [testBit_add_mul256_lt m hi j hj, testBit_add_mul256_lt (m ^^^ (1 <<< i)) hi j hj,
        Nat.testBit_xor, testBit_one_shiftLeft]
    · have hne : i ≠ j := by omega
      have hge : 8 ≤ j := by omega
      have hlt_xor : m ^^^ (1 <<< i) < 2 ^ 8 := by
        have hpow : 1 <<< i < 2 ^ 8 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) hi8
        exact Nat.xor_lt_two_pow hm hpow
      rw [testBit_add_mul256_ge m hi j hm hge,
        testBit_add_mul256_ge (m ^^^ (1 <<< i)) hi j hlt_xor hge]
      simp [hne]
  unfold applyCompBits
  rw [testBit_add_mul256_lt lo hi c.1.val hc.1, testBit_add_mul256_lt lo hi c.2.val hc.2]
  by_cases hcond : (lo.testBit c.1.val && !(lo.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    have hlt1 : lo ^^^ (1 <<< c.1.val) < 2 ^ 8 := by
      have hpow : 1 <<< c.1.val < 2 ^ 8 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hc.1
      exact Nat.xor_lt_two_pow hlo hpow
    rw [hxor_shift lo c.1.val hc.1 hlo, hxor_shift (lo ^^^ (1 <<< c.1.val)) c.2.val hc.2 hlt1]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem applyCompBits_lt_256 (c : Fin 16 × Fin 16) (hc : c.1.val < 8 ∧ c.2.val < 8)
    (lo : Nat) (hlo : lo < 256) : applyCompBits c lo < 256 := by
  unfold applyCompBits
  by_cases hcond : (lo.testBit c.1.val && !(lo.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    have h1 : 1 <<< c.1.val < 2 ^ 8 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.1
    have h2 : 1 <<< c.2.val < 2 ^ 8 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.2
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo h1) h2
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hlo

private theorem cube8Lo_split_aux (N : List (Fin 16 × Fin 16))
    (hN : ∀ c ∈ N, c.1.val < 8 ∧ c.2.val < 8) (lo hi : Nat) (hlo : lo < 256) :
    applyNetBits N (lo + hi * 256) = applyNetBits N lo + hi * 256 := by
  unfold applyNetBits
  induction N generalizing lo with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 8 ∧ d.2.val < 8 := fun d hd => hN d (List.Mem.tail c hd)
    rw [cube8Lo_step_split c hc lo hi hlo]
    exact ih hcs (applyCompBits c lo) (applyCompBits_lt_256 c hc lo hlo)

private theorem cube8Hi_step_split (c : Fin 16 × Fin 16) (hc : c.1.val < 8 ∧ c.2.val < 8)
    (lo hi : Nat) (hlo : lo < 256) :
    applyCompBits (⟨c.1.val + 8, by omega⟩, ⟨c.2.val + 8, by omega⟩) (lo + hi * 256) =
      lo + applyCompBits c hi * 256 := by
  have htb : ∀ i : Nat, (lo + hi * 256).testBit (i + 8) = hi.testBit i := by
    intro i
    rw [testBit_add_mul256_ge lo hi (i + 8) hlo (by omega)]
    have : i + 8 - 8 = i := by omega
    rw [this]
  have hxor_hi : ∀ (m i : Nat),
      (lo + m * 256) ^^^ (1 <<< (i + 8)) = lo + (m ^^^ (1 <<< i)) * 256 := by
    intro m i
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hj : j < 8
    · have hne : i + 8 ≠ j := by omega
      rw [testBit_add_mul256_lt lo m j hj, testBit_add_mul256_lt lo (m ^^^ (1 <<< i)) j hj]
      simp [hne]
    · have hge : 8 ≤ j := by omega
      rw [testBit_add_mul256_ge lo m j hlo hge,
        testBit_add_mul256_ge lo (m ^^^ (1 <<< i)) j hlo hge,
        Nat.testBit_xor, testBit_one_shiftLeft]
      congr 1
      have hiff : (i + 8 = j) ↔ (i = j - 8) := by omega
      exact decide_eq_decide.mpr hiff
  unfold applyCompBits
  simp only
  rw [htb c.1.val, htb c.2.val]
  by_cases hcond : (hi.testBit c.1.val && !(hi.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    rw [hxor_hi hi c.1.val, hxor_hi (hi ^^^ (1 <<< c.1.val)) c.2.val]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private def shiftHiList (N : List (Fin 16 × Fin 16)) (hN : ∀ c ∈ N, c.1.val < 8 ∧ c.2.val < 8) :
    List (Fin 16 × Fin 16) :=
  match N with
  | [] => []
  | c :: cs =>
    (⟨c.1.val + 8, by have := hN c (List.Mem.head cs); omega⟩,
     ⟨c.2.val + 8, by have := hN c (List.Mem.head cs); omega⟩) ::
      shiftHiList cs (fun d hd => hN d (List.Mem.tail c hd))

private theorem cube8Lo_lt8 : ∀ c ∈ cube8Lo, c.1.val < 8 ∧ c.2.val < 8 := by
  decide

private theorem cube8Hi_eq_shift : cube8Hi = shiftHiList cube8Lo cube8Lo_lt8 := by
  decide

private theorem cube8Hi_split_aux (N : List (Fin 16 × Fin 16))
    (hN : ∀ c ∈ N, c.1.val < 8 ∧ c.2.val < 8) (lo hi : Nat) (hlo : lo < 256) :
    applyNetBits (shiftHiList N hN) (lo + hi * 256) = lo + applyNetBits N hi * 256 := by
  unfold applyNetBits
  induction N generalizing hi with
  | nil => rfl
  | cons c cs ih =>
    simp only [shiftHiList, List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    rw [cube8Hi_step_split c hc lo hi hlo]
    exact ih (fun d hd => hN d (List.Mem.tail c hd)) (applyCompBits c hi)

private theorem cross8_eq_and_or (lo hi : Nat) (hlo : lo < 256) (hhi : hi < 256) :
    applyNetBits cross8 (lo + hi * 256) = (lo &&& hi) + (lo ||| hi) * 256 := by
  have hlt_and : lo &&& hi < 2 ^ 8 := Nat.and_lt_two_pow lo hhi
  have hlt_or : lo ||| hi < 2 ^ 8 := Nat.or_lt_two_pow hlo hhi
  have hvalid : ∀ c ∈ cross8, c.1 < c.2 := by decide
  have hstep := applyNetBits_eq cross8 hvalid (lo + hi * 256)
  have hbit_lt : ∀ k : Fin 16, (applyNetBits cross8 (lo + hi * 256)).testBit k.val =
      ((lo &&& hi) + (lo ||| hi) * 256).testBit k.val := by
    intro k
    have hk := congrFun hstep k
    rw [hk]
    unfold cross8 applyNetBool applyCompBool
    simp only [List.foldl_cons, List.foldl_nil]
    have hm : ∀ i : Nat, i < 8 → (lo + hi * 256).testBit i = lo.testBit i :=
      fun i hi8 => testBit_add_mul256_lt lo hi i hi8
    have hm2 : ∀ i : Nat, i < 8 → (lo + hi * 256).testBit (i + 8) = hi.testBit i := by
      intro i hi8
      rw [testBit_add_mul256_ge lo hi (i + 8) hlo (by omega)]
      have : i + 8 - 8 = i := by omega
      rw [this]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [mkComp, testBit_add_mul256_lt _ _ 0 (by decide), hm2 0 (by decide)]
    | 1 => simp [mkComp, testBit_add_mul256_lt _ _ 1 (by decide), hm2 1 (by decide)]
    | 2 => simp [mkComp, testBit_add_mul256_lt _ _ 2 (by decide), hm2 2 (by decide)]
    | 3 => simp [mkComp, testBit_add_mul256_lt _ _ 3 (by decide), hm2 3 (by decide)]
    | 4 => simp [mkComp, testBit_add_mul256_lt _ _ 4 (by decide), hm2 4 (by decide)]
    | 5 => simp [mkComp, testBit_add_mul256_lt _ _ 5 (by decide), hm2 5 (by decide)]
    | 6 => simp [mkComp, testBit_add_mul256_lt _ _ 6 (by decide), hm2 6 (by decide)]
    | 7 => simp [mkComp, testBit_add_mul256_lt _ _ 7 (by decide), hm2 7 (by decide)]
    | 8 => simp [mkComp, testBit_add_mul256_ge _ _ 8 hlt_and (by decide), hm 0 (by decide), hm2 0 (by decide)]
    | 9 => simp [mkComp, testBit_add_mul256_ge _ _ 9 hlt_and (by decide), hm 1 (by decide), hm2 1 (by decide)]
    | 10 => simp [mkComp, testBit_add_mul256_ge _ _ 10 hlt_and (by decide), hm 2 (by decide), hm2 2 (by decide)]
    | 11 => simp [mkComp, testBit_add_mul256_ge _ _ 11 hlt_and (by decide), hm 3 (by decide), hm2 3 (by decide)]
    | 12 => simp [mkComp, testBit_add_mul256_ge _ _ 12 hlt_and (by decide), hm 4 (by decide), hm2 4 (by decide)]
    | 13 => simp [mkComp, testBit_add_mul256_ge _ _ 13 hlt_and (by decide), hm 5 (by decide), hm2 5 (by decide)]
    | 14 => simp [mkComp, testBit_add_mul256_ge _ _ 14 hlt_and (by decide), hm 6 (by decide), hm2 6 (by decide)]
    | 15 => simp [mkComp, testBit_add_mul256_ge _ _ 15 hlt_and (by decide), hm 7 (by decide), hm2 7 (by decide)]
    | n + 16 => omega
  have hlt_comp : ∀ (c : Fin 16 × Fin 16) (x : Nat), x < 2 ^ 16 → applyCompBits c x < 2 ^ 16 := by
    intro c x hx
    unfold applyCompBits
    by_cases hcond : (x.testBit c.1.val && !(x.testBit c.2.val)) = true
    · simp only [hcond, ↓reduceIte]
      have h1 : 1 <<< c.1.val < 2 ^ 16 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) c.1.isLt
      have h2 : 1 <<< c.2.val < 2 ^ 16 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) c.2.isLt
      exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx h1) h2
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hx
  have hlt_net : ∀ (N : List (Fin 16 × Fin 16)) (x : Nat), x < 2 ^ 16 → applyNetBits N x < 2 ^ 16 := by
    intro N
    unfold applyNetBits
    induction N with
    | nil => intro x hx; exact hx
    | cons c cs ih =>
      intro x hx
      simp only [List.foldl_cons]
      exact ih (applyCompBits c x) (hlt_comp c x hx)
  have hlt_lhs : applyNetBits cross8 (lo + hi * 256) < 2 ^ 16 := hlt_net cross8 _ (by omega)
  have hlt_rhs : (lo &&& hi) + (lo ||| hi) * 256 < 2 ^ 16 := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · exact hbit_lt ⟨j, hj⟩
  · have hge : 16 ≤ j := by omega
    have hl0 : (applyNetBits cross8 (lo + hi * 256)).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_lhs (Nat.pow_le_pow_right (by decide) hge))
    have hr0 : ((lo &&& hi) + (lo ||| hi) * 256).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_rhs (Nat.pow_le_pow_right (by decide) hge))
    rw [hl0, hr0]

private inductive NatTree where
  | leaf : NatTree
  | node : Nat → NatTree → NatTree → NatTree

private def NatTree.mem (x : Nat) : NatTree → Bool
  | NatTree.leaf => false
  | NatTree.node v l r =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def NatTree.allP (p : Nat → Bool) : NatTree → Bool
  | NatTree.leaf => true
  | NatTree.node v l r => p v && l.allP p && r.allP p

private theorem allP_node (p : Nat → Bool) (v : Nat) (l r : NatTree)
    (hv : p v = true) (hl : l.allP p = true) (hr : r.allP p = true) :
    (NatTree.node v l r).allP p = true := by
  unfold NatTree.allP
  rw [hv, hl, hr]
  rfl

private theorem NatTree.allP_sound (p : Nat → Bool) :
    ∀ (t : NatTree), t.allP p = true → ∀ x : Nat, t.mem x = true → p x = true := by
  intro t
  induction t with
  | leaf =>
    intro _ x hx
    exact Bool.noConfusion hx
  | node v l r ihl ihr =>
    intro hall x hx
    unfold NatTree.allP at hall
    simp only [Bool.and_eq_true] at hall
    unfold NatTree.mem at hx
    by_cases heq : (x == v) = true
    · rw [beq_iff_eq] at heq
      subst heq
      exact hall.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hlt : x < v
      · simp only [hlt, ↓reduceIte] at hx
        exact ihl hall.1.2 x hx
      · simp only [hlt, ↓reduceIte] at hx
        exact ihr hall.2 x hx

private def s8List : List Nat :=
  [0, 128, 136, 160, 168, 170, 192, 200, 204, 224, 232, 234, 236, 238, 240, 248, 250, 252, 254, 255]

private def s8CheckRow (hi : Nat) : Bool :=
  (List.finRange 16).all fun lo => (applyNetBits cube8Lo (hi * 16 + lo.val)) ∈ s8List

private theorem cube8Lo_range_rows : ∀ hi : Fin 16, s8CheckRow hi.val = true := by
  decide

private theorem cube8Lo_range (x : Nat) (hx : x < 256) :
    applyNetBits cube8Lo x ∈ s8List := by
  let hi : Fin 16 := ⟨x / 16, by omega⟩
  let lo : Fin 16 := ⟨x % 16, Nat.mod_lt x (by decide)⟩
  have hrow := cube8Lo_range_rows hi
  unfold s8CheckRow at hrow
  have hmem := List.all_eq_true.mp hrow lo (List.mem_finRange lo)
  have hxeq : hi.val * 16 + lo.val = x := by
    change (x / 16) * 16 + x % 16 = x
    omega
  rw [hxeq] at hmem
  exact of_decide_eq_true hmem

private theorem s8_lt_256 : ∀ x ∈ s8List, x < 256 := by
  decide

private def isSorted16 (x : Nat) : Bool :=
  ((x &&& 32767) &&& (x >>> 1)) == (x &&& 32767)

private theorem isSorted16_adj (x : Nat) (h : isSorted16 x = true)
    (k : Nat) (hk : k < 15) (hb : x.testBit k = true) :
    x.testBit (k + 1) = true := by
  unfold isSorted16 at h
  rw [beq_iff_eq] at h
  have hbit := congrArg (fun n => n.testBit k) h
  have hmask : (32767 : Nat).testBit k = true := by
    have hpow : 32767 = 2 ^ 15 - 1 := by decide
    rw [hpow, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, hmask, hb] at hbit
  have h1 : k + 1 = 1 + k := by omega
  rw [h1]
  simpa using hbit.symm

private def tree1LLLL : NatTree := (NatTree.node 34952 (NatTree.node 32896 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 34944 (NatTree.node 34816 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 41120 (NatTree.node 41088 (NatTree.node 40960 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 43008 NatTree.leaf NatTree.leaf)))
private def tree1LLLR : NatTree := (NatTree.node 43656 (NatTree.node 43176 (NatTree.node 43168 (NatTree.node 43144 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 43648 (NatTree.node 43520 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 43690 (NatTree.node 43688 (NatTree.node 43680 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 49152 NatTree.leaf NatTree.leaf)))
private def tree1LLL : NatTree := NatTree.node 43136 tree1LLLL tree1LLLR
private def tree1LLRL : NatTree := (NatTree.node 51400 (NatTree.node 51328 (NatTree.node 51200 (NatTree.node 49344 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 51392 (NatTree.node 51336 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 52360 (NatTree.node 52352 (NatTree.node 52224 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 52416 NatTree.leaf NatTree.leaf)))
private def tree1LLRR : NatTree := (NatTree.node 57536 (NatTree.node 57472 (NatTree.node 57344 (NatTree.node 52428 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 57504 NatTree.leaf NatTree.leaf)) (NatTree.node 59520 (NatTree.node 59392 (NatTree.node 57568 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 59528 NatTree.leaf NatTree.leaf)))
private def tree1LLR : NatTree := NatTree.node 52424 tree1LLRL tree1LLRR
private def tree1LL : NatTree := NatTree.node 49280 tree1LLL tree1LLR
private def tree1LRLL : NatTree := (NatTree.node 59904 (NatTree.node 59592 (NatTree.node 59584 (NatTree.node 59560 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 59624 (NatTree.node 59616 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 60064 (NatTree.node 60040 (NatTree.node 60032 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60072 NatTree.leaf NatTree.leaf)))
private def tree1LRLR : NatTree := (NatTree.node 60138 (NatTree.node 60128 (NatTree.node 60104 (NatTree.node 60096 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60136 NatTree.leaf NatTree.leaf)) (NatTree.node 60552 (NatTree.node 60544 (NatTree.node 60416 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60576 NatTree.leaf NatTree.leaf)))
private def tree1LRL : NatTree := NatTree.node 60074 tree1LRLL tree1LRLR
private def tree1LRRL : NatTree := (NatTree.node 60652 (NatTree.node 60620 (NatTree.node 60616 (NatTree.node 60608 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60648 (NatTree.node 60640 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 61064 (NatTree.node 61056 (NatTree.node 60928 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 61088 NatTree.leaf NatTree.leaf)))
private def tree1LRRR : NatTree := (NatTree.node 61152 (NatTree.node 61128 (NatTree.node 61120 (NatTree.node 61098 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 61132 NatTree.leaf NatTree.leaf)) (NatTree.node 61164 (NatTree.node 61162 (NatTree.node 61160 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 61166 NatTree.leaf NatTree.leaf)))
private def tree1LRR : NatTree := NatTree.node 61096 tree1LRRL tree1LRRR
private def tree1LR : NatTree := NatTree.node 60584 tree1LRL tree1LRR
private def tree1L : NatTree := NatTree.node 59552 tree1LL tree1LR
private def tree1RLLL : NatTree := (NatTree.node 63488 (NatTree.node 61632 (NatTree.node 61600 (NatTree.node 61568 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 61680 (NatTree.node 61664 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 63648 (NatTree.node 63624 (NatTree.node 63616 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 63656 NatTree.leaf NatTree.leaf)))
private def tree1RLLR : NatTree := (NatTree.node 63736 (NatTree.node 63720 (NatTree.node 63712 (NatTree.node 63688 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 63728 NatTree.leaf NatTree.leaf)) (NatTree.node 64136 (NatTree.node 64128 (NatTree.node 64000 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64160 NatTree.leaf NatTree.leaf)))
private def tree1RLL : NatTree := NatTree.node 63680 tree1RLLL tree1RLLR
private def tree1RLRL : NatTree := (NatTree.node 64234 (NatTree.node 64200 (NatTree.node 64192 (NatTree.node 64170 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64232 (NatTree.node 64224 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 64250 (NatTree.node 64248 (NatTree.node 64240 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64512 NatTree.leaf NatTree.leaf)))
private def tree1RLRR : NatTree := (NatTree.node 64712 (NatTree.node 64680 (NatTree.node 64672 (NatTree.node 64648 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64704 NatTree.leaf NatTree.leaf)) (NatTree.node 64744 (NatTree.node 64736 (NatTree.node 64716 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64748 NatTree.leaf NatTree.leaf)))
private def tree1RLR : NatTree := NatTree.node 64640 tree1RLRL tree1RLRR
private def tree1RL : NatTree := NatTree.node 64168 tree1RLL tree1RLR
private def tree1RRLL : NatTree := (NatTree.node 65184 (NatTree.node 65024 (NatTree.node 64764 (NatTree.node 64760 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65160 (NatTree.node 65152 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 65216 (NatTree.node 65194 (NatTree.node 65192 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65224 NatTree.leaf NatTree.leaf)))
private def tree1RRLR : NatTree := (NatTree.node 65262 (NatTree.node 65258 (NatTree.node 65256 (NatTree.node 65248 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65260 NatTree.leaf NatTree.leaf)) (NatTree.node 65274 (NatTree.node 65272 (NatTree.node 65264 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65276 NatTree.leaf NatTree.leaf)))
private def tree1RRL : NatTree := NatTree.node 65228 tree1RRLL tree1RRLR
private def tree1RRRL : NatTree := (NatTree.node 65450 (NatTree.node 65416 (NatTree.node 65408 (NatTree.node 65280 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65448 (NatTree.node 65440 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 65484 (NatTree.node 65480 (NatTree.node 65472 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65504 NatTree.leaf NatTree.leaf)))
private def tree1RRRR : NatTree := (NatTree.node 65528 (NatTree.node 65518 (NatTree.node 65516 (NatTree.node 65514 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65520 NatTree.leaf NatTree.leaf)) (NatTree.node 65534 (NatTree.node 65532 (NatTree.node 65530 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65535 NatTree.leaf NatTree.leaf)))
private def tree1RRR : NatTree := NatTree.node 65512 tree1RRRL tree1RRRR
private def tree1RR : NatTree := NatTree.node 65278 tree1RRL tree1RRR
private def tree1R : NatTree := NatTree.node 64752 tree1RL tree1RR
private def tree1 : NatTree := NatTree.node 61440 tree1L tree1R
private def tree2LLLL : NatTree := (NatTree.node 39040 (NatTree.node 34816 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 34944 NatTree.leaf NatTree.leaf)) (NatTree.node 51200 (NatTree.node 49152 NatTree.leaf NatTree.leaf) (NatTree.node 51232 NatTree.leaf NatTree.leaf)))
private def tree2LLLR : NatTree := (NatTree.node 51712 (NatTree.node 51360 (NatTree.node 51328 NatTree.leaf NatTree.leaf) (NatTree.node 51392 NatTree.leaf NatTree.leaf)) (NatTree.node 51872 (NatTree.node 51840 NatTree.leaf NatTree.leaf) (NatTree.node 52224 NatTree.leaf NatTree.leaf)))
private def tree2LLL : NatTree := NatTree.node 51264 tree2LLLL tree2LLLR
private def tree2LLRL : NatTree := (NatTree.node 55936 (NatTree.node 55456 (NatTree.node 55424 (NatTree.node 52416 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 55488 NatTree.leaf NatTree.leaf)) (NatTree.node 55972 (NatTree.node 55968 NatTree.leaf NatTree.leaf) (NatTree.node 56448 NatTree.leaf NatTree.leaf)))
private def tree2LLRR : NatTree := (NatTree.node 59424 (NatTree.node 57344 (NatTree.node 56516 NatTree.leaf NatTree.leaf) (NatTree.node 59392 NatTree.leaf NatTree.leaf)) (NatTree.node 59488 (NatTree.node 59456 NatTree.leaf NatTree.leaf) (NatTree.node 59520 NatTree.leaf NatTree.leaf)))
private def tree2LLR : NatTree := NatTree.node 56512 tree2LLRL tree2LLRR
private def tree2LL : NatTree := NatTree.node 52352 tree2LLL tree2LLR
private def tree2LRLL : NatTree := (NatTree.node 60064 (NatTree.node 59904 (NatTree.node 59616 (NatTree.node 59584 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60032 NatTree.leaf NatTree.leaf)) (NatTree.node 60128 (NatTree.node 60096 NatTree.leaf NatTree.leaf) (NatTree.node 60416 NatTree.leaf NatTree.leaf)))
private def tree2LRLR : NatTree := (NatTree.node 60928 (NatTree.node 60608 (NatTree.node 60576 NatTree.leaf NatTree.leaf) (NatTree.node 60640 NatTree.leaf NatTree.leaf)) (NatTree.node 61088 (NatTree.node 61056 NatTree.leaf NatTree.leaf) (NatTree.node 61120 NatTree.leaf NatTree.leaf)))
private def tree2LRL : NatTree := NatTree.node 60544 tree2LRLL tree2LRLR
private def tree2LRRL : NatTree := (NatTree.node 63584 (NatTree.node 63520 (NatTree.node 63488 (NatTree.node 61440 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 63552 NatTree.leaf NatTree.leaf)) (NatTree.node 63624 (NatTree.node 63616 NatTree.leaf NatTree.leaf) (NatTree.node 63648 NatTree.leaf NatTree.leaf)))
private def tree2LRRR : NatTree := (NatTree.node 63720 (NatTree.node 63688 (NatTree.node 63680 NatTree.leaf NatTree.leaf) (NatTree.node 63712 NatTree.leaf NatTree.leaf)) (NatTree.node 63968 (NatTree.node 63840 NatTree.leaf NatTree.leaf) (NatTree.node 63976 NatTree.leaf NatTree.leaf)))
private def tree2LRR : NatTree := NatTree.node 63656 tree2LRRL tree2LRRR
private def tree2LR : NatTree := NatTree.node 61152 tree2LRL tree2LRR
private def tree2L : NatTree := NatTree.node 59552 tree2LL tree2LR
private def tree2RLLL : NatTree := (NatTree.node 64168 (NatTree.node 64160 (NatTree.node 64136 (NatTree.node 64128 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64164 NatTree.leaf NatTree.leaf)) (NatTree.node 64192 (NatTree.node 64172 NatTree.leaf NatTree.leaf) (NatTree.node 64200 NatTree.leaf NatTree.leaf)))
private def tree2RLLR : NatTree := (NatTree.node 64480 (NatTree.node 64232 (NatTree.node 64228 NatTree.leaf NatTree.leaf) (NatTree.node 64236 NatTree.leaf NatTree.leaf)) (NatTree.node 64492 (NatTree.node 64488 NatTree.leaf NatTree.leaf) (NatTree.node 64512 NatTree.leaf NatTree.leaf)))
private def tree2RLL : NatTree := NatTree.node 64224 tree2RLLL tree2RLLR
private def tree2RLRL : NatTree := (NatTree.node 64708 (NatTree.node 64680 (NatTree.node 64672 (NatTree.node 64648 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64704 NatTree.leaf NatTree.leaf)) (NatTree.node 64716 (NatTree.node 64712 NatTree.leaf NatTree.leaf) (NatTree.node 64736 NatTree.leaf NatTree.leaf)))
private def tree2RLRR : NatTree := (NatTree.node 65000 (NatTree.node 64748 (NatTree.node 64744 NatTree.leaf NatTree.leaf) (NatTree.node 64992 NatTree.leaf NatTree.leaf)) (NatTree.node 65024 (NatTree.node 65004 NatTree.leaf NatTree.leaf) (NatTree.node 65152 NatTree.leaf NatTree.leaf)))
private def tree2RLR : NatTree := NatTree.node 64740 tree2RLRL tree2RLRR
private def tree2RL : NatTree := NatTree.node 64640 tree2RLL tree2RLR
private def tree2RRLL : NatTree := (NatTree.node 65216 (NatTree.node 65192 (NatTree.node 65188 (NatTree.node 65184 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65196 NatTree.leaf NatTree.leaf)) (NatTree.node 65224 (NatTree.node 65220 NatTree.leaf NatTree.leaf) (NatTree.node 65228 NatTree.leaf NatTree.leaf)))
private def tree2RRLR : NatTree := (NatTree.node 65260 (NatTree.node 65254 (NatTree.node 65252 NatTree.leaf NatTree.leaf) (NatTree.node 65256 NatTree.leaf NatTree.leaf)) (NatTree.node 65280 (NatTree.node 65262 NatTree.leaf NatTree.leaf) (NatTree.node 65408 NatTree.leaf NatTree.leaf)))
private def tree2RRL : NatTree := NatTree.node 65248 tree2RRLL tree2RRLR
private def tree2RRRL : NatTree := (NatTree.node 65472 (NatTree.node 65448 (NatTree.node 65440 NatTree.leaf NatTree.leaf) (NatTree.node 65452 NatTree.leaf NatTree.leaf)) (NatTree.node 65484 (NatTree.node 65480 NatTree.leaf NatTree.leaf) (NatTree.node 65504 NatTree.leaf NatTree.leaf)))
private def tree2RRRR : NatTree := (NatTree.node 65528 (NatTree.node 65518 (NatTree.node 65516 NatTree.leaf NatTree.leaf) (NatTree.node 65520 NatTree.leaf NatTree.leaf)) (NatTree.node 65534 (NatTree.node 65532 NatTree.leaf NatTree.leaf) (NatTree.node 65535 NatTree.leaf NatTree.leaf)))
private def tree2RRR : NatTree := NatTree.node 65512 tree2RRRL tree2RRRR
private def tree2RR : NatTree := NatTree.node 65416 tree2RRL tree2RRR
private def tree2R : NatTree := NatTree.node 65160 tree2RL tree2RR
private def tree2 : NatTree := NatTree.node 64000 tree2L tree2R
private def tree3LLL : NatTree := (NatTree.node 51200 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) (NatTree.node 49152 NatTree.leaf NatTree.leaf)) (NatTree.node 52224 (NatTree.node 51712 NatTree.leaf NatTree.leaf) (NatTree.node 57344 NatTree.leaf NatTree.leaf)))
private def tree3LLR : NatTree := (NatTree.node 60096 (NatTree.node 59904 (NatTree.node 59520 NatTree.leaf NatTree.leaf) (NatTree.node 60032 NatTree.leaf NatTree.leaf)) (NatTree.node 60544 (NatTree.node 60416 NatTree.leaf NatTree.leaf) (NatTree.node 60576 NatTree.leaf NatTree.leaf)))
private def tree3LL : NatTree := NatTree.node 59392 tree3LLL tree3LLR
private def tree3LRL : NatTree := (NatTree.node 61152 (NatTree.node 61088 (NatTree.node 61056 NatTree.leaf NatTree.leaf) (NatTree.node 61120 NatTree.leaf NatTree.leaf)) (NatTree.node 63488 (NatTree.node 61440 NatTree.leaf NatTree.leaf) (NatTree.node 63616 NatTree.leaf NatTree.leaf)))
private def tree3LRR : NatTree := (NatTree.node 64192 (NatTree.node 64128 (NatTree.node 64000 NatTree.leaf NatTree.leaf) (NatTree.node 64136 NatTree.leaf NatTree.leaf)) (NatTree.node 64512 (NatTree.node 64200 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree3LR : NatTree := NatTree.node 63624 tree3LRL tree3LRR
private def tree3L : NatTree := NatTree.node 60928 tree3LL tree3LR
private def tree3RLL : NatTree := (NatTree.node 65024 (NatTree.node 64672 (NatTree.node 64648 NatTree.leaf NatTree.leaf) (NatTree.node 64680 NatTree.leaf NatTree.leaf)) (NatTree.node 65160 (NatTree.node 65152 NatTree.leaf NatTree.leaf) (NatTree.node 65184 NatTree.leaf NatTree.leaf)))
private def tree3RLR : NatTree := (NatTree.node 65256 (NatTree.node 65224 (NatTree.node 65216 NatTree.leaf NatTree.leaf) (NatTree.node 65248 NatTree.leaf NatTree.leaf)) (NatTree.node 65408 (NatTree.node 65280 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree3RL : NatTree := NatTree.node 65192 tree3RLL tree3RLR
private def tree3RRL : NatTree := (NatTree.node 65472 (NatTree.node 65448 (NatTree.node 65440 NatTree.leaf NatTree.leaf) (NatTree.node 65452 NatTree.leaf NatTree.leaf)) (NatTree.node 65484 (NatTree.node 65480 NatTree.leaf NatTree.leaf) (NatTree.node 65504 NatTree.leaf NatTree.leaf)))
private def tree3RRR : NatTree := (NatTree.node 65532 (NatTree.node 65520 (NatTree.node 65516 NatTree.leaf NatTree.leaf) (NatTree.node 65528 NatTree.leaf NatTree.leaf)) (NatTree.node 65535 (NatTree.node 65534 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree3RR : NatTree := NatTree.node 65512 tree3RRL tree3RRR
private def tree3R : NatTree := NatTree.node 65416 tree3RL tree3RR
private def tree3 : NatTree := NatTree.node 64640 tree3L tree3R
private def tree4LL : NatTree := (NatTree.node 55296 (NatTree.node 49152 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 52224 (NatTree.node 51200 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 60416 (NatTree.node 59392 (NatTree.node 57344 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 60544 NatTree.leaf NatTree.leaf)))
private def tree4LR : NatTree := (NatTree.node 64576 (NatTree.node 64000 (NatTree.node 63488 (NatTree.node 61440 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64512 NatTree.leaf NatTree.leaf)) (NatTree.node 64896 (NatTree.node 64704 (NatTree.node 64640 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 64960 NatTree.leaf NatTree.leaf)))
private def tree4L : NatTree := NatTree.node 60800 tree4LL tree4LR
private def tree4RL : NatTree := (NatTree.node 65280 (NatTree.node 65152 (NatTree.node 65096 (NatTree.node 65088 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65224 (NatTree.node 65216 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 65472 (NatTree.node 65440 (NatTree.node 65408 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65480 NatTree.leaf NatTree.leaf)))
private def tree4RR : NatTree := (NatTree.node 65520 (NatTree.node 65512 (NatTree.node 65508 (NatTree.node 65504 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65516 NatTree.leaf NatTree.leaf)) (NatTree.node 65534 (NatTree.node 65532 (NatTree.node 65528 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65535 NatTree.leaf NatTree.leaf)))
private def tree4R : NatTree := NatTree.node 65484 tree4RL tree4RR
private def tree4 : NatTree := NatTree.node 65024 tree4L tree4R
private def tree5LL : NatTree := (NatTree.node 57344 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) (NatTree.node 49152 NatTree.leaf NatTree.leaf)) (NatTree.node 61440 (NatTree.node 59392 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree5LR : NatTree := (NatTree.node 64768 (NatTree.node 64256 (NatTree.node 64000 NatTree.leaf NatTree.leaf) (NatTree.node 64512 NatTree.leaf NatTree.leaf)) (NatTree.node 65152 (NatTree.node 65024 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree5L : NatTree := NatTree.node 63488 tree5LL tree5LR
private def tree5RL : NatTree := (NatTree.node 65440 (NatTree.node 65344 (NatTree.node 65312 NatTree.leaf NatTree.leaf) (NatTree.node 65408 NatTree.leaf NatTree.leaf)) (NatTree.node 65504 (NatTree.node 65472 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree5RR : NatTree := (NatTree.node 65532 (NatTree.node 65528 (NatTree.node 65520 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65535 (NatTree.node 65534 NatTree.leaf NatTree.leaf) NatTree.leaf))
private def tree5R : NatTree := NatTree.node 65512 tree5RL tree5RR
private def tree5 : NatTree := NatTree.node 65280 tree5L tree5R
private def tree6L : NatTree := (NatTree.node 61440 (NatTree.node 49152 (NatTree.node 32768 (NatTree.node 0 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 59392 (NatTree.node 57344 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 64768 (NatTree.node 64512 (NatTree.node 63488 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65024 NatTree.leaf NatTree.leaf)))
private def tree6R : NatTree := (NatTree.node 65520 (NatTree.node 65472 (NatTree.node 65408 (NatTree.node 65344 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65512 (NatTree.node 65504 NatTree.leaf NatTree.leaf) NatTree.leaf)) (NatTree.node 65534 (NatTree.node 65532 (NatTree.node 65528 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 65535 NatTree.leaf NatTree.leaf)))
private def tree6 : NatTree := NatTree.node 65280 tree6L tree6R

private theorem cross8_into_tree1 :
    s8List.all (fun lo => s8List.all (fun hi => tree1.mem ((lo &&& hi) + (lo ||| hi) * 256))) =
      true := by
  decide

private theorem okSt2_tree1LLLL : tree1LLLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LLLR : tree1LLLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LLL : tree1LLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 43136 tree1LLLL tree1LLLR (by decide) okSt2_tree1LLLL okSt2_tree1LLLR
private theorem okSt2_tree1LLRL : tree1LLRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LLRR : tree1LLRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LLR : tree1LLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 52424 tree1LLRL tree1LLRR (by decide) okSt2_tree1LLRL okSt2_tree1LLRR
private theorem okSt2_tree1LL : tree1LL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 49280 tree1LLL tree1LLR (by decide) okSt2_tree1LLL okSt2_tree1LLR
private theorem okSt2_tree1LRLL : tree1LRLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LRLR : tree1LRLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LRL : tree1LRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 60074 tree1LRLL tree1LRLR (by decide) okSt2_tree1LRLL okSt2_tree1LRLR
private theorem okSt2_tree1LRRL : tree1LRRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LRRR : tree1LRRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1LRR : tree1LRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 61096 tree1LRRL tree1LRRR (by decide) okSt2_tree1LRRL okSt2_tree1LRRR
private theorem okSt2_tree1LR : tree1LR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 60584 tree1LRL tree1LRR (by decide) okSt2_tree1LRL okSt2_tree1LRR
private theorem okSt2_tree1L : tree1L.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 59552 tree1LL tree1LR (by decide) okSt2_tree1LL okSt2_tree1LR
private theorem okSt2_tree1RLLL : tree1RLLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RLLR : tree1RLLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RLL : tree1RLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 63680 tree1RLLL tree1RLLR (by decide) okSt2_tree1RLLL okSt2_tree1RLLR
private theorem okSt2_tree1RLRL : tree1RLRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RLRR : tree1RLRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RLR : tree1RLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 64640 tree1RLRL tree1RLRR (by decide) okSt2_tree1RLRL okSt2_tree1RLRR
private theorem okSt2_tree1RL : tree1RL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 64168 tree1RLL tree1RLR (by decide) okSt2_tree1RLL okSt2_tree1RLR
private theorem okSt2_tree1RRLL : tree1RRLL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RRLR : tree1RRLR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RRL : tree1RRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 65228 tree1RRLL tree1RRLR (by decide) okSt2_tree1RRLL okSt2_tree1RRLR
private theorem okSt2_tree1RRRL : tree1RRRL.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RRRR : tree1RRRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree1RRR : tree1RRR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 65512 tree1RRRL tree1RRRR (by decide) okSt2_tree1RRRL okSt2_tree1RRRR
private theorem okSt2_tree1RR : tree1RR.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 65278 tree1RRL tree1RRR (by decide) okSt2_tree1RRL okSt2_tree1RRR
private theorem okSt2_tree1R : tree1R.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 64752 tree1RL tree1RR (by decide) okSt2_tree1RL okSt2_tree1RR
private theorem okSt2_tree1 : tree1.allP (fun x => tree2.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage2 x)) 61440 tree1L tree1R (by decide) okSt2_tree1L okSt2_tree1R
private theorem okSt3_tree2LLLL : tree2LLLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LLLR : tree2LLLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LLL : tree2LLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 51264 tree2LLLL tree2LLLR (by decide) okSt3_tree2LLLL okSt3_tree2LLLR
private theorem okSt3_tree2LLRL : tree2LLRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LLRR : tree2LLRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LLR : tree2LLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 56512 tree2LLRL tree2LLRR (by decide) okSt3_tree2LLRL okSt3_tree2LLRR
private theorem okSt3_tree2LL : tree2LL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 52352 tree2LLL tree2LLR (by decide) okSt3_tree2LLL okSt3_tree2LLR
private theorem okSt3_tree2LRLL : tree2LRLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LRLR : tree2LRLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LRL : tree2LRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 60544 tree2LRLL tree2LRLR (by decide) okSt3_tree2LRLL okSt3_tree2LRLR
private theorem okSt3_tree2LRRL : tree2LRRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LRRR : tree2LRRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2LRR : tree2LRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 63656 tree2LRRL tree2LRRR (by decide) okSt3_tree2LRRL okSt3_tree2LRRR
private theorem okSt3_tree2LR : tree2LR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 61152 tree2LRL tree2LRR (by decide) okSt3_tree2LRL okSt3_tree2LRR
private theorem okSt3_tree2L : tree2L.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 59552 tree2LL tree2LR (by decide) okSt3_tree2LL okSt3_tree2LR
private theorem okSt3_tree2RLLL : tree2RLLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RLLR : tree2RLLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RLL : tree2RLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 64224 tree2RLLL tree2RLLR (by decide) okSt3_tree2RLLL okSt3_tree2RLLR
private theorem okSt3_tree2RLRL : tree2RLRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RLRR : tree2RLRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RLR : tree2RLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 64740 tree2RLRL tree2RLRR (by decide) okSt3_tree2RLRL okSt3_tree2RLRR
private theorem okSt3_tree2RL : tree2RL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 64640 tree2RLL tree2RLR (by decide) okSt3_tree2RLL okSt3_tree2RLR
private theorem okSt3_tree2RRLL : tree2RRLL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RRLR : tree2RRLR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RRL : tree2RRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 65248 tree2RRLL tree2RRLR (by decide) okSt3_tree2RRLL okSt3_tree2RRLR
private theorem okSt3_tree2RRRL : tree2RRRL.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RRRR : tree2RRRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree2RRR : tree2RRR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 65512 tree2RRRL tree2RRRR (by decide) okSt3_tree2RRRL okSt3_tree2RRRR
private theorem okSt3_tree2RR : tree2RR.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 65416 tree2RRL tree2RRR (by decide) okSt3_tree2RRL okSt3_tree2RRR
private theorem okSt3_tree2R : tree2R.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 65160 tree2RL tree2RR (by decide) okSt3_tree2RL okSt3_tree2RR
private theorem okSt3_tree2 : tree2.allP (fun x => tree3.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage3 x)) 64000 tree2L tree2R (by decide) okSt3_tree2L okSt3_tree2R
private theorem okSt4_tree3LLL : tree3LLL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3LLR : tree3LLR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3LL : tree3LL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 59392 tree3LLL tree3LLR (by decide) okSt4_tree3LLL okSt4_tree3LLR
private theorem okSt4_tree3LRL : tree3LRL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3LRR : tree3LRR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3LR : tree3LR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 63624 tree3LRL tree3LRR (by decide) okSt4_tree3LRL okSt4_tree3LRR
private theorem okSt4_tree3L : tree3L.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 60928 tree3LL tree3LR (by decide) okSt4_tree3LL okSt4_tree3LR
private theorem okSt4_tree3RLL : tree3RLL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3RLR : tree3RLR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3RL : tree3RL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 65192 tree3RLL tree3RLR (by decide) okSt4_tree3RLL okSt4_tree3RLR
private theorem okSt4_tree3RRL : tree3RRL.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3RRR : tree3RRR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree3RR : tree3RR.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 65512 tree3RRL tree3RRR (by decide) okSt4_tree3RRL okSt4_tree3RRR
private theorem okSt4_tree3R : tree3R.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 65416 tree3RL tree3RR (by decide) okSt4_tree3RL okSt4_tree3RR
private theorem okSt4_tree3 : tree3.allP (fun x => tree4.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage4 x)) 64640 tree3L tree3R (by decide) okSt4_tree3L okSt4_tree3R
private theorem okSt5_tree4LL : tree4LL.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree4LR : tree4LR.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree4L : tree4L.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage5 x)) 60800 tree4LL tree4LR (by decide) okSt5_tree4LL okSt5_tree4LR
private theorem okSt5_tree4RL : tree4RL.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree4RR : tree4RR.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree4R : tree4R.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage5 x)) 65484 tree4RL tree4RR (by decide) okSt5_tree4RL okSt5_tree4RR
private theorem okSt5_tree4 : tree4.allP (fun x => tree5.mem (applyNetBits stage5 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage5 x)) 65024 tree4L tree4R (by decide) okSt5_tree4L okSt5_tree4R
private theorem okSt6_tree5LL : tree5LL.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true := by decide
private theorem okSt6_tree5LR : tree5LR.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true := by decide
private theorem okSt6_tree5L : tree5L.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits stage6 x)) 63488 tree5LL tree5LR (by decide) okSt6_tree5LL okSt6_tree5LR
private theorem okSt6_tree5RL : tree5RL.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true := by decide
private theorem okSt6_tree5RR : tree5RR.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true := by decide
private theorem okSt6_tree5R : tree5R.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits stage6 x)) 65512 tree5RL tree5RR (by decide) okSt6_tree5RL okSt6_tree5RR
private theorem okSt6_tree5 : tree5.allP (fun x => tree6.mem (applyNetBits stage6 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits stage6 x)) 65280 tree5L tree5R (by decide) okSt6_tree5L okSt6_tree5R
private theorem okSt7_tree6L : tree6L.allP (fun x => isSorted16 (applyNetBits stage7 x)) = true := by decide
private theorem okSt7_tree6R : tree6R.allP (fun x => isSorted16 (applyNetBits stage7 x)) = true := by decide
private theorem okSt7_tree6 : tree6.allP (fun x => isSorted16 (applyNetBits stage7 x)) = true :=
  allP_node (fun x => isSorted16 (applyNetBits stage7 x)) 65280 tree6L tree6R (by decide) okSt7_tree6L okSt7_tree6R

private theorem net60_sorts_bits (x : Nat) (hx : x < 65536) :
    isSorted16 (applyNetBits net60 x) = true := by
  let lo : Nat := x % 256
  let hi : Nat := x / 256
  have hlo_lt : lo < 256 := Nat.mod_lt x (by decide)
  have hhi_lt : hi < 256 := by omega
  have hx_eq : x = lo + hi * 256 := by omega
  unfold net60
  rw [applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append, applyNetBits_append, hx_eq]
  rw [cube8Lo_split_aux cube8Lo cube8Lo_lt8 lo hi hlo_lt]
  have hlo'_mem : applyNetBits cube8Lo lo ∈ s8List := cube8Lo_range lo hlo_lt
  have hlo'_lt : applyNetBits cube8Lo lo < 256 := s8_lt_256 _ hlo'_mem
  rw [cube8Hi_eq_shift, cube8Hi_split_aux cube8Lo cube8Lo_lt8 (applyNetBits cube8Lo lo) hi hlo'_lt]
  have hhi'_mem : applyNetBits cube8Lo hi ∈ s8List := cube8Lo_range hi hhi_lt
  have hhi'_lt : applyNetBits cube8Lo hi < 256 := s8_lt_256 _ hhi'_mem
  rw [cross8_eq_and_or (applyNetBits cube8Lo lo) (applyNetBits cube8Lo hi) hlo'_lt hhi'_lt]
  have hrow := List.all_eq_true.mp cross8_into_tree1 _ hlo'_mem
  have hm1 : tree1.mem ((applyNetBits cube8Lo lo &&& applyNetBits cube8Lo hi) +
      (applyNetBits cube8Lo lo ||| applyNetBits cube8Lo hi) * 256) = true :=
    List.all_eq_true.mp hrow _ hhi'_mem
  have hm2 := NatTree.allP_sound _ tree1 okSt2_tree1 _ hm1
  have hm3 := NatTree.allP_sound _ tree2 okSt3_tree2 _ hm2
  have hm4 := NatTree.allP_sound _ tree3 okSt4_tree3 _ hm3
  have hm5 := NatTree.allP_sound _ tree4 okSt5_tree4 _ hm4
  have hm6 := NatTree.allP_sound _ tree5 okSt6_tree5 _ hm5
  exact NatTree.allP_sound _ tree6 okSt7_tree6 _ hm6

private theorem isSorted16_mono (x : Nat) (h : isSorted16 x = true) :
    ∀ i j : Fin 16, i ≤ j → x.testBit i.val = true → x.testBit j.val = true := by
  have hstep : ∀ d i : Nat, i + d < 16 → x.testBit i = true → x.testBit (i + d) = true := by
    intro d
    induction d with
    | zero => intro i _ hi; simpa using hi
    | succ d ih =>
      intro i hlt hi
      have hmid : x.testBit (i + d) = true := ih i (by omega) hi
      have hk := isSorted16_adj x h (i + d) (by omega) hmid
      simpa [Nat.add_assoc] using hk
  intro i j hij hi
  have hdiff : j.val = i.val + (j.val - i.val) := by omega
  rw [hdiff]
  exact hstep (j.val - i.val) i.val (by omega) hi

private theorem net60_sorts_all (v : Fin 16 → Nat) : Monotone (applyNetwork net60 v) := by
  intro i j hij
  let t : Nat := applyNetwork net60 v i
  let b : Fin 16 → Bool := fun k => geBool t (v k)
  let x : Nat := encode16 b
  have hb_eq : (fun k => geBool t (v k)) = fun k : Fin 16 => x.testBit k.val := by
    funext k
    exact (testBit_encode16 b k).symm
  have hth : (fun k => geBool t (applyNetwork net60 v k)) =
      (fun k => (applyNetBits net60 x).testBit k.val) := by
    rw [applyNet_thresh net60 v t, hb_eq, ← applyNetBits_eq net60 net60_valid x]
  have hi_true : (applyNetBits net60 x).testBit i.val = true := by
    have h1 := congrFun hth i
    have hle : geBool t (applyNetwork net60 v i) = true := (geBool_eq_true t t).mpr (le_refl t)
    rw [← h1]
    exact hle
  have hj_true : (applyNetBits net60 x).testBit j.val = true :=
    isSorted16_mono (applyNetBits net60 x) (net60_sorts_bits x (encode16_lt b)) i j hij hi_true
  have h2 := congrFun hth j
  rw [hj_true] at h2
  exact (geBool_eq_true t (applyNetwork net60 v j)).mp h2

end SortingNetworkSizeSixteenProof

theorem BR.solution : Boundless.Problems.Curated.SortingNetworkSizeSixteen.Upper :=
  ⟨SortingNetworkSizeSixteenProof.net60,
    SortingNetworkSizeSixteenProof.net60_length,
    SortingNetworkSizeSixteenProof.net60_valid,
    SortingNetworkSizeSixteenProof.net60_sorts_all⟩

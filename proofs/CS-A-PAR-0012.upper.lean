import Boundless.Problems.Curated.SortingNetworkSizeFifteen

/-!
# 15-Input Sorting Network of Size 56

Constructive proof of `Boundless.Problems.Curated.SortingNetworkSizeFifteen.Upper`:
there exists a 15-wire standard comparator network with 56 comparators that sorts
every input `v : Fin 15 -> Nat`.

The network factors as an 8-wire 3D hypercube prefix on wires `0..7` (12 comparators,
collapsing `256` states to `20`), a 7-wire pruned 3D hypercube prefix on wires `8..14`
(9 comparators, collapsing `128` states to `19`), a 7-comparator cross-half layer
(collapsing `20 * 19 = 380` pairs to `167` states), and a 28-comparator suffix
partitioned into five stages whose reachable images contract through balanced binary
search trees (`167 -> 127 -> 65 -> 36 -> 22 -> 16` sorted states).
-/

namespace SortingNetworkSizeFifteenProof

open Boundless.Problems.Curated.SortingNetworkSizeFifteen

private def mkComp (a b : Nat) (ha : a < 15 := by decide) (hb : b < 15 := by decide) :
    Fin 15 × Fin 15 :=
  (⟨a, ha⟩, ⟨b, hb⟩)

private def loPrefix : List (Fin 15 × Fin 15) :=
  [ mkComp 0 1, mkComp 2 3, mkComp 4 5, mkComp 6 7, mkComp 0 2, mkComp 1 3, mkComp 4 6, mkComp 5 7,
    mkComp 0 4, mkComp 1 5, mkComp 2 6, mkComp 3 7 ]

private def hiPrefix : List (Fin 15 × Fin 15) :=
  [ mkComp 8 9, mkComp 10 11, mkComp 12 13, mkComp 8 10, mkComp 9 11, mkComp 12 14, mkComp 8 12,
    mkComp 9 13, mkComp 10 14 ]

private def hiRel : List (Fin 15 × Fin 15) :=
  [ mkComp 0 1, mkComp 2 3, mkComp 4 5, mkComp 0 2, mkComp 1 3, mkComp 4 6, mkComp 0 4, mkComp 1 5,
    mkComp 2 6 ]

private def cross7 : List (Fin 15 × Fin 15) :=
  [ mkComp 0 8, mkComp 1 9, mkComp 2 10, mkComp 3 11, mkComp 4 12, mkComp 5 13, mkComp 6 14 ]

private def stage1 : List (Fin 15 × Fin 15) :=
  [ mkComp 7 13, mkComp 1 8, mkComp 6 9, mkComp 2 4, mkComp 11 14, mkComp 13 14 ]

private def stage2 : List (Fin 15 × Fin 15) :=
  [ mkComp 7 11, mkComp 1 2, mkComp 5 10, mkComp 3 12, mkComp 11 13, mkComp 7 10 ]

private def stage3 : List (Fin 15 × Fin 15) :=
  [ mkComp 9 12, mkComp 4 8, mkComp 10 12, mkComp 11 12, mkComp 3 6, mkComp 2 4 ]

private def stage4 : List (Fin 15 × Fin 15) :=
  [ mkComp 5 8, mkComp 7 9, mkComp 3 5, mkComp 6 8, mkComp 5 6 ]

private def stage5 : List (Fin 15 × Fin 15) :=
  [ mkComp 3 4, mkComp 9 10, mkComp 7 8, mkComp 8 9, mkComp 6 7 ]

private def net56 : List (Fin 15 × Fin 15) :=
  loPrefix ++ hiPrefix ++ cross7 ++ stage1 ++ stage2 ++ stage3 ++ stage4 ++ stage5

private theorem net56_length : net56.length ≤ 56 := by
  decide

private theorem net56_valid : ∀ c ∈ net56, c.1 < c.2 := by
  decide

private def applyCompBool (c : Fin 15 × Fin 15) (v : Fin 15 → Bool) : Fin 15 → Bool :=
  fun k => if k = c.1 then (v c.1 && v c.2) else if k = c.2 then (v c.1 || v c.2) else v k

private def applyNetBool (N : List (Fin 15 × Fin 15)) (v : Fin 15 → Bool) : Fin 15 → Bool :=
  N.foldl (fun w c => applyCompBool c w) v

private def geBool (t x : Nat) : Bool := Nat.ble t x

private theorem geBool_eq_true (t x : Nat) : geBool t x = true ↔ t ≤ x :=
  Iff.of_eq Nat.ble_eq

private theorem geBool_min (t a b : Nat) :
    geBool t (min a b) = (geBool t a && geBool t b) := by
  cases ha : geBool t a <;> cases hb : geBool t b
  · have hna : ¬ t ≤ a := fun h => by
      rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnm : ¬ t ≤ min a b := fun h => hna (le_trans h (min_le_left a b))
    cases hm : geBool t (min a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (min a b)).mp hm))
  · have hna : ¬ t ≤ a := fun h => by
      rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnm : ¬ t ≤ min a b := fun h => hna (le_trans h (min_le_left a b))
    cases hm : geBool t (min a b)
    · rfl
    · exact False.elim (hnm ((geBool_eq_true t (min a b)).mp hm))
  · have hnb : ¬ t ≤ b := fun h => by
      rw [(geBool_eq_true t b).mpr h] at hb; exact Bool.noConfusion hb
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
  · have hna : ¬ t ≤ a := fun h => by
      rw [(geBool_eq_true t a).mpr h] at ha; exact Bool.noConfusion ha
    have hnb : ¬ t ≤ b := fun h => by
      rw [(geBool_eq_true t b).mpr h] at hb; exact Bool.noConfusion hb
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

private theorem applyComp_thresh (c : Fin 15 × Fin 15) (v : Fin 15 → Nat) (t : Nat) :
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

private theorem applyNet_thresh (N : List (Fin 15 × Fin 15)) (v : Fin 15 → Nat) (t : Nat) :
    (fun k => geBool t (applyNetwork N v k)) =
      applyNetBool N (fun k => geBool t (v k)) := by
  unfold applyNetwork applyNetBool
  induction N generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih (applyComparator c v), applyComp_thresh]

private def applyCompBits (c : Fin 15 × Fin 15) (x : Nat) : Nat :=
  if x.testBit c.1.val && !(x.testBit c.2.val) then
    (x ^^^ (1 <<< c.1.val)) ^^^ (1 <<< c.2.val)
  else
    x

private def applyNetBits (N : List (Fin 15 × Fin 15)) (x : Nat) : Nat :=
  N.foldl (fun w c => applyCompBits c w) x

private theorem testBit_one_shiftLeft (a k : Nat) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_applyCompBits (c : Fin 15 × Fin 15) (h : c.1 < c.2) (x : Nat) (k : Fin 15) :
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

private theorem applyNetBits_eq (N : List (Fin 15 × Fin 15)) (hN : ∀ c ∈ N, c.1 < c.2) (x : Nat) :
    (fun k : Fin 15 => (applyNetBits N x).testBit k.val) =
      applyNetBool N (fun k : Fin 15 => x.testBit k.val) := by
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

private theorem applyNetBits_append (N1 N2 : List (Fin 15 × Fin 15)) (x : Nat) :
    applyNetBits (N1 ++ N2) x = applyNetBits N2 (applyNetBits N1 x) := by
  unfold applyNetBits
  exact List.foldl_append

private def encode15 (b : Fin 15 → Bool) : Nat :=
  (List.finRange 15).foldl (fun acc i => if b i then acc ||| (1 <<< i.val) else acc) 0

private theorem testBit_encode15_aux (b : Fin 15 → Bool) (l : List (Fin 15)) (acc : Nat)
    (k : Fin 15) :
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

private theorem testBit_encode15 (b : Fin 15 → Bool) (k : Fin 15) :
    (encode15 b).testBit k.val = b k := by
  unfold encode15
  rw [testBit_encode15_aux]
  have hmem : k ∈ List.finRange 15 := List.mem_finRange k
  simp [hmem]

private theorem encode15_lt_aux (b : Fin 15 → Bool) (l : List (Fin 15)) (acc : Nat)
    (hacc : acc < 2 ^ 15) :
    l.foldl (fun a i => if b i then a ||| (1 <<< i.val) else a) acc < 2 ^ 15 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hbx : b x = true
    · simp only [hbx, ↓reduceIte]
      have hx : 1 <<< x.val < 2 ^ 15 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) x.isLt
      exact Nat.or_lt_two_pow hacc hx
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
      exact hacc

private theorem encode15_lt (b : Fin 15 → Bool) : encode15 b < 32768 :=
  encode15_lt_aux b (List.finRange 15) 0 (by decide)

private theorem testBit_add_mul256_lt (lo hi j : Nat) (hj : j < 8) :
    (lo + hi * 256).testBit j = lo.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 8 = 2 ^ j * 2 ^ (8 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hdiv : (lo + hi * 256) / 2 ^ j = lo / 2 ^ j + hi * 2 ^ (8 - j) := by
    have h256 : hi * 256 = (hi * 2 ^ (8 - j)) * 2 ^ j := by
      have : 256 = 2 ^ 8 := by decide
      rw [this, hpow, Nat.mul_comm (2 ^ j) (2 ^ (8 - j)), ← Nat.mul_assoc]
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

private theorem lo_step_split (c : Fin 15 × Fin 15) (hc : c.1.val < 8 ∧ c.2.val < 8)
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

private theorem lo_step_lt256 (c : Fin 15 × Fin 15) (hc : c.1.val < 8 ∧ c.2.val < 8)
    (lo : Nat) (hlo : lo < 256) : applyCompBits c lo < 256 := by
  unfold applyCompBits
  split_ifs
  · have h1 : 1 <<< c.1.val < 2 ^ 8 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.1
    have h2 : 1 <<< c.2.val < 2 ^ 8 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.2
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo h1) h2
  · exact hlo

private theorem lo_split_aux (N : List (Fin 15 × Fin 15))
    (hN : ∀ c ∈ N, c.1.val < 8 ∧ c.2.val < 8) (lo hi : Nat) (hlo : lo < 256) :
    applyNetBits N (lo + hi * 256) = applyNetBits N lo + hi * 256 := by
  unfold applyNetBits
  induction N generalizing lo with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 8 ∧ d.2.val < 8 := fun d hd => hN d (List.Mem.tail c hd)
    rw [lo_step_split c hc lo hi hlo]
    exact ih hcs (applyCompBits c lo) (lo_step_lt256 c hc lo hlo)

private def shift8 (c : Fin 15 × Fin 15) : Fin 15 × Fin 15 :=
  if h1 : c.1.val + 8 < 15 then
    if h2 : c.2.val + 8 < 15 then (⟨c.1.val + 8, h1⟩, ⟨c.2.val + 8, h2⟩) else c
  else c

private theorem hi_step_split (c : Fin 15 × Fin 15) (hc : c.1.val < 7 ∧ c.2.val < 7)
    (lo hi : Nat) (hlo : lo < 256) :
    applyCompBits (shift8 c) (lo + hi * 256) = lo + applyCompBits c hi * 256 := by
  have hs1 : (shift8 c).1.val = c.1.val + 8 := by
    unfold shift8; simp [show c.1.val + 8 < 15 by omega, show c.2.val + 8 < 15 by omega]
  have hs2 : (shift8 c).2.val = c.2.val + 8 := by
    unfold shift8; simp [show c.1.val + 8 < 15 by omega, show c.2.val + 8 < 15 by omega]
  have hxor_hi : ∀ (m i : Nat),
      (lo + m * 256) ^^^ (1 <<< (i + 8)) = lo + (m ^^^ (1 <<< i)) * 256 := by
    intro m i
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hj : j < 8
    · rw [testBit_add_mul256_lt lo m j hj, testBit_add_mul256_lt lo (m ^^^ (1 <<< i)) j hj]
      have hne : i + 8 ≠ j := by omega
      simp [hne]
    · have hge : 8 ≤ j := by omega
      rw [testBit_add_mul256_ge lo m j hlo hge,
        testBit_add_mul256_ge lo (m ^^^ (1 <<< i)) j hlo hge,
        Nat.testBit_xor, testBit_one_shiftLeft]
      have hiff : (i + 8 = j) ↔ (i = j - 8) := by omega
      simp [hiff]
  unfold applyCompBits
  rw [hs1, hs2,
      testBit_add_mul256_ge lo hi (c.1.val + 8) hlo (by omega),
      testBit_add_mul256_ge lo hi (c.2.val + 8) hlo (by omega)]
  have hsub1 : c.1.val + 8 - 8 = c.1.val := by omega
  have hsub2 : c.2.val + 8 - 8 = c.2.val := by omega
  rw [hsub1, hsub2]
  by_cases hcond : (hi.testBit c.1.val && !(hi.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    rw [hxor_hi hi c.1.val, hxor_hi (hi ^^^ (1 <<< c.1.val)) c.2.val]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem hi_split_aux (N : List (Fin 15 × Fin 15))
    (hN : ∀ c ∈ N, c.1.val < 7 ∧ c.2.val < 7) (lo hi : Nat) (hlo : lo < 256) :
    applyNetBits (N.map shift8) (lo + hi * 256) = lo + applyNetBits N hi * 256 := by
  unfold applyNetBits
  induction N generalizing hi with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 7 ∧ d.2.val < 7 := fun d hd => hN d (List.Mem.tail c hd)
    rw [hi_step_split c hc lo hi hlo]
    exact ih hcs (applyCompBits c hi)

private theorem loPrefix_lt8 : ∀ c ∈ loPrefix, c.1.val < 8 ∧ c.2.val < 8 := by decide
private theorem hiRel_lt7 : ∀ c ∈ hiRel, c.1.val < 7 ∧ c.2.val < 7 := by decide
private theorem hiPrefix_eq_shift : hiPrefix = hiRel.map shift8 := by decide

private def isSorted15 (x : Nat) : Bool :=
  ((x &&& 16383) &&& (x >>> 1)) == (x &&& 16383)

private theorem isSorted15_adj (x : Nat) (h : isSorted15 x = true) (k : Nat) (hk : k < 14) :
    x.testBit k = true → x.testBit (k + 1) = true := by
  intro hxk
  unfold isSorted15 at h
  have heq : ((x &&& 16383) &&& (x >>> 1)) = (x &&& 16383) := eq_of_beq h
  have hbit := congrArg (fun n => n.testBit k) heq
  simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hbit
  have hmask : (16383 : Nat).testBit k = true := by
    have : (16383 : Nat) = 2 ^ 14 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk
  rw [hxk, hmask, Bool.true_and, Bool.true_and] at hbit
  simpa [Nat.add_comm] using hbit

private inductive NatTree
  | leaf
  | node (v : Nat) (l r : NatTree)

private def NatTree.mem : NatTree → Nat → Bool
  | .leaf, _ => false
  | .node v l r, x =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def NatTree.allP (p : Nat → Bool) : NatTree → Bool
  | .leaf => true
  | .node v l r => p v && l.allP p && r.allP p

private theorem NatTree.allP_sound (p : Nat → Bool) :
    ∀ t : NatTree, t.allP p = true → ∀ x : Nat, t.mem x = true → p x = true
  | .leaf, _, _, hm => by simp [NatTree.mem] at hm
  | .node v l r, ha, x, hm => by
    simp only [NatTree.allP, Bool.and_eq_true] at ha
    unfold NatTree.mem at hm
    by_cases heq : (x == v) = true
    · have hxv : x = v := eq_of_beq heq
      subst hxv
      exact ha.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hlt : x < v
      · simp only [hlt, ↓reduceIte] at hm
        exact NatTree.allP_sound p l ha.1.2 x hm
      · simp only [hlt, ↓reduceIte] at hm
        exact NatTree.allP_sound p r ha.2 x hm

private theorem allP_node (p : Nat → Bool) (v : Nat) (l r : NatTree)
    (hv : p v = true) (hl : l.allP p = true) (hr : r.allP p = true) :
    (NatTree.node v l r).allP p = true := by
  simp [NatTree.allP, hv, hl, hr]

private def sLoList : List Nat :=
  [0, 128, 136, 160, 168, 170, 192, 200, 204, 224, 232, 234, 236, 238, 240, 248, 250, 252, 254, 255]
private def sHiList : List Nat :=
  [0, 8, 32, 40, 42, 64, 72, 76, 96, 104, 106, 108, 110, 112, 120, 122, 124, 126, 127]

private def checkPow2Lo (base : Nat) : Nat → Bool
  | 0 => decide (applyNetBits loPrefix base ∈ sLoList)
  | d + 1 => checkPow2Lo base d && checkPow2Lo (base + 2 ^ d) d

private theorem checkPow2Lo_sound :
    ∀ d base : Nat, checkPow2Lo base d = true →
      ∀ k : Nat, k < 2 ^ d → applyNetBits loPrefix (base + k) ∈ sLoList
  | 0, base, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkPow2Lo] using of_decide_eq_true h
  | d + 1, base, h, k, hk => by
    simp only [checkPow2Lo, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2Lo_sound d base h.1 k hlt
    · have hsub := checkPow2Lo_sound d (base + 2 ^ d) h.2 (k - 2 ^ d) (by omega)
      have heq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
      rwa [heq] at hsub

private theorem checkPow2Lo_ok0 : checkPow2Lo 0 6 = true := by decide
private theorem checkPow2Lo_ok1 : checkPow2Lo 64 6 = true := by decide
private theorem checkPow2Lo_ok2 : checkPow2Lo 128 6 = true := by decide
private theorem checkPow2Lo_ok3 : checkPow2Lo 192 6 = true := by decide

private theorem loPrefix_range (x : Nat) (hx : x < 256) : applyNetBits loPrefix x ∈ sLoList := by
  by_cases h1 : x < 64
  · simpa using checkPow2Lo_sound 6 0 checkPow2Lo_ok0 x h1
  · by_cases h2 : x < 128
    · have h := checkPow2Lo_sound 6 64 checkPow2Lo_ok1 (x - 64) (by omega)
      have heq : 64 + (x - 64) = x := by omega
      rwa [heq] at h
    · by_cases h3 : x < 192
      · have h := checkPow2Lo_sound 6 128 checkPow2Lo_ok2 (x - 128) (by omega)
        have heq : 128 + (x - 128) = x := by omega
        rwa [heq] at h
      · have h := checkPow2Lo_sound 6 192 checkPow2Lo_ok3 (x - 192) (by omega)
        have heq : 192 + (x - 192) = x := by omega
        rwa [heq] at h

private theorem sLo_lt_256 : ∀ x ∈ sLoList, x < 256 := by decide

private def checkPow2Hi (base : Nat) : Nat → Bool
  | 0 => decide (applyNetBits hiRel base ∈ sHiList)
  | d + 1 => checkPow2Hi base d && checkPow2Hi (base + 2 ^ d) d

private theorem checkPow2Hi_sound :
    ∀ d base : Nat, checkPow2Hi base d = true →
      ∀ k : Nat, k < 2 ^ d → applyNetBits hiRel (base + k) ∈ sHiList
  | 0, base, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkPow2Hi] using of_decide_eq_true h
  | d + 1, base, h, k, hk => by
    simp only [checkPow2Hi, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2Hi_sound d base h.1 k hlt
    · have hsub := checkPow2Hi_sound d (base + 2 ^ d) h.2 (k - 2 ^ d) (by omega)
      have heq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
      rwa [heq] at hsub

private theorem checkPow2Hi_ok0 : checkPow2Hi 0 6 = true := by decide
private theorem checkPow2Hi_ok1 : checkPow2Hi 64 6 = true := by decide

private theorem hiRel_range (x : Nat) (hx : x < 128) : applyNetBits hiRel x ∈ sHiList := by
  by_cases h1 : x < 64
  · simpa using checkPow2Hi_sound 6 0 checkPow2Hi_ok0 x h1
  · have h := checkPow2Hi_sound 6 64 checkPow2Hi_ok1 (x - 64) (by omega)
    have heq : 64 + (x - 64) = x := by omega
    rwa [heq] at h

private def tree1LLLL : NatTree :=
  (.node 8192 (.node 2048 (.node 128 (.node 0 .leaf .leaf) .leaf) (.node 2184
    (.node 2176 .leaf .leaf) .leaf)) (.node 10240 (.node 8352 (.node 8320 .leaf .leaf) .leaf)
    (.node 10368 .leaf .leaf)))
private def tree1LLLR : NatTree :=
  (.node 10888 (.node 10752 (.node 10408 (.node 10400 .leaf .leaf) .leaf) (.node 10880 .leaf .leaf))
    (.node 10922 (.node 10920 (.node 10912 .leaf .leaf) .leaf) (.node 16384 .leaf .leaf)))
private def tree1LLL : NatTree := .node 10376 tree1LLLL tree1LLLR
private def tree1LLRL : NatTree :=
  (.node 18632 (.node 18560 (.node 18432 (.node 16576 .leaf .leaf) .leaf) (.node 18624
    (.node 18568 .leaf .leaf) .leaf)) (.node 19592 (.node 19584 (.node 19456 .leaf .leaf) .leaf)
    (.node 19648 .leaf .leaf)))
private def tree1LLRR : NatTree :=
  (.node 24768 (.node 24704 (.node 24576 (.node 19660 .leaf .leaf) .leaf) (.node 24736 .leaf .leaf))
    (.node 26752 (.node 26624 (.node 24800 .leaf .leaf) .leaf) (.node 26760 .leaf .leaf)))
private def tree1LLR : NatTree := .node 19656 tree1LLRL tree1LLRR
private def tree1LL : NatTree := .node 16512 tree1LLL tree1LLR
private def tree1LRLL : NatTree :=
  (.node 27136 (.node 26824 (.node 26816 (.node 26792 .leaf .leaf) .leaf) (.node 26856
    (.node 26848 .leaf .leaf) .leaf)) (.node 27296 (.node 27272 (.node 27264 .leaf .leaf) .leaf)
    (.node 27304 .leaf .leaf)))
private def tree1LRLR : NatTree :=
  (.node 27370 (.node 27360 (.node 27336 (.node 27328 .leaf .leaf) .leaf) (.node 27368 .leaf .leaf))
    (.node 27784 (.node 27776 (.node 27648 .leaf .leaf) .leaf) (.node 27808 .leaf .leaf)))
private def tree1LRL : NatTree := .node 27306 tree1LRLL tree1LRLR
private def tree1LRRL : NatTree :=
  (.node 27884 (.node 27852 (.node 27848 (.node 27840 .leaf .leaf) .leaf) (.node 27880
    (.node 27872 .leaf .leaf) .leaf)) (.node 28296 (.node 28288 (.node 28160 .leaf .leaf) .leaf)
    (.node 28320 .leaf .leaf)))
private def tree1LRRR : NatTree :=
  (.node 28384 (.node 28360 (.node 28352 (.node 28330 .leaf .leaf) .leaf) (.node 28364 .leaf .leaf))
    (.node 28396 (.node 28394 (.node 28392 .leaf .leaf) .leaf) (.node 28398 .leaf .leaf)))
private def tree1LRR : NatTree := .node 28328 tree1LRRL tree1LRRR
private def tree1LR : NatTree := .node 27816 tree1LRL tree1LRR
private def tree1L : NatTree := .node 26784 tree1LL tree1LR
private def tree1RLLL : NatTree :=
  (.node 30720 (.node 28864 (.node 28832 (.node 28800 .leaf .leaf) .leaf) (.node 28912
    (.node 28896 .leaf .leaf) .leaf)) (.node 30880 (.node 30856 (.node 30848 .leaf .leaf) .leaf)
    (.node 30888 .leaf .leaf)))
private def tree1RLLR : NatTree :=
  (.node 30968 (.node 30952 (.node 30944 (.node 30920 .leaf .leaf) .leaf) (.node 30960 .leaf .leaf))
    (.node 31368 (.node 31360 (.node 31232 .leaf .leaf) .leaf) (.node 31392 .leaf .leaf)))
private def tree1RLL : NatTree := .node 30912 tree1RLLL tree1RLLR
private def tree1RLRL : NatTree :=
  (.node 31466 (.node 31432 (.node 31424 (.node 31402 .leaf .leaf) .leaf) (.node 31464
    (.node 31456 .leaf .leaf) .leaf)) (.node 31482 (.node 31480 (.node 31472 .leaf .leaf) .leaf)
    (.node 31744 .leaf .leaf)))
private def tree1RLRR : NatTree :=
  (.node 31944 (.node 31912 (.node 31904 (.node 31880 .leaf .leaf) .leaf) (.node 31936 .leaf .leaf))
    (.node 31976 (.node 31968 (.node 31948 .leaf .leaf) .leaf) (.node 31980 .leaf .leaf)))
private def tree1RLR : NatTree := .node 31872 tree1RLRL tree1RLRR
private def tree1RL : NatTree := .node 31400 tree1RLL tree1RLR
private def tree1RRLL : NatTree :=
  (.node 32416 (.node 32256 (.node 31996 (.node 31992 .leaf .leaf) .leaf) (.node 32392
    (.node 32384 .leaf .leaf) .leaf)) (.node 32448 (.node 32426 (.node 32424 .leaf .leaf) .leaf)
    (.node 32456 .leaf .leaf)))
private def tree1RRLR : NatTree :=
  (.node 32494 (.node 32490 (.node 32488 (.node 32480 .leaf .leaf) .leaf) (.node 32492 .leaf .leaf))
    (.node 32506 (.node 32504 (.node 32496 .leaf .leaf) .leaf) (.node 32508 .leaf .leaf)))
private def tree1RRL : NatTree := .node 32460 tree1RRLL tree1RRLR
private def tree1RRRL : NatTree :=
  (.node 32682 (.node 32648 (.node 32640 (.node 32512 .leaf .leaf) .leaf) (.node 32680
    (.node 32672 .leaf .leaf) .leaf)) (.node 32716 (.node 32712 (.node 32704 .leaf .leaf) .leaf)
    (.node 32736 .leaf .leaf)))
private def tree1RRRR : NatTree :=
  (.node 32760 (.node 32750 (.node 32748 (.node 32746 .leaf .leaf) .leaf) (.node 32752 .leaf .leaf))
    (.node 32766 (.node 32764 (.node 32762 .leaf .leaf) .leaf) (.node 32767 .leaf .leaf)))
private def tree1RRR : NatTree := .node 32744 tree1RRRL tree1RRRR
private def tree1RR : NatTree := .node 32510 tree1RRL tree1RRR
private def tree1R : NatTree := .node 31984 tree1RL tree1RR
private def tree1 : NatTree := .node 28672 tree1L tree1R
private def tree2LLLL : NatTree :=
  (.node 16544 (.node 16384 (.node 0 .leaf .leaf) (.node 16512 .leaf .leaf)) (.node 19456
    (.node 18432 .leaf .leaf) (.node 24576 .leaf .leaf)))
private def tree2LLLR : NatTree :=
  (.node 24744 (.node 24712 (.node 24704 .leaf .leaf) (.node 24736 .leaf .leaf)) (.node 25216
    (.node 25088 .leaf .leaf) (.node 25224 .leaf .leaf)))
private def tree2LLL : NatTree := .node 24584 tree2LLLL tree2LLLR
private def tree2LLRL : NatTree :=
  (.node 26632 (.node 25512 (.node 25256 .leaf .leaf) (.node 26624 .leaf .leaf)) (.node 26760
    (.node 26752 .leaf .leaf) (.node 26784 .leaf .leaf)))
private def tree2LLRR : NatTree :=
  (.node 27272 (.node 27144 (.node 27136 .leaf .leaf) (.node 27264 .leaf .leaf)) (.node 27304
    (.node 27296 .leaf .leaf) (.node 27328 .leaf .leaf)))
private def tree2LLR : NatTree := .node 26792 tree2LLRL tree2LLRR
private def tree2LL : NatTree := .node 25248 tree2LLL tree2LLR
private def tree2LRLL : NatTree :=
  (.node 27624 (.node 27368 (.node 27360 .leaf .leaf) (.node 27560 .leaf .leaf)) (.node 27656
    (.node 27648 .leaf .leaf) (.node 27776 .leaf .leaf)))
private def tree2LRLR : NatTree :=
  (.node 28168 (.node 27816 (.node 27808 .leaf .leaf) (.node 28160 .leaf .leaf)) (.node 28288
    (.node 28184 .leaf .leaf) (.node 28296 .leaf .leaf)))
private def tree2LRL : NatTree := .node 27784 tree2LRLL tree2LRLR
private def tree2LRRL : NatTree :=
  (.node 28352 (.node 28328 (.node 28320 .leaf .leaf) (.node 28344 .leaf .leaf)) (.node 28376
    (.node 28360 .leaf .leaf) (.node 28384 .leaf .leaf)))
private def tree2LRRR : NatTree :=
  (.node 28664 (.node 28584 (.node 28408 .leaf .leaf) (.node 28648 .leaf .leaf)) (.node 28800
    (.node 28672 .leaf .leaf) (.node 28832 .leaf .leaf)))
private def tree2LRR : NatTree := .node 28392 tree2LRRL tree2LRRR
private def tree2LR : NatTree := .node 28312 tree2LRL tree2LRR
private def tree2L : NatTree := .node 27336 tree2LL tree2LR
private def tree2RLLL : NatTree :=
  (.node 30848 (.node 29360 (.node 29344 .leaf .leaf) (.node 30720 .leaf .leaf)) (.node 30880
    (.node 30856 .leaf .leaf) (.node 30888 .leaf .leaf)))
private def tree2RLLR : NatTree :=
  (.node 31400 (.node 31368 (.node 31360 .leaf .leaf) (.node 31392 .leaf .leaf)) (.node 31416
    (.node 31408 .leaf .leaf) (.node 31424 .leaf .leaf)))
private def tree2RLL : NatTree := .node 31232 tree2RLLL tree2RLLR
private def tree2RLRL : NatTree :=
  (.node 31480 (.node 31464 (.node 31456 .leaf .leaf) (.node 31472 .leaf .leaf)) (.node 31720
    (.node 31656 .leaf .leaf) (.node 31736 .leaf .leaf)))
private def tree2RLRR : NatTree :=
  (.node 31912 (.node 31880 (.node 31872 .leaf .leaf) (.node 31904 .leaf .leaf)) (.node 32384
    (.node 32256 .leaf .leaf) (.node 32392 .leaf .leaf)))
private def tree2RLR : NatTree := .node 31744 tree2RLRL tree2RLRR
private def tree2RL : NatTree := .node 31432 tree2RLL tree2RLR
private def tree2RRLL : NatTree :=
  (.node 32440 (.node 32424 (.node 32416 .leaf .leaf) (.node 32432 .leaf .leaf)) (.node 32448
    (.node 32444 .leaf .leaf) (.node 32456 .leaf .leaf)))
private def tree2RRLR : NatTree :=
  (.node 32504 (.node 32488 (.node 32480 .leaf .leaf) (.node 32496 .leaf .leaf)) (.node 32512
    (.node 32508 .leaf .leaf) (.node 32640 .leaf .leaf)))
private def tree2RRL : NatTree := .node 32472 tree2RRLL tree2RRLR
private def tree2RRRL : NatTree :=
  (.node 32704 (.node 32680 (.node 32672 .leaf .leaf) (.node 32682 .leaf .leaf)) (.node 32728
    (.node 32712 .leaf .leaf) (.node 32736 .leaf .leaf)))
private def tree2RRRR : NatTree :=
  (.node 32762 (.node 32752 (.node 32746 .leaf .leaf) (.node 32760 .leaf .leaf)) (.node 32766
    (.node 32764 .leaf .leaf) (.node 32767 .leaf .leaf)))
private def tree2RRR : NatTree := .node 32744 tree2RRRL tree2RRRR
private def tree2RR : NatTree := .node 32648 tree2RRL tree2RRR
private def tree2R : NatTree := .node 32408 tree2RL tree2RR
private def tree2 : NatTree := .node 29312 tree2L tree2R
private def tree3LLL : NatTree :=
  (.node 25600 (.node 24576 (.node 16384 (.node 0 .leaf .leaf) .leaf) (.node 25088 .leaf .leaf))
    (.node 27136 (.node 26624 .leaf .leaf) (.node 27648 .leaf .leaf)))
private def tree3LLR : NatTree :=
  (.node 28288 (.node 28160 (.node 27808 .leaf .leaf) (.node 28224 .leaf .leaf)) (.node 28352
    (.node 28320 .leaf .leaf) (.node 28384 .leaf .leaf)))
private def tree3LL : NatTree := .node 27776 tree3LLL tree3LLR
private def tree3LRL : NatTree :=
  (.node 31752 (.node 31232 (.node 30720 .leaf .leaf) (.node 31744 .leaf .leaf)) (.node 31880
    (.node 31872 .leaf .leaf) (.node 31904 .leaf .leaf)))
private def tree3LRR : NatTree :=
  (.node 32320 (.node 32264 (.node 32256 .leaf .leaf) (.node 32272 .leaf .leaf)) (.node 32384
    (.node 32328 .leaf .leaf) (.node 32392 .leaf .leaf)))
private def tree3LR : NatTree := .node 31912 tree3LRL tree3LRR
private def tree3L : NatTree := .node 28672 tree3LL tree3LR
private def tree3RLL : NatTree :=
  (.node 32440 (.node 32424 (.node 32416 (.node 32408 .leaf .leaf) .leaf) (.node 32432 .leaf .leaf))
    (.node 32448 (.node 32444 .leaf .leaf) (.node 32456 .leaf .leaf)))
private def tree3RLR : NatTree :=
  (.node 32496 (.node 32480 (.node 32472 .leaf .leaf) (.node 32488 .leaf .leaf)) (.node 32508
    (.node 32504 .leaf .leaf) (.node 32512 .leaf .leaf)))
private def tree3RL : NatTree := .node 32464 tree3RLL tree3RLR
private def tree3RRL : NatTree :=
  (.node 32684 (.node 32672 (.node 32648 .leaf .leaf) (.node 32680 .leaf .leaf)) (.node 32712
    (.node 32704 .leaf .leaf) (.node 32728 .leaf .leaf)))
private def tree3RRR : NatTree :=
  (.node 32760 (.node 32748 (.node 32744 .leaf .leaf) (.node 32752 .leaf .leaf)) (.node 32766
    (.node 32764 .leaf .leaf) (.node 32767 .leaf .leaf)))
private def tree3RR : NatTree := .node 32736 tree3RRL tree3RRR
private def tree3R : NatTree := .node 32640 tree3RL tree3RR
private def tree3 : NatTree := .node 32400 tree3L tree3R
private def tree4LL : NatTree :=
  (.node 30720 (.node 24576 (.node 16384 (.node 0 .leaf .leaf) .leaf) (.node 28672 .leaf .leaf))
    (.node 31232 (.node 30880 (.node 30848 .leaf .leaf) .leaf) (.node 31744 .leaf .leaf)))
private def tree4LR : NatTree :=
  (.node 32256 (.node 31936 (.node 31904 (.node 31872 .leaf .leaf) .leaf) (.node 31968 .leaf .leaf))
    (.node 32328 (.node 32320 .leaf .leaf) (.node 32384 .leaf .leaf)))
private def tree4L : NatTree := .node 31808 tree4LL tree4LR
private def tree4RL : NatTree :=
  (.node 32512 (.node 32480 (.node 32456 (.node 32448 .leaf .leaf) .leaf) (.node 32488 .leaf .leaf))
    (.node 32672 (.node 32640 .leaf .leaf) (.node 32704 .leaf .leaf)))
private def tree4RR : NatTree :=
  (.node 32760 (.node 32744 (.node 32736 (.node 32728 .leaf .leaf) .leaf) (.node 32752 .leaf .leaf))
    (.node 32766 (.node 32764 .leaf .leaf) (.node 32767 .leaf .leaf)))
private def tree4R : NatTree := .node 32712 tree4RL tree4RR
private def tree4 : NatTree := .node 32416 tree4L tree4R
private def tree5L : NatTree :=
  (.node 31232 (.node 24576 (.node 16384 (.node 0 .leaf .leaf) .leaf) (.node 30720
    (.node 28672 .leaf .leaf) .leaf)) (.node 32000 (.node 31744 (.node 31488 .leaf .leaf) .leaf)
    (.node 32384 (.node 32256 .leaf .leaf) .leaf)))
private def tree5R : NatTree :=
  (.node 32752 (.node 32704 (.node 32640 (.node 32576 .leaf .leaf) .leaf) (.node 32744
    (.node 32736 .leaf .leaf) .leaf)) (.node 32766 (.node 32764 (.node 32760 .leaf .leaf) .leaf)
    (.node 32767 .leaf .leaf)))
private def tree5 : NatTree := .node 32512 tree5L tree5R

private theorem cross7_into_tree1 :
    sLoList.all (fun a => sHiList.all (fun b => tree1.mem (applyNetBits cross7 (a + b * 256)))) =
      true := by
  decide

private theorem okSt1_tree1LLLL :
    tree1LLLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LLLR :
    tree1LLLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LLL :
    tree1LLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 10376 tree1LLLL tree1LLLR (by decide)
    okSt1_tree1LLLL okSt1_tree1LLLR
private theorem okSt1_tree1LLRL :
    tree1LLRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LLRR :
    tree1LLRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LLR :
    tree1LLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 19656 tree1LLRL tree1LLRR (by decide)
    okSt1_tree1LLRL okSt1_tree1LLRR
private theorem okSt1_tree1LL : tree1LL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 16512 tree1LLL tree1LLR (by decide)
    okSt1_tree1LLL okSt1_tree1LLR
private theorem okSt1_tree1LRLL :
    tree1LRLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LRLR :
    tree1LRLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LRL :
    tree1LRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 27306 tree1LRLL tree1LRLR (by decide)
    okSt1_tree1LRLL okSt1_tree1LRLR
private theorem okSt1_tree1LRRL :
    tree1LRRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LRRR :
    tree1LRRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1LRR :
    tree1LRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 28328 tree1LRRL tree1LRRR (by decide)
    okSt1_tree1LRRL okSt1_tree1LRRR
private theorem okSt1_tree1LR : tree1LR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 27816 tree1LRL tree1LRR (by decide)
    okSt1_tree1LRL okSt1_tree1LRR
private theorem okSt1_tree1L : tree1L.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 26784 tree1LL tree1LR (by decide)
    okSt1_tree1LL okSt1_tree1LR
private theorem okSt1_tree1RLLL :
    tree1RLLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RLLR :
    tree1RLLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RLL :
    tree1RLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 30912 tree1RLLL tree1RLLR (by decide)
    okSt1_tree1RLLL okSt1_tree1RLLR
private theorem okSt1_tree1RLRL :
    tree1RLRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RLRR :
    tree1RLRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RLR :
    tree1RLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 31872 tree1RLRL tree1RLRR (by decide)
    okSt1_tree1RLRL okSt1_tree1RLRR
private theorem okSt1_tree1RL : tree1RL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 31400 tree1RLL tree1RLR (by decide)
    okSt1_tree1RLL okSt1_tree1RLR
private theorem okSt1_tree1RRLL :
    tree1RRLL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RRLR :
    tree1RRLR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RRL :
    tree1RRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 32460 tree1RRLL tree1RRLR (by decide)
    okSt1_tree1RRLL okSt1_tree1RRLR
private theorem okSt1_tree1RRRL :
    tree1RRRL.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RRRR :
    tree1RRRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true := by decide
private theorem okSt1_tree1RRR :
    tree1RRR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 32744 tree1RRRL tree1RRRR (by decide)
    okSt1_tree1RRRL okSt1_tree1RRRR
private theorem okSt1_tree1RR : tree1RR.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 32510 tree1RRL tree1RRR (by decide)
    okSt1_tree1RRL okSt1_tree1RRR
private theorem okSt1_tree1R : tree1R.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 31984 tree1RL tree1RR (by decide)
    okSt1_tree1RL okSt1_tree1RR
private theorem okSt1_tree1 : tree1.allP (fun x => tree2.mem (applyNetBits stage1 x)) = true :=
  allP_node (fun x => tree2.mem (applyNetBits stage1 x)) 28672 tree1L tree1R (by decide)
    okSt1_tree1L okSt1_tree1R
private theorem okSt2_tree2LLLL :
    tree2LLLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LLLR :
    tree2LLLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LLL :
    tree2LLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 24584 tree2LLLL tree2LLLR (by decide)
    okSt2_tree2LLLL okSt2_tree2LLLR
private theorem okSt2_tree2LLRL :
    tree2LLRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LLRR :
    tree2LLRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LLR :
    tree2LLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 26792 tree2LLRL tree2LLRR (by decide)
    okSt2_tree2LLRL okSt2_tree2LLRR
private theorem okSt2_tree2LL : tree2LL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 25248 tree2LLL tree2LLR (by decide)
    okSt2_tree2LLL okSt2_tree2LLR
private theorem okSt2_tree2LRLL :
    tree2LRLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LRLR :
    tree2LRLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LRL :
    tree2LRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 27784 tree2LRLL tree2LRLR (by decide)
    okSt2_tree2LRLL okSt2_tree2LRLR
private theorem okSt2_tree2LRRL :
    tree2LRRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LRRR :
    tree2LRRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2LRR :
    tree2LRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 28392 tree2LRRL tree2LRRR (by decide)
    okSt2_tree2LRRL okSt2_tree2LRRR
private theorem okSt2_tree2LR : tree2LR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 28312 tree2LRL tree2LRR (by decide)
    okSt2_tree2LRL okSt2_tree2LRR
private theorem okSt2_tree2L : tree2L.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 27336 tree2LL tree2LR (by decide)
    okSt2_tree2LL okSt2_tree2LR
private theorem okSt2_tree2RLLL :
    tree2RLLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RLLR :
    tree2RLLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RLL :
    tree2RLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 31232 tree2RLLL tree2RLLR (by decide)
    okSt2_tree2RLLL okSt2_tree2RLLR
private theorem okSt2_tree2RLRL :
    tree2RLRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RLRR :
    tree2RLRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RLR :
    tree2RLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 31744 tree2RLRL tree2RLRR (by decide)
    okSt2_tree2RLRL okSt2_tree2RLRR
private theorem okSt2_tree2RL : tree2RL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 31432 tree2RLL tree2RLR (by decide)
    okSt2_tree2RLL okSt2_tree2RLR
private theorem okSt2_tree2RRLL :
    tree2RRLL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RRLR :
    tree2RRLR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RRL :
    tree2RRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 32472 tree2RRLL tree2RRLR (by decide)
    okSt2_tree2RRLL okSt2_tree2RRLR
private theorem okSt2_tree2RRRL :
    tree2RRRL.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RRRR :
    tree2RRRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true := by decide
private theorem okSt2_tree2RRR :
    tree2RRR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 32744 tree2RRRL tree2RRRR (by decide)
    okSt2_tree2RRRL okSt2_tree2RRRR
private theorem okSt2_tree2RR : tree2RR.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 32648 tree2RRL tree2RRR (by decide)
    okSt2_tree2RRL okSt2_tree2RRR
private theorem okSt2_tree2R : tree2R.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 32408 tree2RL tree2RR (by decide)
    okSt2_tree2RL okSt2_tree2RR
private theorem okSt2_tree2 : tree2.allP (fun x => tree3.mem (applyNetBits stage2 x)) = true :=
  allP_node (fun x => tree3.mem (applyNetBits stage2 x)) 29312 tree2L tree2R (by decide)
    okSt2_tree2L okSt2_tree2R
private theorem okSt3_tree3LLL :
    tree3LLL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3LLR :
    tree3LLR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3LL : tree3LL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 27776 tree3LLL tree3LLR (by decide)
    okSt3_tree3LLL okSt3_tree3LLR
private theorem okSt3_tree3LRL :
    tree3LRL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3LRR :
    tree3LRR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3LR : tree3LR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 31912 tree3LRL tree3LRR (by decide)
    okSt3_tree3LRL okSt3_tree3LRR
private theorem okSt3_tree3L : tree3L.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 28672 tree3LL tree3LR (by decide)
    okSt3_tree3LL okSt3_tree3LR
private theorem okSt3_tree3RLL :
    tree3RLL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3RLR :
    tree3RLR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3RL : tree3RL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 32464 tree3RLL tree3RLR (by decide)
    okSt3_tree3RLL okSt3_tree3RLR
private theorem okSt3_tree3RRL :
    tree3RRL.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3RRR :
    tree3RRR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true := by decide
private theorem okSt3_tree3RR : tree3RR.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 32736 tree3RRL tree3RRR (by decide)
    okSt3_tree3RRL okSt3_tree3RRR
private theorem okSt3_tree3R : tree3R.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 32640 tree3RL tree3RR (by decide)
    okSt3_tree3RL okSt3_tree3RR
private theorem okSt3_tree3 : tree3.allP (fun x => tree4.mem (applyNetBits stage3 x)) = true :=
  allP_node (fun x => tree4.mem (applyNetBits stage3 x)) 32400 tree3L tree3R (by decide)
    okSt3_tree3L okSt3_tree3R
private theorem okSt4_tree4LL :
    tree4LL.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree4LR :
    tree4LR.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree4L : tree4L.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage4 x)) 31808 tree4LL tree4LR (by decide)
    okSt4_tree4LL okSt4_tree4LR
private theorem okSt4_tree4RL :
    tree4RL.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree4RR :
    tree4RR.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true := by decide
private theorem okSt4_tree4R : tree4R.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage4 x)) 32712 tree4RL tree4RR (by decide)
    okSt4_tree4RL okSt4_tree4RR
private theorem okSt4_tree4 : tree4.allP (fun x => tree5.mem (applyNetBits stage4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits stage4 x)) 32416 tree4L tree4R (by decide)
    okSt4_tree4L okSt4_tree4R
private theorem okSt5_tree5L :
    tree5L.allP (fun x => isSorted15 (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree5R :
    tree5R.allP (fun x => isSorted15 (applyNetBits stage5 x)) = true := by decide
private theorem okSt5_tree5 : tree5.allP (fun x => isSorted15 (applyNetBits stage5 x)) = true :=
  allP_node (fun x => isSorted15 (applyNetBits stage5 x)) 32512 tree5L tree5R (by decide)
    okSt5_tree5L okSt5_tree5R

private theorem net56_sorts_bits (x : Nat) (hx : x < 32768) :
    isSorted15 (applyNetBits net56 x) = true := by
  let lo : Nat := x % 256
  let hi : Nat := x / 256
  have hlo_lt : lo < 256 := Nat.mod_lt x (by decide)
  have hhi_lt : hi < 128 := by omega
  have hx_eq : x = lo + hi * 256 := by omega
  unfold net56
  rw [applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append, hx_eq]
  rw [lo_split_aux loPrefix loPrefix_lt8 lo hi hlo_lt]
  have hlo'_mem : applyNetBits loPrefix lo ∈ sLoList := loPrefix_range lo hlo_lt
  have hlo'_lt : applyNetBits loPrefix lo < 256 := sLo_lt_256 _ hlo'_mem
  rw [hiPrefix_eq_shift, hi_split_aux hiRel hiRel_lt7 (applyNetBits loPrefix lo) hi hlo'_lt]
  have hhi'_mem : applyNetBits hiRel hi ∈ sHiList := hiRel_range hi hhi_lt
  have hrow := List.all_eq_true.mp cross7_into_tree1 _ hlo'_mem
  have hm1 : tree1.mem (applyNetBits cross7
      (applyNetBits loPrefix lo + applyNetBits hiRel hi * 256)) = true :=
    List.all_eq_true.mp hrow _ hhi'_mem
  have hm2 := NatTree.allP_sound _ tree1 okSt1_tree1 _ hm1
  have hm3 := NatTree.allP_sound _ tree2 okSt2_tree2 _ hm2
  have hm4 := NatTree.allP_sound _ tree3 okSt3_tree3 _ hm3
  have hm5 := NatTree.allP_sound _ tree4 okSt4_tree4 _ hm4
  exact NatTree.allP_sound _ tree5 okSt5_tree5 _ hm5

private theorem isSorted15_mono (x : Nat) (h : isSorted15 x = true) :
    ∀ i j : Fin 15, i ≤ j → x.testBit i.val = true → x.testBit j.val = true := by
  have hstep : ∀ d i : Nat, i + d < 15 → x.testBit i = true → x.testBit (i + d) = true := by
    intro d
    induction d with
    | zero => intro i _ hi; simpa using hi
    | succ d ih =>
      intro i hlt hi
      have hmid : x.testBit (i + d) = true := ih i (by omega) hi
      have hk := isSorted15_adj x h (i + d) (by omega) hmid
      simpa [Nat.add_assoc] using hk
  intro i j hij hi
  have hdiff : j.val = i.val + (j.val - i.val) := by omega
  rw [hdiff]
  exact hstep (j.val - i.val) i.val (by omega) hi

private theorem net56_sorts_all (v : Fin 15 → Nat) : Monotone (applyNetwork net56 v) := by
  intro i j hij
  let t : Nat := applyNetwork net56 v i
  let b : Fin 15 → Bool := fun k => geBool t (v k)
  let x : Nat := encode15 b
  have hb_eq : (fun k => geBool t (v k)) = fun k : Fin 15 => x.testBit k.val := by
    funext k
    exact (testBit_encode15 b k).symm
  have hth : (fun k => geBool t (applyNetwork net56 v k)) =
      (fun k => (applyNetBits net56 x).testBit k.val) := by
    rw [applyNet_thresh net56 v t, hb_eq, ← applyNetBits_eq net56 net56_valid x]
  have hi_true : (applyNetBits net56 x).testBit i.val = true := by
    have h1 := congrFun hth i
    have hle : geBool t (applyNetwork net56 v i) = true := (geBool_eq_true t t).mpr (le_refl t)
    rw [← h1]
    exact hle
  have hj_true : (applyNetBits net56 x).testBit j.val = true :=
    isSorted15_mono (applyNetBits net56 x) (net56_sorts_bits x (encode15_lt b)) i j hij hi_true
  have h2 := congrFun hth j
  rw [hj_true] at h2
  exact (geBool_eq_true t (applyNetwork net56 v j)).mp h2

end SortingNetworkSizeFifteenProof

theorem BR.solution : Boundless.Problems.Curated.SortingNetworkSizeFifteen.Upper :=
  ⟨SortingNetworkSizeFifteenProof.net56,
    SortingNetworkSizeFifteenProof.net56_length,
    SortingNetworkSizeFifteenProof.net56_valid,
    SortingNetworkSizeFifteenProof.net56_sorts_all⟩

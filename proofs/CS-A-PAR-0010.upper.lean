import Boundless.Problems.Curated.SortingNetworkDepthEighteen

/-!
# 18-Input Sorting Network of Depth 11

Constructive proof of `Boundless.Problems.Curated.SortingNetworkDepthEighteen.Upper`:
there exists an 18-wire comparator network of depth 11 (11 layers of pairwise disjoint
standard comparators, 87 comparators total) that sorts every input `v : Fin 18 -> Nat`.

Layers 0 through 2 act independently on the lower 9 wires (`0..8`) and the mirror upper
9 wires (`9..17`), each collapsing `512` binary states to `47`. Layer 3 applies the
bitwise cross-half matching `(i, i + 9)` (`i = 0..8`), mapping the `47 * 47 = 2209`
pairs into `1018` states. The remaining seven layers contract the reachable set through
balanced binary search trees (`1018 -> 513 -> 254 -> 140 -> 70 -> 41 -> 28 -> 19`
sorted binary outputs).
-/

namespace SortingNetworkDepthEighteenProof

open Boundless.Problems.Curated.SortingNetworkDepthEighteen

private def mkComp (a b : Nat) (ha : a < 18 := by decide) (hb : b < 18 := by decide) :
    Fin 18 × Fin 18 :=
  (⟨a, ha⟩, ⟨b, hb⟩)

private def layer0Lo : List (Fin 18 × Fin 18) := [ mkComp 0 1, mkComp 2 3, mkComp 4 5, mkComp 6 7 ]
private def layer0Hi : List (Fin 18 × Fin 18) :=
  [ mkComp 16 17, mkComp 14 15, mkComp 12 13, mkComp 10 11 ]
private def layer1Lo : List (Fin 18 × Fin 18) := [ mkComp 0 2, mkComp 1 3, mkComp 4 6, mkComp 7 8 ]
private def layer1Hi : List (Fin 18 × Fin 18) :=
  [ mkComp 15 17, mkComp 14 16, mkComp 11 13, mkComp 9 10 ]
private def layer2Lo : List (Fin 18 × Fin 18) := [ mkComp 0 4, mkComp 1 5, mkComp 2 6, mkComp 3 8 ]
private def layer2Hi : List (Fin 18 × Fin 18) :=
  [ mkComp 13 17, mkComp 12 16, mkComp 11 15, mkComp 9 14 ]

private def layer0 : List (Fin 18 × Fin 18) := layer0Lo ++ layer0Hi
private def layer1 : List (Fin 18 × Fin 18) := layer1Lo ++ layer1Hi
private def layer2 : List (Fin 18 × Fin 18) := layer2Lo ++ layer2Hi
private def layer3 : List (Fin 18 × Fin 18) :=
  [ mkComp 0 9, mkComp 1 10, mkComp 2 11, mkComp 3 12, mkComp 4 13, mkComp 5 14, mkComp 6 15,
    mkComp 7 16, mkComp 8 17 ]
private def layer4 : List (Fin 18 × Fin 18) :=
  [ mkComp 1 2, mkComp 3 9, mkComp 5 12, mkComp 6 7, mkComp 8 14, mkComp 10 11, mkComp 15 16 ]
private def layer5 : List (Fin 18 × Fin 18) :=
  [ mkComp 1 3, mkComp 2 15, mkComp 4 6, mkComp 5 9, mkComp 7 10, mkComp 8 12, mkComp 11 13,
    mkComp 14 16 ]
private def layer6 : List (Fin 18 × Fin 18) :=
  [ mkComp 1 5, mkComp 2 9, mkComp 3 4, mkComp 6 7, mkComp 8 15, mkComp 10 11, mkComp 12 16,
    mkComp 13 14 ]
private def layer7 : List (Fin 18 × Fin 18) :=
  [ mkComp 0 3, mkComp 2 4, mkComp 5 6, mkComp 7 9, mkComp 8 10, mkComp 11 12, mkComp 13 15,
    mkComp 14 17 ]
private def layer8 : List (Fin 18 × Fin 18) :=
  [ mkComp 1 3, mkComp 2 5, mkComp 4 7, mkComp 6 8, mkComp 9 11, mkComp 10 13, mkComp 12 15,
    mkComp 14 16 ]
private def layer9 : List (Fin 18 × Fin 18) :=
  [ mkComp 3 5, mkComp 4 6, mkComp 7 8, mkComp 9 10, mkComp 11 13, mkComp 12 14 ]
private def layer10 : List (Fin 18 × Fin 18) :=
  [ mkComp 0 1, mkComp 2 3, mkComp 4 5, mkComp 6 7, mkComp 8 9, mkComp 10 11, mkComp 12 13,
    mkComp 14 15, mkComp 16 17 ]

private def loFlat : List (Fin 18 × Fin 18) := layer0Lo ++ layer1Lo ++ layer2Lo
private def hiRel : List (Fin 18 × Fin 18) :=
  [ mkComp 7 8, mkComp 5 6, mkComp 3 4, mkComp 1 2, mkComp 6 8, mkComp 5 7, mkComp 2 4, mkComp 0 1,
    mkComp 4 8, mkComp 3 7, mkComp 2 6, mkComp 0 5 ]

private def net11 : List (List (Fin 18 × Fin 18)) :=
  [layer0, layer1, layer2, layer3, layer4, layer5, layer6, layer7, layer8, layer9, layer10]

private theorem net11_length : net11.length ≤ 11 := by
  decide

private theorem net11_layers_valid : ∀ L ∈ net11, IsLayer L := by
  unfold IsLayer Boundless.Problems.Curated.SortingNetworkDepthEighteen.Disjoint
  decide

private def applyCompBool (c : Fin 18 × Fin 18) (v : Fin 18 → Bool) : Fin 18 → Bool :=
  fun k => if k = c.1 then (v c.1 && v c.2) else if k = c.2 then (v c.1 || v c.2) else v k

private def applyNetBool (N : List (Fin 18 × Fin 18)) (v : Fin 18 → Bool) : Fin 18 → Bool :=
  N.foldl (fun w c => applyCompBool c w) v

private def applyLayersBool (Ls : List (List (Fin 18 × Fin 18))) (v : Fin 18 → Bool) :
    Fin 18 → Bool :=
  Ls.foldl (fun w L => applyNetBool L w) v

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

private theorem applyComp_thresh (c : Fin 18 × Fin 18) (v : Fin 18 → Nat) (t : Nat) :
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

private theorem applyLayer_thresh (L : List (Fin 18 × Fin 18)) (v : Fin 18 → Nat) (t : Nat) :
    (fun k => geBool t (applyLayer L v k)) =
      applyNetBool L (fun k => geBool t (v k)) := by
  unfold applyLayer applyNetBool
  induction L generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih (applyComparator c v), applyComp_thresh]

private theorem applyNetwork_thresh (Ls : List (List (Fin 18 × Fin 18))) (v : Fin 18 → Nat)
    (t : Nat) :
    (fun k => geBool t (applyNetwork Ls v k)) =
      applyLayersBool Ls (fun k => geBool t (v k)) := by
  unfold applyNetwork applyLayersBool
  induction Ls generalizing v with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.foldl_cons]
    rw [ih (applyLayer L v), applyLayer_thresh]

private def applyCompBits (c : Fin 18 × Fin 18) (x : Nat) : Nat :=
  if x.testBit c.1.val && !(x.testBit c.2.val) then
    (x ^^^ (1 <<< c.1.val)) ^^^ (1 <<< c.2.val)
  else
    x

private def applyNetBits (N : List (Fin 18 × Fin 18)) (x : Nat) : Nat :=
  N.foldl (fun w c => applyCompBits c w) x

private def applyLayersBits (Ls : List (List (Fin 18 × Fin 18))) (x : Nat) : Nat :=
  Ls.foldl (fun w L => applyNetBits L w) x

private theorem testBit_one_shiftLeft (a k : Nat) :
    (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_applyCompBits (c : Fin 18 × Fin 18) (h : c.1 < c.2) (x : Nat) (k : Fin 18) :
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

private theorem applyNetBits_eq (N : List (Fin 18 × Fin 18)) (hN : ∀ c ∈ N, c.1 < c.2) (x : Nat) :
    (fun k : Fin 18 => (applyNetBits N x).testBit k.val) =
      applyNetBool N (fun k : Fin 18 => x.testBit k.val) := by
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

private theorem applyLayersBits_eq (Ls : List (List (Fin 18 × Fin 18)))
    (hLs : ∀ L ∈ Ls, ∀ c ∈ L, c.1 < c.2) (x : Nat) :
    (fun k : Fin 18 => (applyLayersBits Ls x).testBit k.val) =
      applyLayersBool Ls (fun k : Fin 18 => x.testBit k.val) := by
  unfold applyLayersBits applyLayersBool
  induction Ls generalizing x with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.foldl_cons]
    have hL : ∀ c ∈ L, c.1 < c.2 := hLs L (List.Mem.head ls)
    have hls : ∀ M ∈ ls, ∀ c ∈ M, c.1 < c.2 := fun M hM => hLs M (List.Mem.tail L hM)
    rw [ih hls (applyNetBits L x)]
    congr 1
    exact applyNetBits_eq L hL x

private theorem applyNetBits_append (N1 N2 : List (Fin 18 × Fin 18)) (x : Nat) :
    applyNetBits (N1 ++ N2) x = applyNetBits N2 (applyNetBits N1 x) := by
  unfold applyNetBits
  exact List.foldl_append

private def encode18 (b : Fin 18 → Bool) : Nat :=
  (List.finRange 18).foldl (fun acc i => if b i then acc ||| (1 <<< i.val) else acc) 0

private theorem testBit_encode18_aux (b : Fin 18 → Bool) (l : List (Fin 18)) (acc : Nat)
    (k : Fin 18) :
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

private theorem testBit_encode18 (b : Fin 18 → Bool) (k : Fin 18) :
    (encode18 b).testBit k.val = b k := by
  unfold encode18
  rw [testBit_encode18_aux]
  have hmem : k ∈ List.finRange 18 := List.mem_finRange k
  simp [hmem]

private theorem encode18_lt_aux (b : Fin 18 → Bool) (l : List (Fin 18)) (acc : Nat)
    (hacc : acc < 2 ^ 18) :
    l.foldl (fun a i => if b i then a ||| (1 <<< i.val) else a) acc < 2 ^ 18 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hbx : b x = true
    · simp only [hbx, ↓reduceIte]
      have hx : 1 <<< x.val < 2 ^ 18 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) x.isLt
      exact Nat.or_lt_two_pow hacc hx
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte]
      exact hacc

private theorem encode18_lt (b : Fin 18 → Bool) : encode18 b < 262144 :=
  encode18_lt_aux b (List.finRange 18) 0 (by decide)

private theorem testBit_add_mul512_lt (lo hi j : Nat) (hj : j < 9) :
    (lo + hi * 512).testBit j = lo.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ 9 = 2 ^ j * 2 ^ (9 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hdiv : (lo + hi * 512) / 2 ^ j = lo / 2 ^ j + hi * 2 ^ (9 - j) := by
    have h512 : hi * 512 = (hi * 2 ^ (9 - j)) * 2 ^ j := by
      have : 512 = 2 ^ 9 := by decide
      rw [this, hpow, Nat.mul_comm (2 ^ j) (2 ^ (9 - j)), ← Nat.mul_assoc]
    rw [h512, Nat.add_mul_div_right _ _ hpos]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (9 - j) := by
    have h1 : 9 - j = (8 - j) + 1 := by omega
    rw [h1, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  have hmul2 : hi * (2 * q) = (hi * q) * 2 := by
    rw [Nat.mul_comm 2 q, ← Nat.mul_assoc]
  rw [hmul2, Nat.add_mul_mod_self_right]

private theorem testBit_add_mul512_ge (lo hi j : Nat) (hlo : lo < 512) (hj : 9 ≤ j) :
    (lo + hi * 512).testBit j = hi.testBit (j - 9) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ j = 512 * 2 ^ (j - 9) := by
    have h1 : j = 9 + (j - 9) := by omega
    conv_lhs => rw [h1, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdiv : (lo + hi * 512) / 512 = hi := by omega
  rw [hdiv]

private theorem lo_step_split (c : Fin 18 × Fin 18) (hc : c.1.val < 9 ∧ c.2.val < 9)
    (lo hi : Nat) (hlo : lo < 512) :
    applyCompBits c (lo + hi * 512) = applyCompBits c lo + hi * 512 := by
  have hxor_shift : ∀ (m i : Nat), i < 9 → m < 512 →
      (m + hi * 512) ^^^ (1 <<< i) = (m ^^^ (1 <<< i)) + hi * 512 := by
    intro m i hi9 hm
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hj : j < 9
    · rw [testBit_add_mul512_lt m hi j hj, testBit_add_mul512_lt (m ^^^ (1 <<< i)) hi j hj,
        Nat.testBit_xor, testBit_one_shiftLeft]
    · have hne : i ≠ j := by omega
      have hge : 9 ≤ j := by omega
      have hlt_xor : m ^^^ (1 <<< i) < 2 ^ 9 := by
        have hpow : 1 <<< i < 2 ^ 9 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) hi9
        exact Nat.xor_lt_two_pow hm hpow
      rw [testBit_add_mul512_ge m hi j hm hge,
        testBit_add_mul512_ge (m ^^^ (1 <<< i)) hi j hlt_xor hge]
      simp [hne]
  unfold applyCompBits
  rw [testBit_add_mul512_lt lo hi c.1.val hc.1, testBit_add_mul512_lt lo hi c.2.val hc.2]
  by_cases hcond : (lo.testBit c.1.val && !(lo.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    have hlt1 : lo ^^^ (1 <<< c.1.val) < 2 ^ 9 := by
      have hpow : 1 <<< c.1.val < 2 ^ 9 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hc.1
      exact Nat.xor_lt_two_pow hlo hpow
    rw [hxor_shift lo c.1.val hc.1 hlo, hxor_shift (lo ^^^ (1 <<< c.1.val)) c.2.val hc.2 hlt1]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem lo_step_lt512 (c : Fin 18 × Fin 18) (hc : c.1.val < 9 ∧ c.2.val < 9)
    (lo : Nat) (hlo : lo < 512) : applyCompBits c lo < 512 := by
  unfold applyCompBits
  split_ifs
  · have h1 : 1 <<< c.1.val < 2 ^ 9 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.1
    have h2 : 1 <<< c.2.val < 2 ^ 9 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc.2
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hlo h1) h2
  · exact hlo

private theorem lo_split_aux (N : List (Fin 18 × Fin 18))
    (hN : ∀ c ∈ N, c.1.val < 9 ∧ c.2.val < 9) (lo hi : Nat) (hlo : lo < 512) :
    applyNetBits N (lo + hi * 512) = applyNetBits N lo + hi * 512 := by
  unfold applyNetBits
  induction N generalizing lo with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 9 ∧ d.2.val < 9 := fun d hd => hN d (List.Mem.tail c hd)
    rw [lo_step_split c hc lo hi hlo]
    exact ih hcs (applyCompBits c lo) (lo_step_lt512 c hc lo hlo)

private theorem lo_lt512_aux (N : List (Fin 18 × Fin 18))
    (hN : ∀ c ∈ N, c.1.val < 9 ∧ c.2.val < 9) (lo : Nat) (hlo : lo < 512) :
    applyNetBits N lo < 512 := by
  unfold applyNetBits
  induction N generalizing lo with
  | nil => exact hlo
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 9 ∧ d.2.val < 9 := fun d hd => hN d (List.Mem.tail c hd)
    exact ih hcs (applyCompBits c lo) (lo_step_lt512 c hc lo hlo)

private def shift9 (c : Fin 18 × Fin 18) : Fin 18 × Fin 18 :=
  if h1 : c.1.val + 9 < 18 then
    if h2 : c.2.val + 9 < 18 then (⟨c.1.val + 9, h1⟩, ⟨c.2.val + 9, h2⟩) else c
  else c

private theorem hi_step_split (c : Fin 18 × Fin 18) (hc : c.1.val < 9 ∧ c.2.val < 9)
    (lo hi : Nat) (hlo : lo < 512) :
    applyCompBits (shift9 c) (lo + hi * 512) = lo + applyCompBits c hi * 512 := by
  have hs1 : (shift9 c).1.val = c.1.val + 9 := by
    unfold shift9; simp [show c.1.val + 9 < 18 by omega, show c.2.val + 9 < 18 by omega]
  have hs2 : (shift9 c).2.val = c.2.val + 9 := by
    unfold shift9; simp [show c.1.val + 9 < 18 by omega, show c.2.val + 9 < 18 by omega]
  have hxor_hi : ∀ (m i : Nat),
      (lo + m * 512) ^^^ (1 <<< (i + 9)) = lo + (m ^^^ (1 <<< i)) * 512 := by
    intro m i
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hj : j < 9
    · rw [testBit_add_mul512_lt lo m j hj, testBit_add_mul512_lt lo (m ^^^ (1 <<< i)) j hj]
      have hne : i + 9 ≠ j := by omega
      simp [hne]
    · have hge : 9 ≤ j := by omega
      rw [testBit_add_mul512_ge lo m j hlo hge,
        testBit_add_mul512_ge lo (m ^^^ (1 <<< i)) j hlo hge,
        Nat.testBit_xor, testBit_one_shiftLeft]
      have hiff : (i + 9 = j) ↔ (i = j - 9) := by omega
      simp [hiff]
  unfold applyCompBits
  rw [hs1, hs2,
      testBit_add_mul512_ge lo hi (c.1.val + 9) hlo (by omega),
      testBit_add_mul512_ge lo hi (c.2.val + 9) hlo (by omega)]
  have hsub1 : c.1.val + 9 - 9 = c.1.val := by omega
  have hsub2 : c.2.val + 9 - 9 = c.2.val := by omega
  rw [hsub1, hsub2]
  by_cases hcond : (hi.testBit c.1.val && !(hi.testBit c.2.val)) = true
  · simp only [hcond, ↓reduceIte]
    rw [hxor_hi hi c.1.val, hxor_hi (hi ^^^ (1 <<< c.1.val)) c.2.val]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem hi_split_aux (N : List (Fin 18 × Fin 18))
    (hN : ∀ c ∈ N, c.1.val < 9 ∧ c.2.val < 9) (lo hi : Nat) (hlo : lo < 512) :
    applyNetBits (N.map shift9) (lo + hi * 512) = lo + applyNetBits N hi * 512 := by
  unfold applyNetBits
  induction N generalizing hi with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hc := hN c (List.Mem.head cs)
    have hcs : ∀ d ∈ cs, d.1.val < 9 ∧ d.2.val < 9 := fun d hd => hN d (List.Mem.tail c hd)
    rw [hi_step_split c hc lo hi hlo]
    exact ih hcs (applyCompBits c hi)

private theorem layer0Lo_lt9 : ∀ c ∈ layer0Lo, c.1.val < 9 ∧ c.2.val < 9 := by decide
private theorem layer1Lo_lt9 : ∀ c ∈ layer1Lo, c.1.val < 9 ∧ c.2.val < 9 := by decide
private theorem layer2Lo_lt9 : ∀ c ∈ layer2Lo, c.1.val < 9 ∧ c.2.val < 9 := by decide

private def layer0HiRel : List (Fin 18 × Fin 18) :=
  [ mkComp 7 8, mkComp 5 6, mkComp 3 4, mkComp 1 2 ]
private def layer1HiRel : List (Fin 18 × Fin 18) :=
  [ mkComp 6 8, mkComp 5 7, mkComp 2 4, mkComp 0 1 ]
private def layer2HiRel : List (Fin 18 × Fin 18) :=
  [ mkComp 4 8, mkComp 3 7, mkComp 2 6, mkComp 0 5 ]

private theorem layer0HiRel_lt9 : ∀ c ∈ layer0HiRel, c.1.val < 9 ∧ c.2.val < 9 := by decide
private theorem layer1HiRel_lt9 : ∀ c ∈ layer1HiRel, c.1.val < 9 ∧ c.2.val < 9 := by decide
private theorem layer2HiRel_lt9 : ∀ c ∈ layer2HiRel, c.1.val < 9 ∧ c.2.val < 9 := by decide
private theorem layer0Hi_eq : layer0Hi = layer0HiRel.map shift9 := by decide
private theorem layer1Hi_eq : layer1Hi = layer1HiRel.map shift9 := by decide
private theorem layer2Hi_eq : layer2Hi = layer2HiRel.map shift9 := by decide
private theorem hiRel_eq : hiRel = layer0HiRel ++ layer1HiRel ++ layer2HiRel := by decide

private theorem prefix3_split (lo hi : Nat) (hlo : lo < 512) :
    applyNetBits layer2 (applyNetBits layer1 (applyNetBits layer0 (lo + hi * 512))) =
      applyNetBits loFlat lo + applyNetBits hiRel hi * 512 := by
  unfold layer0 layer1 layer2 loFlat
  rw [hiRel_eq, applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append, applyNetBits_append, applyNetBits_append,
      applyNetBits_append]
  rw [lo_split_aux layer0Lo layer0Lo_lt9 lo hi hlo]
  have hlo1 : applyNetBits layer0Lo lo < 512 := lo_lt512_aux layer0Lo layer0Lo_lt9 lo hlo
  rw [layer0Hi_eq, hi_split_aux layer0HiRel layer0HiRel_lt9 _ hi hlo1]
  rw [lo_split_aux layer1Lo layer1Lo_lt9 _ _ hlo1]
  have hlo2 : applyNetBits layer1Lo (applyNetBits layer0Lo lo) < 512 :=
    lo_lt512_aux layer1Lo layer1Lo_lt9 _ hlo1
  rw [layer1Hi_eq, hi_split_aux layer1HiRel layer1HiRel_lt9 _ _ hlo2]
  rw [lo_split_aux layer2Lo layer2Lo_lt9 _ _ hlo2]
  have hlo3 : applyNetBits layer2Lo (applyNetBits layer1Lo (applyNetBits layer0Lo lo)) < 512 :=
    lo_lt512_aux layer2Lo layer2Lo_lt9 _ hlo2
  rw [layer2Hi_eq, hi_split_aux layer2HiRel layer2HiRel_lt9 _ _ hlo3]

private theorem layer3_eq_and_or (a b : Nat) (ha : a < 512) (hb : b < 512) :
    applyNetBits layer3 (a + b * 512) = (a &&& b) + (a ||| b) * 512 := by
  have hvalid : ∀ c ∈ layer3, c.1 < c.2 := by decide
  have hlt_and : a &&& b < 512 := by
    have h1 : a &&& b < 2 ^ 9 := Nat.and_lt_two_pow a hb
    exact h1
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj18 : j < 18
  · let k : Fin 18 := ⟨j, hj18⟩
    have h1 := congrFun (applyNetBits_eq layer3 hvalid (a + b * 512)) k
    rw [h1]
    have hval : applyNetBool layer3 (fun i : Fin 18 => (a + b * 512).testBit i.val) ⟨j, hj18⟩ =
        if j < 9 then (a.testBit j && b.testBit j)
        else (a.testBit (j - 9) || b.testBit (j - 9)) := by
      match j, hj18 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
      | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ =>
        simp [layer3, mkComp, applyNetBool, applyCompBool,
              testBit_add_mul512_lt a b, testBit_add_mul512_ge a b _ ha]
      | _ + 18, h => exact absurd h (by omega)
    rw [hval]
    by_cases hj9 : j < 9
    · simp only [hj9, ↓reduceIte]
      rw [testBit_add_mul512_lt (a &&& b) (a ||| b) j hj9, Nat.testBit_and]
    · simp only [hj9, ↓reduceIte]
      rw [testBit_add_mul512_ge (a &&& b) (a ||| b) j hlt_and (by omega), Nat.testBit_or]
  · have hge18 : 18 ≤ j := by omega
    have hcomp_hi : ∀ (c : Fin 18 × Fin 18) (x : Nat),
        (applyCompBits c x).testBit j = x.testBit j := by
      intro c x
      unfold applyCompBits
      split_ifs
      · rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft]
        have h1 : c.1.val ≠ j := by omega
        have h2 : c.2.val ≠ j := by omega
        simp [h1, h2]
      · rfl
    have hnet_hi : ∀ (N : List (Fin 18 × Fin 18)) (x : Nat),
        (applyNetBits N x).testBit j = x.testBit j := by
      intro N
      unfold applyNetBits
      induction N with
      | nil => intro x; rfl
      | cons c cs ih =>
        intro x
        simp only [List.foldl_cons]
        rw [ih, hcomp_hi]
    rw [hnet_hi]
    have hlt_in : a + b * 512 < 2 ^ 18 := by omega
    have hlt_out : (a &&& b) + (a ||| b) * 512 < 2 ^ 18 := by
      have hor : a ||| b < 2 ^ 9 := Nat.or_lt_two_pow ha hb
      omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_in (Nat.pow_le_pow_right (by decide) hge18)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_out (Nat.pow_le_pow_right (by decide) hge18))]

private def isSorted18 (x : Nat) : Bool :=
  ((x &&& 131071) &&& (x >>> 1)) == (x &&& 131071)

private theorem isSorted18_adj (x : Nat) (h : isSorted18 x = true) (k : Nat) (hk : k < 17) :
    x.testBit k = true → x.testBit (k + 1) = true := by
  intro hxk
  unfold isSorted18 at h
  have heq : ((x &&& 131071) &&& (x >>> 1)) = (x &&& 131071) := eq_of_beq h
  have hbit := congrArg (fun n => n.testBit k) heq
  simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hbit
  have hmask : (131071 : Nat).testBit k = true := by
    have : (131071 : Nat) = 2 ^ 17 - 1 := by decide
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

private def sHiList : List Nat :=
  [0, 2, 256, 258, 272, 274, 290, 306, 320, 322, 336, 338, 340, 342, 354, 370, 374, 384, 386, 400,
    402, 408, 410, 434, 448, 450, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 496, 498, 499,
    500, 502, 503, 504, 506, 508, 510, 511]

private def sLoTreeLLL : NatTree :=
  (.node 96 (.node 32 (.node 0 .leaf .leaf) .leaf) (.node 264 (.node 256 .leaf .leaf) .leaf))
private def sLoTreeLLR : NatTree :=
  (.node 298 (.node 296 (.node 290 .leaf .leaf) .leaf) (.node 328 (.node 320 .leaf .leaf) .leaf))
private def sLoTreeLL : NatTree := .node 288 sLoTreeLLL sLoTreeLLR
private def sLoTreeLRL : NatTree :=
  (.node 356 (.node 354 (.node 352 .leaf .leaf) .leaf) (.node 360 (.node 358 .leaf .leaf) .leaf))
private def sLoTreeLRR : NatTree :=
  (.node 368 (.node 366 (.node 364 .leaf .leaf) .leaf) (.node 374 (.node 370 .leaf .leaf) .leaf))
private def sLoTreeLR : NatTree := .node 362 sLoTreeLRL sLoTreeLRR
private def sLoTreeL : NatTree := .node 332 sLoTreeLL sLoTreeLR
private def sLoTreeRLL : NatTree :=
  (.node 382 (.node 380 (.node 378 .leaf .leaf) .leaf) (.node 384 (.node 383 .leaf .leaf) .leaf))
private def sLoTreeRLR : NatTree :=
  (.node 426 (.node 424 (.node 416 .leaf .leaf) .leaf) (.node 456 (.node 448 .leaf .leaf) .leaf))
private def sLoTreeRL : NatTree := .node 392 sLoTreeRLL sLoTreeRLR
private def sLoTreeRRL : NatTree :=
  (.node 490 (.node 488 (.node 480 .leaf .leaf) .leaf) (.node 494 (.node 492 .leaf .leaf) .leaf))
private def sLoTreeRRR : NatTree :=
  (.node 508 (.node 506 (.node 504 .leaf .leaf) .leaf) (.node 511 (.node 510 .leaf .leaf) .leaf))
private def sLoTreeRR : NatTree := .node 496 sLoTreeRRL sLoTreeRRR
private def sLoTreeR : NatTree := .node 460 sLoTreeRL sLoTreeRR
private def sLoTree : NatTree := .node 376 sLoTreeL sLoTreeR
private def tree4LLLLLL : NatTree :=
  (.node 131328 (.node 17408 (.node 1024 (.node 0 .leaf .leaf) (.node 16384 .leaf .leaf))
    (.node 50176 (.node 49152 .leaf .leaf) (.node 131072 .leaf .leaf))) (.node 135424 (.node 132352
    (.node 132096 .leaf .leaf) (.node 135168 .leaf .leaf)) (.node 136448 (.node 136192 .leaf .leaf)
    (.node 139264 .leaf .leaf))))
private def tree4LLLLLR : NatTree :=
  (.node 148482 (.node 144640 (.node 140544 (.node 140288 .leaf .leaf) (.node 143616 .leaf .leaf))
    (.node 147712 (.node 147456 .leaf .leaf) (.node 148480 .leaf .leaf))) (.node 148768
    (.node 148736 (.node 148512 .leaf .leaf) (.node 148738 .leaf .leaf)) (.node 151552
    (.node 148770 .leaf .leaf) (.node 151808 .leaf .leaf))))
private def tree4LLLLL : NatTree := .node 139520 tree4LLLLLL tree4LLLLLR
private def tree4LLLLRL : NatTree :=
  (.node 156672 (.node 152864 (.node 152832 (.node 152578 .leaf .leaf) (.node 152834 .leaf .leaf))
    (.node 155648 (.node 152866 .leaf .leaf) (.node 155904 .leaf .leaf))) (.node 156960
    (.node 156928 (.node 156704 .leaf .leaf) (.node 156930 .leaf .leaf)) (.node 160000
    (.node 156962 .leaf .leaf) (.node 161024 .leaf .leaf))))
private def tree4LLLLRR : NatTree :=
  (.node 165184 (.node 164096 (.node 161058 (.node 161056 .leaf .leaf) (.node 163840 .leaf .leaf))
    (.node 164864 (.node 164160 .leaf .leaf) (.node 165120 .leaf .leaf))) (.node 168960
    (.node 168192 (.node 167936 .leaf .leaf) (.node 168256 .leaf .leaf)) (.node 169280
    (.node 169216 .leaf .leaf) (.node 169984 .leaf .leaf))))
private def tree4LLLLR : NatTree := .node 161026 tree4LLLLRL tree4LLLLRR
private def tree4LLLL : NatTree := .node 152576 tree4LLLLL tree4LLLLR
private def tree4LLLRLL : NatTree :=
  (.node 173056 (.node 171328 (.node 171008 (.node 170304 .leaf .leaf) (.node 171264 .leaf .leaf))
    (.node 172288 (.node 172032 .leaf .leaf) (.node 172352 .leaf .leaf))) (.node 174336
    (.node 173376 (.node 173312 .leaf .leaf) (.node 174080 .leaf .leaf)) (.node 175104
    (.node 174400 .leaf .leaf) (.node 175360 .leaf .leaf))))
private def tree4LLLRLR : NatTree :=
  (.node 179456 (.node 177472 (.node 176448 (.node 176384 .leaf .leaf) (.node 177408 .leaf .leaf))
    (.node 178496 (.node 178432 .leaf .leaf) (.node 178500 .leaf .leaf))) (.node 180288
    (.node 179524 (.node 179520 .leaf .leaf) (.node 180224 .leaf .leaf)) (.node 180544
    (.node 180480 .leaf .leaf) (.node 181248 .leaf .leaf))))
private def tree4LLLRL : NatTree := .node 175424 tree4LLLRLL tree4LLLRLR
private def tree4LLLRRL : NatTree :=
  (.node 181568 (.node 181504 (.node 181312 (.node 181280 .leaf .leaf) (.node 181344 .leaf .leaf))
    (.node 181536 (.node 181506 .leaf .leaf) (.node 181538 .leaf .leaf))) (.node 182272
    (.node 181600 (.node 181570 .leaf .leaf) (.node 181602 .leaf .leaf)) (.node 182592
    (.node 182528 .leaf .leaf) (.node 183296 .leaf .leaf))))
private def tree4LLLRRR : NatTree :=
  (.node 183650 (.node 183586 (.node 183554 (.node 183552 .leaf .leaf) (.node 183584 .leaf .leaf))
    (.node 183618 (.node 183616 .leaf .leaf) (.node 183648 .leaf .leaf))) (.node 185344
    (.node 184576 (.node 184320 .leaf .leaf) (.node 184640 .leaf .leaf)) (.node 185600
    (.node 185346 .leaf .leaf) (.node 185602 .leaf .leaf))))
private def tree4LLLRR : NatTree := .node 183298 tree4LLLRRL tree4LLLRRR
private def tree4LLLR : NatTree := .node 181250 tree4LLLRL tree4LLLRR
private def tree4LLL : NatTree := .node 170240 tree4LLLL tree4LLLR
private def tree4LLRLLL : NatTree :=
  (.node 186688 (.node 185696 (.node 185664 (.node 185634 .leaf .leaf) (.node 185666 .leaf .leaf))
    (.node 186368 (.node 185698 .leaf .leaf) (.node 186624 .leaf .leaf))) (.node 187650
    (.node 187394 (.node 187392 .leaf .leaf) (.node 187648 .leaf .leaf)) (.node 187682
    (.node 187680 .leaf .leaf) (.node 187712 .leaf .leaf))))
private def tree4LLRLLR : NatTree :=
  (.node 188752 (.node 188480 (.node 187746 (.node 187744 .leaf .leaf) (.node 188416 .leaf .leaf))
    (.node 188688 (.node 188672 .leaf .leaf) (.node 188736 .leaf .leaf))) (.node 189504
    (.node 189442 (.node 189440 .leaf .leaf) (.node 189472 .leaf .leaf)) (.node 189696
    (.node 189536 .leaf .leaf) (.node 189698 .leaf .leaf))))
private def tree4LLRLL : NatTree := .node 187714 tree4LLRLLL tree4LLRLLR
private def tree4LLRLRL : NatTree :=
  (.node 189776 (.node 189744 (.node 189728 (.node 189714 .leaf .leaf) (.node 189730 .leaf .leaf))
    (.node 189760 (.node 189746 .leaf .leaf) (.node 189762 .leaf .leaf))) (.node 189808
    (.node 189792 (.node 189778 .leaf .leaf) (.node 189794 .leaf .leaf)) (.node 190464
    (.node 189810 .leaf .leaf) (.node 190528 .leaf .leaf))))
private def tree4LLRLRR : NatTree :=
  (.node 191584 (.node 191488 (.node 190788 (.node 190784 .leaf .leaf) (.node 190800 .leaf .leaf))
    (.node 191520 (.node 191490 .leaf .leaf) (.node 191552 .leaf .leaf))) (.node 191762
    (.node 191746 (.node 191744 .leaf .leaf) (.node 191760 .leaf .leaf)) (.node 191778
    (.node 191776 .leaf .leaf) (.node 191794 .leaf .leaf))))
private def tree4LLRLR : NatTree := .node 190720 tree4LLRLRL tree4LLRLRR
private def tree4LLRL : NatTree := .node 189712 tree4LLRLL tree4LLRLR
private def tree4LLRRLL : NatTree :=
  (.node 191840 (.node 191824 (.node 191812 (.node 191810 .leaf .leaf) (.node 191814 .leaf .leaf))
    (.node 191828 (.node 191826 .leaf .leaf) (.node 191830 .leaf .leaf))) (.node 191856
    (.node 191844 (.node 191842 .leaf .leaf) (.node 191846 .leaf .leaf)) (.node 191862
    (.node 191858 .leaf .leaf) (.node 192512 .leaf .leaf))))
private def tree4LLRRLR : NatTree :=
  (.node 193808 (.node 193536 (.node 192832 (.node 192784 .leaf .leaf) (.node 192848 .leaf .leaf))
    (.node 193792 (.node 193538 .leaf .leaf) (.node 193794 .leaf .leaf))) (.node 193840
    (.node 193824 (.node 193810 .leaf .leaf) (.node 193826 .leaf .leaf)) (.node 193856
    (.node 193842 .leaf .leaf) (.node 193858 .leaf .leaf))))
private def tree4LLRRL : NatTree := .node 192768 tree4LLRRLL tree4LLRRLR
private def tree4LLRRRL : NatTree :=
  (.node 194832 (.node 193904 (.node 193888 (.node 193874 .leaf .leaf) (.node 193890 .leaf .leaf))
    (.node 194560 (.node 193906 .leaf .leaf) (.node 194816 .leaf .leaf))) (.node 194900
    (.node 194884 (.node 194880 .leaf .leaf) (.node 194896 .leaf .leaf)) (.node 195586
    (.node 195584 .leaf .leaf) (.node 195840 .leaf .leaf))))
private def tree4LLRRRR : NatTree :=
  (.node 195906 (.node 195874 (.node 195858 (.node 195856 .leaf .leaf) (.node 195872 .leaf .leaf))
    (.node 195890 (.node 195888 .leaf .leaf) (.node 195904 .leaf .leaf))) (.node 195922
    (.node 195910 (.node 195908 .leaf .leaf) (.node 195920 .leaf .leaf)) (.node 195926
    (.node 195924 .leaf .leaf) .leaf)))
private def tree4LLRRR : NatTree := .node 195842 tree4LLRRRL tree4LLRRRR
private def tree4LLRR : NatTree := .node 193872 tree4LLRRL tree4LLRRR
private def tree4LLR : NatTree := .node 191808 tree4LLRL tree4LLRR
private def tree4LL : NatTree := .node 185632 tree4LLL tree4LLR
private def tree4LRLLLL : NatTree :=
  (.node 196096 (.node 195952 (.node 195940 (.node 195938 .leaf .leaf) (.node 195942 .leaf .leaf))
    (.node 195956 (.node 195954 .leaf .leaf) (.node 195958 .leaf .leaf))) (.node 196368
    (.node 196352 (.node 196098 .leaf .leaf) (.node 196354 .leaf .leaf)) (.node 196386
    (.node 196370 .leaf .leaf) (.node 196402 .leaf .leaf))))
private def tree4LRLLLR : NatTree :=
  (.node 196470 (.node 196436 (.node 196432 (.node 196418 .leaf .leaf) (.node 196434 .leaf .leaf))
    (.node 196450 (.node 196438 .leaf .leaf) (.node 196466 .leaf .leaf))) (.node 197632
    (.node 196864 (.node 196608 .leaf .leaf) (.node 196992 .leaf .leaf)) (.node 198016
    (.node 197888 .leaf .leaf) (.node 200704 .leaf .leaf))))
private def tree4LRLLL : NatTree := .node 196416 tree4LRLLLL tree4LRLLLR
private def tree4LRLLRL : NatTree :=
  (.node 205824 (.node 202112 (.node 201728 (.node 201088 .leaf .leaf) (.node 201984 .leaf .leaf))
    (.node 205056 (.node 204800 .leaf .leaf) (.node 205184 .leaf .leaf))) (.node 209152
    (.node 206208 (.node 206080 .leaf .leaf) (.node 208896 .leaf .leaf)) (.node 209280
    (.node 209160 .leaf .leaf) (.node 209288 .leaf .leaf))))
private def tree4LRLLRR : NatTree :=
  (.node 214016 (.node 210312 (.node 210184 (.node 210176 .leaf .leaf) (.node 210304 .leaf .leaf))
    (.node 213248 (.node 212992 .leaf .leaf) (.node 213376 .leaf .leaf))) (.node 214400
    (.node 214274 (.node 214272 .leaf .leaf) (.node 214304 .leaf .leaf)) (.node 217344
    (.node 217088 .leaf .leaf) (.node 217472 .leaf .leaf))))
private def tree4LRLLR : NatTree := .node 209920 tree4LRLLRL tree4LRLLRR
private def tree4LRLL : NatTree := .node 200960 tree4LRLLL tree4LRLLR
private def tree4LRLRLL : NatTree :=
  (.node 221184 (.node 218400 (.node 218368 (.node 218114 .leaf .leaf) (.node 218370 .leaf .leaf))
    (.node 218496 (.node 218402 .leaf .leaf) (.node 218498 .leaf .leaf))) (.node 222240
    (.node 221568 (.node 221440 .leaf .leaf) (.node 222208 .leaf .leaf)) (.node 222466
    (.node 222464 .leaf .leaf) (.node 222496 .leaf .leaf))))
private def tree4LRLRLR : NatTree :=
  (.node 226304 (.node 225536 (.node 222624 (.node 222592 .leaf .leaf) (.node 225280 .leaf .leaf))
    (.node 225664 (.node 225544 .leaf .leaf) (.node 225672 .leaf .leaf))) (.node 226570
    (.node 226562 (.node 226560 .leaf .leaf) (.node 226568 .leaf .leaf)) (.node 226594
    (.node 226592 .leaf .leaf) (.node 226688 .leaf .leaf))))
private def tree4LRLRL : NatTree := .node 222498 tree4LRLRLL tree4LRLRLR
private def tree4LRLRRL : NatTree :=
  (.node 229760 (.node 226722 (.node 226698 (.node 226696 .leaf .leaf) (.node 226720 .leaf .leaf))
    (.node 229632 (.node 229376 .leaf .leaf) (.node 229696 .leaf .leaf))) (.node 230720
    (.node 230400 (.node 229824 .leaf .leaf) (.node 230656 .leaf .leaf)) (.node 230848
    (.node 230784 .leaf .leaf) (.node 233472 .leaf .leaf))))
private def tree4LRLRRR : NatTree :=
  (.node 234944 (.node 234496 (.node 233856 (.node 233792 .leaf .leaf) (.node 233920 .leaf .leaf))
    (.node 234816 (.node 234752 .leaf .leaf) (.node 234880 .leaf .leaf))) (.node 235904
    (.node 235776 (.node 235520 .leaf .leaf) (.node 235840 .leaf .leaf)) (.node 236544
    (.node 235968 .leaf .leaf) (.node 236800 .leaf .leaf))))
private def tree4LRLRR : NatTree := .node 233728 tree4LRLRRL tree4LRLRRR
private def tree4LRLR : NatTree := .node 226690 tree4LRLRL tree4LRLRR
private def tree4LRL : NatTree := .node 218112 tree4LRLL tree4LRLR
private def tree4LRRLLL : NatTree :=
  (.node 238592 (.node 237824 (.node 236992 (.node 236928 .leaf .leaf) (.node 237568 .leaf .leaf))
    (.node 237952 (.node 237888 .leaf .leaf) (.node 238016 .leaf .leaf))) (.node 239040
    (.node 238912 (.node 238848 .leaf .leaf) (.node 238976 .leaf .leaf)) (.node 239872
    (.node 239616 .leaf .leaf) (.node 239936 .leaf .leaf))))
private def tree4LRRLLR : NatTree :=
  (.node 241920 (.node 240960 (.node 240640 (.node 240064 .leaf .leaf) (.node 240896 .leaf .leaf))
    (.node 241088 (.node 241024 .leaf .leaf) (.node 241664 .leaf .leaf))) (.node 242048
    (.node 241984 (.node 241928 .leaf .leaf) (.node 241992 .leaf .leaf)) (.node 242112
    (.node 242056 .leaf .leaf) (.node 242120 .leaf .leaf))))
private def tree4LRRLL : NatTree := .node 240000 tree4LRRLLL tree4LRRLLR
private def tree4LRRLRL : NatTree :=
  (.node 243144 (.node 243016 (.node 242952 (.node 242944 .leaf .leaf) (.node 243008 .leaf .leaf))
    (.node 243080 (.node 243072 .leaf .leaf) (.node 243136 .leaf .leaf))) (.node 244032
    (.node 243968 (.node 243712 .leaf .leaf) (.node 243976 .leaf .leaf)) (.node 244040
    (.node 244036 .leaf .leaf) (.node 244044 .leaf .leaf))))
private def tree4LRRLRR : NatTree :=
  (.node 245000 (.node 244168 (.node 244160 (.node 244104 .leaf .leaf) (.node 244164 .leaf .leaf))
    (.node 244736 (.node 244172 .leaf .leaf) (.node 244992 .leaf .leaf))) (.node 245068
    (.node 245060 (.node 245056 .leaf .leaf) (.node 245064 .leaf .leaf)) (.node 245128
    (.node 245120 .leaf .leaf) (.node 245184 .leaf .leaf))))
private def tree4LRRLR : NatTree := .node 244096 tree4LRRLRL tree4LRRLRR
private def tree4LRRL : NatTree := .node 242688 tree4LRRLL tree4LRRLR
private def tree4LRRRLL : NatTree :=
  (.node 246048 (.node 245792 (.node 245196 (.node 245192 .leaf .leaf) (.node 245760 .leaf .leaf))
    (.node 245856 (.node 245824 .leaf .leaf) (.node 246016 .leaf .leaf))) (.node 246176
    (.node 246112 (.node 246080 .leaf .leaf) (.node 246144 .leaf .leaf)) (.node 246240
    (.node 246208 .leaf .leaf) (.node 246784 .leaf .leaf))))
private def tree4LRRRLR : NatTree :=
  (.node 247106 (.node 247042 (.node 246880 (.node 246848 .leaf .leaf) (.node 247040 .leaf .leaf))
    (.node 247074 (.node 247072 .leaf .leaf) (.node 247104 .leaf .leaf))) (.node 247200
    (.node 247138 (.node 247136 .leaf .leaf) (.node 247168 .leaf .leaf)) (.node 247264
    (.node 247232 .leaf .leaf) (.node 248064 .leaf .leaf))))
private def tree4LRRRL : NatTree := .node 246816 tree4LRRRLL tree4LRRRLR
private def tree4LRRRRL : NatTree :=
  (.node 249856 (.node 249152 (.node 249088 (.node 248160 .leaf .leaf) (.node 249090 .leaf .leaf))
    (.node 249184 (.node 249154 .leaf .leaf) (.node 249186 .leaf .leaf))) (.node 250208
    (.node 250144 (.node 250112 .leaf .leaf) (.node 250176 .leaf .leaf)) (.node 250272
    (.node 250240 .leaf .leaf) (.node 250304 .leaf .leaf))))
private def tree4LRRRRR : NatTree :=
  (.node 251202 (.node 251138 (.node 250882 (.node 250880 .leaf .leaf) (.node 251136 .leaf .leaf))
    (.node 251170 (.node 251168 .leaf .leaf) (.node 251200 .leaf .leaf))) (.node 251266
    (.node 251234 (.node 251232 .leaf .leaf) (.node 251264 .leaf .leaf)) (.node 251298
    (.node 251296 .leaf .leaf) .leaf)))
private def tree4LRRRR : NatTree := .node 250336 tree4LRRRRL tree4LRRRRR
private def tree4LRRR : NatTree := .node 248128 tree4LRRRL tree4LRRRR
private def tree4LRR : NatTree := .node 245188 tree4LRRL tree4LRRR
private def tree4LR : NatTree := .node 236864 tree4LRL tree4LRR
private def tree4L : NatTree := .node 195936 tree4LL tree4LR
private def tree4RLLLLL : NatTree :=
  (.node 252288 (.node 251904 (.node 251360 (.node 251330 .leaf .leaf) (.node 251362 .leaf .leaf))
    (.node 252224 (.node 252160 .leaf .leaf) (.node 252256 .leaf .leaf))) (.node 252930
    (.node 252384 (.node 252352 .leaf .leaf) (.node 252928 .leaf .leaf)) (.node 253186
    (.node 253184 .leaf .leaf) (.node 253216 .leaf .leaf))))
private def tree4RLLLLR : NatTree :=
  (.node 253378 (.node 253282 (.node 253250 (.node 253248 .leaf .leaf) (.node 253280 .leaf .leaf))
    (.node 253314 (.node 253312 .leaf .leaf) (.node 253376 .leaf .leaf))) (.node 253984
    (.node 253410 (.node 253408 .leaf .leaf) (.node 253952 .leaf .leaf)) (.node 254048
    (.node 254016 .leaf .leaf) (.node 254208 .leaf .leaf))))
private def tree4RLLLL : NatTree := .node 253218 tree4RLLLLL tree4RLLLLR
private def tree4RLLLRL : NatTree :=
  (.node 254368 (.node 254304 (.node 254272 (.node 254240 .leaf .leaf) (.node 254288 .leaf .leaf))
    (.node 254336 (.node 254320 .leaf .leaf) (.node 254352 .leaf .leaf))) (.node 254448
    (.node 254416 (.node 254400 .leaf .leaf) (.node 254432 .leaf .leaf)) (.node 255008
    (.node 254976 .leaf .leaf) (.node 255040 .leaf .leaf))))
private def tree4RLLLRR : NatTree :=
  (.node 255282 (.node 255250 (.node 255234 (.node 255232 .leaf .leaf) (.node 255248 .leaf .leaf))
    (.node 255266 (.node 255264 .leaf .leaf) (.node 255280 .leaf .leaf))) (.node 255314
    (.node 255298 (.node 255296 .leaf .leaf) (.node 255312 .leaf .leaf)) (.node 255330
    (.node 255328 .leaf .leaf) (.node 255344 .leaf .leaf))))
private def tree4RLLLR : NatTree := .node 255072 tree4RLLLRL tree4RLLLRR
private def tree4RLLL : NatTree := .node 254224 tree4RLLLL tree4RLLLR
private def tree4RLLRLL : NatTree :=
  (.node 255472 (.node 255408 (.node 255376 (.node 255360 .leaf .leaf) (.node 255392 .leaf .leaf))
    (.node 255440 (.node 255424 .leaf .leaf) (.node 255456 .leaf .leaf))) (.node 255744
    (.node 255520 (.node 255488 .leaf .leaf) (.node 255584 .leaf .leaf)) (.node 255778
    (.node 255776 .leaf .leaf) (.node 255808 .leaf .leaf))))
private def tree4RLLRLR : NatTree :=
  (.node 255984 (.node 255872 (.node 255856 (.node 255842 .leaf .leaf) (.node 255858 .leaf .leaf))
    (.node 255936 (.node 255904 .leaf .leaf) (.node 255968 .leaf .leaf))) (.node 256096
    (.node 256032 (.node 256000 .leaf .leaf) (.node 256064 .leaf .leaf)) (.node 256288
    (.node 256256 .leaf .leaf) (.node 256320 .leaf .leaf))))
private def tree4RLLRL : NatTree := .node 255840 tree4RLLRLL tree4RLLRLR
private def tree4RLLRRL : NatTree :=
  (.node 256464 (.node 256368 (.node 256352 (.node 256336 .leaf .leaf) (.node 256356 .leaf .leaf))
    (.node 256416 (.node 256384 .leaf .leaf) (.node 256448 .leaf .leaf))) (.node 257056
    (.node 256496 (.node 256480 .leaf .leaf) (.node 257024 .leaf .leaf)) (.node 257120
    (.node 257088 .leaf .leaf) (.node 257280 .leaf .leaf))))
private def tree4RLLRRR : NatTree :=
  (.node 257348 (.node 257314 (.node 257298 (.node 257296 .leaf .leaf) (.node 257312 .leaf .leaf))
    (.node 257344 (.node 257330 .leaf .leaf) (.node 257346 .leaf .leaf))) (.node 257364
    (.node 257360 (.node 257350 .leaf .leaf) (.node 257362 .leaf .leaf)) (.node 257376
    (.node 257366 .leaf .leaf) (.node 257378 .leaf .leaf))))
private def tree4RLLRR : NatTree := .node 257282 tree4RLLRRL tree4RLLRRR
private def tree4RLLR : NatTree := .node 256324 tree4RLLRL tree4RLLRR
private def tree4RLL : NatTree := .node 255346 tree4RLLL tree4RLLR
private def tree4RLRLLL : NatTree :=
  (.node 257472 (.node 257396 (.node 257392 (.node 257382 .leaf .leaf) (.node 257394 .leaf .leaf))
    (.node 257408 (.node 257398 .leaf .leaf) (.node 257440 .leaf .leaf))) (.node 257536
    (.node 257504 (.node 257488 .leaf .leaf) (.node 257520 .leaf .leaf)) (.node 257632
    (.node 257568 .leaf .leaf) (.node 257792 .leaf .leaf))))
private def tree4RLRLLR : NatTree :=
  (.node 257906 (.node 257890 (.node 257856 (.node 257826 .leaf .leaf) (.node 257888 .leaf .leaf))
    (.node 257894 (.node 257892 .leaf .leaf) (.node 257904 .leaf .leaf))) (.node 257984
    (.node 257920 (.node 257910 .leaf .leaf) (.node 257952 .leaf .leaf)) (.node 258032
    (.node 258016 .leaf .leaf) (.node 258048 .leaf .leaf))))
private def tree4RLRLL : NatTree := .node 257824 tree4RLRLLL tree4RLRLLR
private def tree4RLRLRL : NatTree :=
  (.node 258344 (.node 258312 (.node 258144 (.node 258112 .leaf .leaf) (.node 258304 .leaf .leaf))
    (.node 258328 (.node 258320 .leaf .leaf) (.node 258336 .leaf .leaf))) (.node 258392
    (.node 258376 (.node 258368 .leaf .leaf) (.node 258384 .leaf .leaf)) (.node 258408
    (.node 258400 .leaf .leaf) (.node 258416 .leaf .leaf))))
private def tree4RLRLRR : NatTree :=
  (.node 258504 (.node 258456 (.node 258440 (.node 258432 .leaf .leaf) (.node 258448 .leaf .leaf))
    (.node 258472 (.node 258464 .leaf .leaf) (.node 258496 .leaf .leaf))) (.node 258536
    (.node 258520 (.node 258512 .leaf .leaf) (.node 258528 .leaf .leaf)) (.node 258552
    (.node 258544 .leaf .leaf) (.node 259072 .leaf .leaf))))
private def tree4RLRLR : NatTree := .node 258424 tree4RLRLRL tree4RLRLRR
private def tree4RLRL : NatTree := .node 258080 tree4RLRLL tree4RLRLR
private def tree4RLRRLL : NatTree :=
  (.node 259344 (.node 259328 (.node 259136 (.node 259104 .leaf .leaf) (.node 259168 .leaf .leaf))
    (.node 259336 (.node 259330 .leaf .leaf) (.node 259338 .leaf .leaf))) (.node 259360
    (.node 259352 (.node 259346 .leaf .leaf) (.node 259354 .leaf .leaf)) (.node 259368
    (.node 259362 .leaf .leaf) (.node 259370 .leaf .leaf))))
private def tree4RLRRLR : NatTree :=
  (.node 259416 (.node 259400 (.node 259392 (.node 259378 .leaf .leaf) (.node 259394 .leaf .leaf))
    (.node 259408 (.node 259402 .leaf .leaf) (.node 259410 .leaf .leaf))) (.node 259432
    (.node 259424 (.node 259418 .leaf .leaf) (.node 259426 .leaf .leaf)) (.node 259440
    (.node 259434 .leaf .leaf) (.node 259442 .leaf .leaf))))
private def tree4RLRRL : NatTree := .node 259376 tree4RLRRLL tree4RLRRLR
private def tree4RLRRRL : NatTree :=
  (.node 259480 (.node 259464 (.node 259456 (.node 259450 .leaf .leaf) (.node 259458 .leaf .leaf))
    (.node 259472 (.node 259466 .leaf .leaf) (.node 259474 .leaf .leaf))) (.node 259496
    (.node 259488 (.node 259482 .leaf .leaf) (.node 259490 .leaf .leaf)) (.node 259504
    (.node 259498 .leaf .leaf) (.node 259506 .leaf .leaf))))
private def tree4RLRRRR : NatTree :=
  (.node 259552 (.node 259536 (.node 259528 (.node 259522 .leaf .leaf) (.node 259530 .leaf .leaf))
    (.node 259544 (.node 259538 .leaf .leaf) (.node 259546 .leaf .leaf))) (.node 259568
    (.node 259560 (.node 259554 .leaf .leaf) (.node 259562 .leaf .leaf)) (.node 259576
    (.node 259570 .leaf .leaf) .leaf)))
private def tree4RLRRR : NatTree := .node 259520 tree4RLRRRL tree4RLRRRR
private def tree4RLRR : NatTree := .node 259448 tree4RLRRL tree4RLRRR
private def tree4RLR : NatTree := .node 259074 tree4RLRL tree4RLRR
private def tree4RL : NatTree := .node 257380 tree4RLL tree4RLR
private def tree4RRLLLL : NatTree :=
  (.node 259954 (.node 259904 (.node 259872 (.node 259840 .leaf .leaf) (.node 259874 .leaf .leaf))
    (.node 259938 (.node 259936 .leaf .leaf) (.node 259952 .leaf .leaf))) (.node 260032
    (.node 260000 (.node 259968 .leaf .leaf) (.node 260002 .leaf .leaf)) (.node 260066
    (.node 260064 .leaf .leaf) (.node 260080 .leaf .leaf))))
private def tree4RRLLLR : NatTree :=
  (.node 260376 (.node 260192 (.node 260128 (.node 260096 .leaf .leaf) (.node 260160 .leaf .leaf))
    (.node 260360 (.node 260352 .leaf .leaf) (.node 260368 .leaf .leaf))) (.node 260420
    (.node 260392 (.node 260384 .leaf .leaf) (.node 260416 .leaf .leaf)) (.node 260428
    (.node 260424 .leaf .leaf) (.node 260432 .leaf .leaf))))
private def tree4RRLLL : NatTree := .node 260082 tree4RRLLLL tree4RRLLLR
private def tree4RRLLRL : NatTree :=
  (.node 260468 (.node 260452 (.node 260444 (.node 260440 .leaf .leaf) (.node 260448 .leaf .leaf))
    (.node 260460 (.node 260456 .leaf .leaf) (.node 260464 .leaf .leaf))) (.node 260488
    (.node 260476 (.node 260472 .leaf .leaf) (.node 260480 .leaf .leaf)) (.node 260504
    (.node 260496 .leaf .leaf) (.node 260512 .leaf .leaf))))
private def tree4RRLLRR : NatTree :=
  (.node 260572 (.node 260556 (.node 260548 (.node 260544 .leaf .leaf) (.node 260552 .leaf .leaf))
    (.node 260564 (.node 260560 .leaf .leaf) (.node 260568 .leaf .leaf))) (.node 260588
    (.node 260580 (.node 260576 .leaf .leaf) (.node 260584 .leaf .leaf)) (.node 260596
    (.node 260592 .leaf .leaf) (.node 260600 .leaf .leaf))))
private def tree4RRLLR : NatTree := .node 260520 tree4RRLLRL tree4RRLLRR
private def tree4RRLL : NatTree := .node 260436 tree4RRLLL tree4RRLLR
private def tree4RRLRLL : NatTree :=
  (.node 261384 (.node 261184 (.node 261122 (.node 261120 .leaf .leaf) (.node 261152 .leaf .leaf))
    (.node 261376 (.node 261216 .leaf .leaf) (.node 261378 .leaf .leaf))) (.node 261400
    (.node 261392 (.node 261386 .leaf .leaf) (.node 261394 .leaf .leaf)) (.node 261408
    (.node 261402 .leaf .leaf) (.node 261410 .leaf .leaf))))
private def tree4RRLRLR : NatTree :=
  (.node 261448 (.node 261440 (.node 261424 (.node 261418 .leaf .leaf) (.node 261426 .leaf .leaf))
    (.node 261444 (.node 261442 .leaf .leaf) (.node 261446 .leaf .leaf))) (.node 261456
    (.node 261452 (.node 261450 .leaf .leaf) (.node 261454 .leaf .leaf)) (.node 261460
    (.node 261458 .leaf .leaf) (.node 261462 .leaf .leaf))))
private def tree4RRLRL : NatTree := .node 261416 tree4RRLRLL tree4RRLRLR
private def tree4RRLRRL : NatTree :=
  (.node 261480 (.node 261472 (.node 261468 (.node 261466 .leaf .leaf) (.node 261470 .leaf .leaf))
    (.node 261476 (.node 261474 .leaf .leaf) (.node 261478 .leaf .leaf))) (.node 261488
    (.node 261484 (.node 261482 .leaf .leaf) (.node 261486 .leaf .leaf)) (.node 261492
    (.node 261490 .leaf .leaf) (.node 261494 .leaf .leaf))))
private def tree4RRLRRR : NatTree :=
  (.node 261520 (.node 261504 (.node 261500 (.node 261498 .leaf .leaf) (.node 261502 .leaf .leaf))
    (.node 261512 (.node 261506 .leaf .leaf) (.node 261514 .leaf .leaf))) (.node 261536
    (.node 261528 (.node 261522 .leaf .leaf) (.node 261530 .leaf .leaf)) (.node 261544
    (.node 261538 .leaf .leaf) .leaf)))
private def tree4RRLRR : NatTree := .node 261496 tree4RRLRRL tree4RRLRRR
private def tree4RRLR : NatTree := .node 261464 tree4RRLRL tree4RRLRR
private def tree4RRL : NatTree := .node 260604 tree4RRLL tree4RRLR
private def tree4RRRLLL : NatTree :=
  (.node 261578 (.node 261570 (.node 261554 (.node 261552 .leaf .leaf) (.node 261568 .leaf .leaf))
    (.node 261574 (.node 261572 .leaf .leaf) (.node 261576 .leaf .leaf))) (.node 261586
    (.node 261582 (.node 261580 .leaf .leaf) (.node 261584 .leaf .leaf)) (.node 261590
    (.node 261588 .leaf .leaf) (.node 261592 .leaf .leaf))))
private def tree4RRRLLR : NatTree :=
  (.node 261610 (.node 261602 (.node 261598 (.node 261596 .leaf .leaf) (.node 261600 .leaf .leaf))
    (.node 261606 (.node 261604 .leaf .leaf) (.node 261608 .leaf .leaf))) (.node 261618
    (.node 261614 (.node 261612 .leaf .leaf) (.node 261616 .leaf .leaf)) (.node 261622
    (.node 261620 .leaf .leaf) (.node 261624 .leaf .leaf))))
private def tree4RRRLL : NatTree := .node 261594 tree4RRRLLL tree4RRRLLR
private def tree4RRRLRL : NatTree :=
  (.node 261890 (.node 261634 (.node 261630 (.node 261628 .leaf .leaf) (.node 261632 .leaf .leaf))
    (.node 261728 (.node 261664 .leaf .leaf) (.node 261888 .leaf .leaf))) (.node 261912
    (.node 261904 (.node 261896 .leaf .leaf) (.node 261906 .leaf .leaf)) (.node 261920
    (.node 261914 .leaf .leaf) (.node 261922 .leaf .leaf))))
private def tree4RRRLRR : NatTree :=
  (.node 261968 (.node 261954 (.node 261938 (.node 261930 .leaf .leaf) (.node 261952 .leaf .leaf))
    (.node 261960 (.node 261956 .leaf .leaf) (.node 261964 .leaf .leaf))) (.node 261976
    (.node 261972 (.node 261970 .leaf .leaf) (.node 261974 .leaf .leaf)) (.node 261980
    (.node 261978 .leaf .leaf) (.node 261982 .leaf .leaf))))
private def tree4RRRLR : NatTree := .node 261928 tree4RRRLRL tree4RRRLRR
private def tree4RRRL : NatTree := .node 261626 tree4RRRLL tree4RRRLR
private def tree4RRRRLL : NatTree :=
  (.node 262000 (.node 261992 (.node 261988 (.node 261986 .leaf .leaf) (.node 261990 .leaf .leaf))
    (.node 261996 (.node 261994 .leaf .leaf) (.node 261998 .leaf .leaf))) (.node 262006
    (.node 262003 (.node 262002 .leaf .leaf) (.node 262004 .leaf .leaf)) (.node 262008
    (.node 262007 .leaf .leaf) (.node 262010 .leaf .leaf))))
private def tree4RRRRLR : NatTree :=
  (.node 262040 (.node 262018 (.node 262015 (.node 262014 .leaf .leaf) (.node 262016 .leaf .leaf))
    (.node 262032 (.node 262024 .leaf .leaf) (.node 262034 .leaf .leaf))) (.node 262056
    (.node 262048 (.node 262042 .leaf .leaf) (.node 262050 .leaf .leaf)) (.node 262066
    (.node 262058 .leaf .leaf) (.node 262080 .leaf .leaf))))
private def tree4RRRRL : NatTree := .node 262012 tree4RRRRLL tree4RRRRLR
private def tree4RRRRRL : NatTree :=
  (.node 262104 (.node 262096 (.node 262088 (.node 262084 .leaf .leaf) (.node 262092 .leaf .leaf))
    (.node 262100 (.node 262098 .leaf .leaf) (.node 262102 .leaf .leaf))) (.node 262112
    (.node 262108 (.node 262106 .leaf .leaf) (.node 262110 .leaf .leaf)) (.node 262116
    (.node 262114 .leaf .leaf) (.node 262118 .leaf .leaf))))
private def tree4RRRRRR : NatTree :=
  (.node 262134 (.node 262128 (.node 262124 (.node 262122 .leaf .leaf) (.node 262126 .leaf .leaf))
    (.node 262131 (.node 262130 .leaf .leaf) (.node 262132 .leaf .leaf))) (.node 262140
    (.node 262136 (.node 262135 .leaf .leaf) (.node 262138 .leaf .leaf)) (.node 262143
    (.node 262142 .leaf .leaf) .leaf)))
private def tree4RRRRR : NatTree := .node 262120 tree4RRRRRL tree4RRRRRR
private def tree4RRRR : NatTree := .node 262082 tree4RRRRL tree4RRRRR
private def tree4RRR : NatTree := .node 261984 tree4RRRL tree4RRRR
private def tree4RR : NatTree := .node 261546 tree4RRL tree4RRR
private def tree4R : NatTree := .node 259578 tree4RL tree4RR
private def tree4 : NatTree := .node 251328 tree4L tree4R
private def tree5LLLLL : NatTree :=
  (.node 135168 (.node 81920 (.node 16384 (.node 2048 (.node 0 .leaf .leaf) .leaf)
    (.node 18432 .leaf .leaf)) (.node 131072 (.node 83968 .leaf .leaf) (.node 133120 .leaf .leaf)))
    (.node 147456 (.node 139264 (.node 137216 .leaf .leaf) (.node 141312 .leaf .leaf)) (.node 149504
    (.node 147712 .leaf .leaf) (.node 149508 .leaf .leaf))))
private def tree5LLLLR : NatTree :=
  (.node 153888 (.node 153600 (.node 151552 (.node 149764 .leaf .leaf) (.node 151808 .leaf .leaf))
    (.node 153856 (.node 153604 .leaf .leaf) (.node 153860 .leaf .leaf))) (.node 157696
    (.node 155648 (.node 153892 .leaf .leaf) (.node 155904 .leaf .leaf)) (.node 157956
    (.node 157952 .leaf .leaf) (.node 159744 .leaf .leaf))))
private def tree5LLLL : NatTree := .node 149760 tree5LLLLL tree5LLLLR
private def tree5LLLRL : NatTree :=
  (.node 200704 (.node 162080 (.node 162048 (.node 161792 .leaf .leaf) (.node 162052 .leaf .leaf))
    (.node 196608 (.node 162084 .leaf .leaf) (.node 198656 .leaf .leaf))) (.node 206848
    (.node 203776 (.node 202752 .leaf .leaf) (.node 204800 .leaf .leaf)) (.node 208896
    (.node 207872 .leaf .leaf) (.node 210944 .leaf .leaf))))
private def tree5LLLRR : NatTree :=
  (.node 215300 (.node 215040 (.node 213248 (.node 213120 .leaf .leaf) (.node 213376 .leaf .leaf))
    (.node 215168 (.node 215044 .leaf .leaf) (.node 215296 .leaf .leaf))) (.node 216068
    (.node 215428 (.node 215424 .leaf .leaf) (.node 216064 .leaf .leaf)) (.node 216324
    (.node 216320 .leaf .leaf) (.node 216448 .leaf .leaf))))
private def tree5LLLR : NatTree := .node 212992 tree5LLLRL tree5LLLRR
private def tree5LLL : NatTree := .node 160000 tree5LLLL tree5LLLR
private def tree5LLRLL : NatTree :=
  (.node 219392 (.node 217472 (.node 217216 (.node 217088 .leaf .leaf) (.node 217344 .leaf .leaf))
    (.node 219140 (.node 219136 .leaf .leaf) (.node 219264 .leaf .leaf))) (.node 219520
    (.node 219424 (.node 219396 .leaf .leaf) (.node 219428 .leaf .leaf)) (.node 219552
    (.node 219524 .leaf .leaf) (.node 219556 .leaf .leaf))))
private def tree5LLRLR : NatTree :=
  (.node 220548 (.node 220420 (.node 220288 (.node 220164 .leaf .leaf) (.node 220416 .leaf .leaf))
    (.node 220452 (.node 220448 .leaf .leaf) (.node 220544 .leaf .leaf))) (.node 221312
    (.node 220580 (.node 220576 .leaf .leaf) (.node 221184 .leaf .leaf)) (.node 221456
    (.node 221440 .leaf .leaf) (.node 221568 .leaf .leaf))))
private def tree5LLRL : NatTree := .node 220160 tree5LLRLL tree5LLRLR
private def tree5LLRRL : NatTree :=
  (.node 223616 (.node 223488 (.node 223236 (.node 223232 .leaf .leaf) (.node 223360 .leaf .leaf))
    (.node 223504 (.node 223492 .leaf .leaf) (.node 223508 .leaf .leaf))) (.node 224256
    (.node 223632 (.node 223620 .leaf .leaf) (.node 223636 .leaf .leaf)) (.node 224384
    (.node 224260 .leaf .leaf) (.node 224512 .leaf .leaf))))
private def tree5LLRRR : NatTree :=
  (.node 224662 (.node 224644 (.node 224532 (.node 224528 .leaf .leaf) (.node 224640 .leaf .leaf))
    (.node 224656 (.node 224646 .leaf .leaf) (.node 224660 .leaf .leaf))) (.node 225552
    (.node 225408 (.node 225280 .leaf .leaf) (.node 225536 .leaf .leaf)) (.node 225680
    (.node 225664 .leaf .leaf) (.node 225792 .leaf .leaf))))
private def tree5LLRR : NatTree := .node 224516 tree5LLRRL tree5LLRRR
private def tree5LLR : NatTree := .node 221584 tree5LLRL tree5LLRR
private def tree5LL : NatTree := .node 216452 tree5LLL tree5LLR
private def tree5LRLLL : NatTree :=
  (.node 227588 (.node 227332 (.node 226176 (.node 226048 .leaf .leaf) (.node 227328 .leaf .leaf))
    (.node 227460 (.node 227456 .leaf .leaf) (.node 227584 .leaf .leaf))) (.node 227620
    (.node 227604 (.node 227600 .leaf .leaf) (.node 227616 .leaf .leaf)) (.node 227636
    (.node 227632 .leaf .leaf) (.node 227712 .leaf .leaf))))
private def tree5LRLLR : NatTree :=
  (.node 227968 (.node 227748 (.node 227732 (.node 227728 .leaf .leaf) (.node 227744 .leaf .leaf))
    (.node 227764 (.node 227760 .leaf .leaf) (.node 227840 .leaf .leaf))) (.node 228228
    (.node 228100 (.node 228096 .leaf .leaf) (.node 228224 .leaf .leaf)) (.node 228356
    (.node 228352 .leaf .leaf) (.node 228480 .leaf .leaf))))
private def tree5LRLL : NatTree := .node 227716 tree5LRLLL tree5LRLLR
private def tree5LRLRL : NatTree :=
  (.node 228660 (.node 228628 (.node 228612 (.node 228608 .leaf .leaf) (.node 228624 .leaf .leaf))
    (.node 228644 (.node 228640 .leaf .leaf) (.node 228656 .leaf .leaf))) (.node 228752
    (.node 228740 (.node 228736 .leaf .leaf) (.node 228742 .leaf .leaf)) (.node 228758
    (.node 228756 .leaf .leaf) (.node 228768 .leaf .leaf))))
private def tree5LRLRR : NatTree :=
  (.node 229124 (.node 228790 (.node 228784 (.node 228774 .leaf .leaf) (.node 228788 .leaf .leaf))
    (.node 228868 (.node 228864 .leaf .leaf) (.node 229120 .leaf .leaf))) (.node 229172
    (.node 229140 (.node 229136 .leaf .leaf) (.node 229156 .leaf .leaf)) (.node 229252
    (.node 229248 .leaf .leaf) (.node 229264 .leaf .leaf))))
private def tree5LRLR : NatTree := .node 228772 tree5LRLRL tree5LRLRR
private def tree5LRL : NatTree := .node 228484 tree5LRLL tree5LRLR
private def tree5LRRLL : NatTree :=
  (.node 235520 (.node 229302 (.node 229284 (.node 229270 .leaf .leaf) (.node 229300 .leaf .leaf))
    (.node 231424 (.node 229376 .leaf .leaf) (.node 233472 .leaf .leaf))) (.node 240640
    (.node 237568 (.node 236544 .leaf .leaf) (.node 239616 .leaf .leaf)) (.node 243712
    (.node 241664 .leaf .leaf) (.node 244736 .leaf .leaf))))
private def tree5LRRLR : NatTree :=
  (.node 248000 (.node 246144 (.node 245952 (.node 245888 .leaf .leaf) (.node 246016 .leaf .leaf))
    (.node 247808 (.node 246208 .leaf .leaf) (.node 247936 .leaf .leaf))) (.node 248196
    (.node 248068 (.node 248064 .leaf .leaf) (.node 248192 .leaf .leaf)) (.node 249088
    (.node 248256 .leaf .leaf) (.node 249092 .leaf .leaf))))
private def tree5LRRL : NatTree := .node 245760 tree5LRRLL tree5LRRLR
private def tree5LRRRL : NatTree :=
  (.node 250272 (.node 250048 (.node 249856 (.node 249220 .leaf .leaf) (.node 249984 .leaf .leaf))
    (.node 250144 (.node 250112 .leaf .leaf) (.node 250240 .leaf .leaf))) (.node 251908
    (.node 250336 (.node 250304 .leaf .leaf) (.node 251904 .leaf .leaf)) (.node 252096
    (.node 252032 .leaf .leaf) (.node 252160 .leaf .leaf))))
private def tree5LRRRR : NatTree :=
  (.node 252356 (.node 252292 (.node 252196 (.node 252192 .leaf .leaf) (.node 252288 .leaf .leaf))
    (.node 252324 (.node 252320 .leaf .leaf) (.node 252352 .leaf .leaf))) (.node 252932
    (.node 252388 (.node 252384 .leaf .leaf) (.node 252928 .leaf .leaf)) (.node 253120
    (.node 253056 .leaf .leaf) (.node 253184 .leaf .leaf))))
private def tree5LRRR : NatTree := .node 252164 tree5LRRRL tree5LRRRR
private def tree5LRR : NatTree := .node 249216 tree5LRRL tree5LRRR
private def tree5LR : NatTree := .node 229268 tree5LRL tree5LRR
private def tree5L : NatTree := .node 225920 tree5LL tree5LR
private def tree5RLLLL : NatTree :=
  (.node 253408 (.node 253344 (.node 253312 (.node 253220 (.node 253216 .leaf .leaf) .leaf)
    (.node 253316 .leaf .leaf)) (.node 253376 (.node 253348 .leaf .leaf)
    (.node 253380 .leaf .leaf))) (.node 254144 (.node 253952 (.node 253412 .leaf .leaf)
    (.node 254080 .leaf .leaf)) (.node 254224 (.node 254208 .leaf .leaf)
    (.node 254336 .leaf .leaf))))
private def tree5RLLLR : NatTree :=
  (.node 256272 (.node 256128 (.node 254416 (.node 254400 .leaf .leaf) (.node 256000 .leaf .leaf))
    (.node 256256 (.node 256192 .leaf .leaf) (.node 256260 .leaf .leaf))) (.node 256400
    (.node 256384 (.node 256276 .leaf .leaf) (.node 256388 .leaf .leaf)) (.node 256448
    (.node 256404 .leaf .leaf) (.node 256464 .leaf .leaf))))
private def tree5RLLL : NatTree := .node 254352 tree5RLLLL tree5RLLLR
private def tree5RLLRL : NatTree :=
  (.node 257284 (.node 257024 (.node 256896 (.node 256768 .leaf .leaf) (.node 256960 .leaf .leaf))
    (.node 257216 (.node 257152 .leaf .leaf) (.node 257280 .leaf .leaf))) (.node 257412
    (.node 257300 (.node 257296 .leaf .leaf) (.node 257408 .leaf .leaf)) (.node 257424
    (.node 257414 .leaf .leaf) (.node 257428 .leaf .leaf))))
private def tree5RLLRR : NatTree :=
  (.node 258080 (.node 257792 (.node 257488 (.node 257472 .leaf .leaf) (.node 257536 .leaf .leaf))
    (.node 257984 (.node 257920 .leaf .leaf) (.node 258048 .leaf .leaf))) (.node 258304
    (.node 258208 (.node 258176 .leaf .leaf) (.node 258240 .leaf .leaf)) (.node 258336
    (.node 258320 .leaf .leaf) (.node 258432 .leaf .leaf))))
private def tree5RLLR : NatTree := .node 257430 tree5RLLRL tree5RLLRR
private def tree5RLL : NatTree := .node 256512 tree5RLLL tree5RLLR
private def tree5RLRLL : NatTree :=
  (.node 258688 (.node 258512 (.node 258480 (.node 258464 .leaf .leaf) (.node 258496 .leaf .leaf))
    (.node 258544 (.node 258528 .leaf .leaf) (.node 258560 .leaf .leaf))) (.node 258848
    (.node 258816 (.node 258752 .leaf .leaf) (.node 258832 .leaf .leaf)) (.node 258960
    (.node 258944 .leaf .leaf) (.node 258976 .leaf .leaf))))
private def tree5RLRLR : NatTree :=
  (.node 260224 (.node 259056 (.node 259024 (.node 259008 .leaf .leaf) (.node 259040 .leaf .leaf))
    (.node 260100 (.node 260096 .leaf .leaf) (.node 260128 .leaf .leaf))) (.node 260292
    (.node 260256 (.node 260228 .leaf .leaf) (.node 260288 .leaf .leaf)) (.node 260356
    (.node 260352 .leaf .leaf) (.node 260368 .leaf .leaf))))
private def tree5RLRL : NatTree := .node 258992 tree5RLRLL tree5RLRLR
private def tree5RLRRL : NatTree :=
  (.node 260500 (.node 260404 (.node 260388 (.node 260384 .leaf .leaf) (.node 260400 .leaf .leaf))
    (.node 260484 (.node 260480 .leaf .leaf) (.node 260496 .leaf .leaf))) (.node 260532
    (.node 260516 (.node 260512 .leaf .leaf) (.node 260528 .leaf .leaf)) (.node 260548
    (.node 260544 .leaf .leaf) (.node 260560 .leaf .leaf))))
private def tree5RLRRR : NatTree :=
  (.node 260800 (.node 260596 (.node 260580 (.node 260576 .leaf .leaf) (.node 260592 .leaf .leaf))
    (.node 260736 (.node 260608 .leaf .leaf) (.node 260740 .leaf .leaf))) (.node 260880
    (.node 260864 (.node 260804 .leaf .leaf) (.node 260868 .leaf .leaf)) (.node 260896
    (.node 260884 .leaf .leaf) (.node 260900 .leaf .leaf))))
private def tree5RLRR : NatTree := .node 260564 tree5RLRRL tree5RLRRR
private def tree5RLR : NatTree := .node 260372 tree5RLRL tree5RLRR
private def tree5RL : NatTree := .node 258448 tree5RLL tree5RLR
private def tree5RRLLL : NatTree :=
  (.node 261056 (.node 261024 (.node 261008 (.node 260996 .leaf .leaf) (.node 261012 .leaf .leaf))
    (.node 261040 (.node 261028 .leaf .leaf) (.node 261044 .leaf .leaf))) (.node 261088
    (.node 261072 (.node 261060 .leaf .leaf) (.node 261076 .leaf .leaf)) (.node 261104
    (.node 261092 .leaf .leaf) (.node 261108 .leaf .leaf))))
private def tree5RRLLR : NatTree :=
  (.node 261376 (.node 261252 (.node 261152 (.node 261124 .leaf .leaf) (.node 261248 .leaf .leaf))
    (.node 261312 (.node 261280 .leaf .leaf) (.node 261316 .leaf .leaf))) (.node 261408
    (.node 261392 (.node 261380 .leaf .leaf) (.node 261396 .leaf .leaf)) (.node 261424
    (.node 261412 .leaf .leaf) (.node 261428 .leaf .leaf))))
private def tree5RRLL : NatTree := .node 261120 tree5RRLLL tree5RRLLR
private def tree5RRLRL : NatTree :=
  (.node 261542 (.node 261524 (.node 261510 (.node 261508 .leaf .leaf) (.node 261520 .leaf .leaf))
    (.node 261536 (.node 261526 .leaf .leaf) (.node 261540 .leaf .leaf))) (.node 261568
    (.node 261556 (.node 261552 .leaf .leaf) (.node 261558 .leaf .leaf)) (.node 261574
    (.node 261572 .leaf .leaf) (.node 261584 .leaf .leaf))))
private def tree5RRLRR : NatTree :=
  (.node 261632 (.node 261606 (.node 261600 (.node 261590 .leaf .leaf) (.node 261604 .leaf .leaf))
    (.node 261620 (.node 261616 .leaf .leaf) (.node 261622 .leaf .leaf))) (.node 261764
    (.node 261664 (.node 261636 .leaf .leaf) (.node 261760 .leaf .leaf)) (.node 261824
    (.node 261792 .leaf .leaf) (.node 261828 .leaf .leaf))))
private def tree5RRLR : NatTree := .node 261588 tree5RRLRL tree5RRLRR
private def tree5RRL : NatTree := .node 261504 tree5RRLL tree5RRLR
private def tree5RRRLL : NatTree :=
  (.node 261924 (.node 261908 (.node 261896 (.node 261892 .leaf .leaf) (.node 261904 .leaf .leaf))
    (.node 261916 (.node 261912 .leaf .leaf) (.node 261920 .leaf .leaf))) (.node 262016
    (.node 261932 (.node 261928 .leaf .leaf) (.node 261940 .leaf .leaf)) (.node 262022
    (.node 262020 .leaf .leaf) (.node 262024 .leaf .leaf))))
private def tree5RRRLR : NatTree :=
  (.node 262052 (.node 262040 (.node 262036 (.node 262032 .leaf .leaf) (.node 262038 .leaf .leaf))
    (.node 262046 (.node 262044 .leaf .leaf) (.node 262048 .leaf .leaf))) (.node 262062
    (.node 262056 (.node 262054 .leaf .leaf) (.node 262060 .leaf .leaf)) (.node 262068
    (.node 262064 .leaf .leaf) (.node 262069 .leaf .leaf))))
private def tree5RRRL : NatTree := .node 262028 tree5RRRLL tree5RRRLR
private def tree5RRRRL : NatTree :=
  (.node 262086 (.node 262078 (.node 262072 (.node 262071 .leaf .leaf) (.node 262076 .leaf .leaf))
    (.node 262080 (.node 262079 .leaf .leaf) (.node 262084 .leaf .leaf))) (.node 262100
    (.node 262092 (.node 262088 .leaf .leaf) (.node 262096 .leaf .leaf)) (.node 262104
    (.node 262102 .leaf .leaf) (.node 262108 .leaf .leaf))))
private def tree5RRRRR : NatTree :=
  (.node 262132 (.node 262120 (.node 262116 (.node 262112 .leaf .leaf) (.node 262118 .leaf .leaf))
    (.node 262126 (.node 262124 .leaf .leaf) (.node 262128 .leaf .leaf))) (.node 262136
    (.node 262134 (.node 262133 .leaf .leaf) (.node 262135 .leaf .leaf)) (.node 262142
    (.node 262140 .leaf .leaf) (.node 262143 .leaf .leaf))))
private def tree5RRRR : NatTree := .node 262110 tree5RRRRL tree5RRRRR
private def tree5RRR : NatTree := .node 262070 tree5RRRL tree5RRRR
private def tree5RR : NatTree := .node 261888 tree5RRL tree5RRR
private def tree5R : NatTree := .node 260992 tree5RL tree5RR
private def tree5 : NatTree := .node 253188 tree5L tree5R
private def tree6LLLL : NatTree :=
  (.node 135168 (.node 73728 (.node 8192 (.node 0 .leaf .leaf) (.node 65536 .leaf .leaf))
    (.node 90112 (.node 81920 .leaf .leaf) (.node 131072 .leaf .leaf))) (.node 196608 (.node 141312
    (.node 139264 .leaf .leaf) (.node 143360 .leaf .leaf)) (.node 200960 (.node 200704 .leaf .leaf)
    (.node 204800 .leaf .leaf))))
private def tree6LLLR : NatTree :=
  (.node 211712 (.node 209664 (.node 208896 (.node 207872 .leaf .leaf) (.node 209152 .leaf .leaf))
    (.node 210944 (.node 209920 .leaf .leaf) (.node 211200 .leaf .leaf))) (.node 217344
    (.node 214016 (.node 212992 .leaf .leaf) (.node 217088 .leaf .leaf)) (.node 218368
    (.node 218112 .leaf .leaf) (.node 221184 .leaf .leaf))))
private def tree6LLL : NatTree := .node 206848 tree6LLLL tree6LLLR
private def tree6LLRL : NatTree :=
  (.node 225792 (.node 225280 (.node 224256 (.node 223232 .leaf .leaf) (.node 224384 .leaf .leaf))
    (.node 225536 (.node 225344 .leaf .leaf) (.node 225600 .leaf .leaf))) (.node 226432
    (.node 226304 (.node 226048 .leaf .leaf) (.node 226368 .leaf .leaf)) (.node 226624
    (.node 226560 .leaf .leaf) (.node 226688 .leaf .leaf))))
private def tree6LLRR : NatTree :=
  (.node 228096 (.node 227392 (.node 227200 (.node 227072 .leaf .leaf) (.node 227328 .leaf .leaf))
    (.node 227648 (.node 227584 .leaf .leaf) (.node 227840 .leaf .leaf))) (.node 228480
    (.node 228352 (.node 228160 .leaf .leaf) (.node 228416 .leaf .leaf)) (.node 228608
    (.node 228544 .leaf .leaf) (.node 228672 .leaf .leaf))))
private def tree6LLR : NatTree := .node 226816 tree6LLRL tree6LLRR
private def tree6LL : NatTree := .node 222208 tree6LLL tree6LLR
private def tree6LRLL : NatTree :=
  (.node 233472 (.node 229184 (.node 228864 (.node 228800 .leaf .leaf) (.node 229120 .leaf .leaf))
    (.node 229312 (.node 229248 .leaf .leaf) (.node 229376 .leaf .leaf))) (.node 241664
    (.node 239616 (.node 237568 .leaf .leaf) (.node 240640 .leaf .leaf)) (.node 242432
    (.node 241920 .leaf .leaf) (.node 242688 .leaf .leaf))))
private def tree6LRLR : NatTree :=
  (.node 250112 (.node 245760 (.node 244480 (.node 243968 .leaf .leaf) (.node 244736 .leaf .leaf))
    (.node 246848 (.node 246784 .leaf .leaf) (.node 249856 .leaf .leaf))) (.node 251136
    (.node 250880 (.node 250624 .leaf .leaf) (.node 250944 .leaf .leaf)) (.node 251648
    (.node 251200 .leaf .leaf) (.node 251712 .leaf .leaf))))
private def tree6LRL : NatTree := .node 243712 tree6LRLL tree6LRLR
private def tree6LRRL : NatTree :=
  (.node 257216 (.node 256512 (.node 255040 (.node 254976 .leaf .leaf) (.node 256000 .leaf .leaf))
    (.node 257088 (.node 257024 .leaf .leaf) (.node 257152 .leaf .leaf))) (.node 258112
    (.node 258048 (.node 257536 .leaf .leaf) (.node 258052 .leaf .leaf)) (.node 258308
    (.node 258304 .leaf .leaf) (.node 258368 .leaf .leaf))))
private def tree6LRRR : NatTree :=
  (.node 259152 (.node 258880 (.node 258820 (.node 258816 .leaf .leaf) (.node 258848 .leaf .leaf))
    (.node 259076 (.node 259072 .leaf .leaf) (.node 259136 .leaf .leaf))) (.node 259328
    (.node 259204 (.node 259200 .leaf .leaf) (.node 259264 .leaf .leaf)) (.node 259392
    (.node 259332 .leaf .leaf) (.node 259396 .leaf .leaf))))
private def tree6LRR : NatTree := .node 258560 tree6LRRL tree6LRRR
private def tree6LR : NatTree := .node 253952 tree6LRL tree6LRR
private def tree6L : NatTree := .node 228736 tree6LL tree6LR
private def tree6RLLL : NatTree :=
  (.node 259844 (.node 259524 (.node 259460 (.node 259456 .leaf .leaf) (.node 259520 .leaf .leaf))
    (.node 259648 (.node 259584 .leaf .leaf) (.node 259840 .leaf .leaf))) (.node 259920
    (.node 259904 (.node 259872 .leaf .leaf) (.node 259908 .leaf .leaf)) (.node 259952
    (.node 259936 .leaf .leaf) (.node 259968 .leaf .leaf))))
private def tree6RLLR : NatTree :=
  (.node 260356 (.node 260100 (.node 260036 (.node 260032 .leaf .leaf) (.node 260096 .leaf .leaf))
    (.node 260164 (.node 260160 .leaf .leaf) (.node 260352 .leaf .leaf))) (.node 260864
    (.node 260420 (.node 260416 .leaf .leaf) (.node 260608 .leaf .leaf)) (.node 260896
    (.node 260868 .leaf .leaf) (.node 260900 .leaf .leaf))))
private def tree6RLL : NatTree := .node 259972 tree6RLLL tree6RLLR
private def tree6RLRL : NatTree :=
  (.node 261252 (.node 261184 (.node 261120 (.node 260932 .leaf .leaf) (.node 261124 .leaf .leaf))
    (.node 261200 (.node 261188 .leaf .leaf) (.node 261248 .leaf .leaf))) (.node 261316
    (.node 261260 (.node 261256 .leaf .leaf) (.node 261312 .leaf .leaf)) (.node 261324
    (.node 261320 .leaf .leaf) (.node 261328 .leaf .leaf))))
private def tree6RLRR : NatTree :=
  (.node 261512 (.node 261456 (.node 261440 (.node 261380 .leaf .leaf) (.node 261444 .leaf .leaf))
    (.node 261504 (.node 261460 .leaf .leaf) (.node 261508 .leaf .leaf))) (.node 261576
    (.node 261568 (.node 261516 .leaf .leaf) (.node 261572 .leaf .leaf)) (.node 261584
    (.node 261580 .leaf .leaf) (.node 261588 .leaf .leaf))))
private def tree6RLR : NatTree := .node 261376 tree6RLRL tree6RLRR
private def tree6RL : NatTree := .node 260928 tree6RLL tree6RLR
private def tree6RRLL : NatTree :=
  (.node 261792 (.node 261696 (.node 261636 (.node 261632 .leaf .leaf) (.node 261664 .leaf .leaf))
    (.node 261760 (.node 261700 .leaf .leaf) (.node 261764 .leaf .leaf))) (.node 261892
    (.node 261828 (.node 261824 .leaf .leaf) (.node 261888 .leaf .leaf)) (.node 261920
    (.node 261896 .leaf .leaf) (.node 261924 .leaf .leaf))))
private def tree6RRLR : NatTree :=
  (.node 261984 (.node 261960 (.node 261952 (.node 261932 .leaf .leaf) (.node 261956 .leaf .leaf))
    (.node 261968 (.node 261964 .leaf .leaf) (.node 261972 .leaf .leaf))) (.node 262016
    (.node 262000 (.node 261988 .leaf .leaf) (.node 262004 .leaf .leaf)) (.node 262024
    (.node 262020 .leaf .leaf) (.node 262028 .leaf .leaf))))
private def tree6RRL : NatTree := .node 261928 tree6RRLL tree6RRLR
private def tree6RRRL : NatTree :=
  (.node 262092 (.node 262062 (.node 262056 (.node 262052 .leaf .leaf) (.node 262060 .leaf .leaf))
    (.node 262084 (.node 262080 .leaf .leaf) (.node 262088 .leaf .leaf))) (.node 262104
    (.node 262096 (.node 262094 .leaf .leaf) (.node 262100 .leaf .leaf)) (.node 262110
    (.node 262108 .leaf .leaf) (.node 262112 .leaf .leaf))))
private def tree6RRRR : NatTree :=
  (.node 262132 (.node 262125 (.node 262120 (.node 262117 .leaf .leaf) (.node 262124 .leaf .leaf))
    (.node 262127 (.node 262126 .leaf .leaf) (.node 262128 .leaf .leaf))) (.node 262141
    (.node 262136 (.node 262133 .leaf .leaf) (.node 262140 .leaf .leaf)) (.node 262143
    (.node 262142 .leaf .leaf) .leaf)))
private def tree6RRR : NatTree := .node 262116 tree6RRRL tree6RRRR
private def tree6RR : NatTree := .node 262048 tree6RRL tree6RRR
private def tree6R : NatTree := .node 261596 tree6RL tree6RR
private def tree6 : NatTree := .node 259408 tree6L tree6R
private def tree7LLLL : NatTree :=
  (.node 90112 (.node 65536 (.node 16384 (.node 0 .leaf .leaf) .leaf) (.node 81920 .leaf .leaf))
    (.node 147456 (.node 131072 .leaf .leaf) (.node 149504 .leaf .leaf)))
private def tree7LLLR : NatTree :=
  (.node 217088 (.node 215040 (.node 212992 (.node 200704 .leaf .leaf) .leaf)
    (.node 216064 .leaf .leaf)) (.node 221184 (.node 219136 .leaf .leaf)
    (.node 223232 .leaf .leaf)))
private def tree7LLL : NatTree := .node 196608 tree7LLLL tree7LLLR
private def tree7LLRL : NatTree :=
  (.node 227328 (.node 225408 (.node 225280 (.node 224384 .leaf .leaf) .leaf)
    (.node 225792 .leaf .leaf)) (.node 227840 (.node 227456 .leaf .leaf)
    (.node 228352 .leaf .leaf)))
private def tree7LLRR : NatTree :=
  (.node 245760 (.node 229376 (.node 228864 (.node 228544 .leaf .leaf) .leaf)
    (.node 233472 .leaf .leaf)) (.node 247936 (.node 247808 .leaf .leaf)
    (.node 248832 .leaf .leaf)))
private def tree7LLR : NatTree := .node 228480 tree7LLRL tree7LLRR
private def tree7LL : NatTree := .node 224256 tree7LLL tree7LLR
private def tree7LRLL : NatTree :=
  (.node 252032 (.node 250624 (.node 250368 (.node 250112 .leaf .leaf) .leaf)
    (.node 251904 .leaf .leaf)) (.node 252288 (.node 252160 .leaf .leaf)
    (.node 252416 .leaf .leaf)))
private def tree7LRLR : NatTree :=
  (.node 256128 (.node 253952 (.node 252928 (.node 252800 .leaf .leaf) .leaf)
    (.node 256000 .leaf .leaf)) (.node 257024 (.node 256512 .leaf .leaf)
    (.node 257152 .leaf .leaf)))
private def tree7LRL : NatTree := .node 252672 tree7LRLL tree7LRLR
private def tree7LRR : NatTree :=
  (.node 258848 (.node 258432 (.node 258176 (.node 258048 (.node 257536 .leaf .leaf) .leaf)
    (.node 258304 .leaf .leaf)) (.node 258816 (.node 258560 .leaf .leaf)
    (.node 258820 .leaf .leaf))) (.node 260240 (.node 260096 (.node 258944 .leaf .leaf)
    (.node 260224 .leaf .leaf)) (.node 260352 (.node 260288 .leaf .leaf)
    (.node 260480 .leaf .leaf))))
private def tree7LR : NatTree := .node 257216 tree7LRL tree7LRR
private def tree7L : NatTree := .node 249856 tree7LL tree7LR
private def tree7RLLL : NatTree :=
  (.node 260868 (.node 260736 (.node 260608 (.node 260544 .leaf .leaf) .leaf)
    (.node 260864 .leaf .leaf)) (.node 260900 (.node 260896 .leaf .leaf)
    (.node 260992 .leaf .leaf)))
private def tree7RLLR : NatTree :=
  (.node 261060 (.node 261040 (.node 261024 (.node 261008 .leaf .leaf) .leaf)
    (.node 261056 .leaf .leaf)) (.node 261248 (.node 261120 .leaf .leaf)
    (.node 261264 .leaf .leaf)))
private def tree7RLL : NatTree := .node 260996 tree7RLLL tree7RLLR
private def tree7RLR : NatTree :=
  (.node 261664 (.node 261568 (.node 261504 (.node 261376 (.node 261328 .leaf .leaf) .leaf)
    (.node 261520 .leaf .leaf)) (.node 261632 (.node 261584 .leaf .leaf)
    (.node 261636 .leaf .leaf))) (.node 261792 (.node 261764 (.node 261760 .leaf .leaf)
    (.node 261776 .leaf .leaf)) (.node 261828 (.node 261824 .leaf .leaf)
    (.node 261840 .leaf .leaf))))
private def tree7RL : NatTree := .node 261312 tree7RLL tree7RLR
private def tree7RRLL : NatTree :=
  (.node 261936 (.node 261920 (.node 261904 (.node 261892 .leaf .leaf) .leaf)
    (.node 261924 .leaf .leaf)) (.node 262016 (.node 261940 .leaf .leaf)
    (.node 262020 .leaf .leaf)))
private def tree7RRLR : NatTree :=
  (.node 262068 (.node 262052 (.node 262048 (.node 262036 .leaf .leaf) .leaf)
    (.node 262064 .leaf .leaf)) (.node 262080 (.node 262070 .leaf .leaf)
    (.node 262084 .leaf .leaf)))
private def tree7RRL : NatTree := .node 262032 tree7RRLL tree7RRLR
private def tree7RRR : NatTree :=
  (.node 262133 (.node 262116 (.node 262108 (.node 262104 (.node 262100 .leaf .leaf) .leaf)
    (.node 262112 .leaf .leaf)) (.node 262128 (.node 262117 .leaf .leaf)
    (.node 262132 .leaf .leaf))) (.node 262140 (.node 262135 (.node 262134 .leaf .leaf)
    (.node 262136 .leaf .leaf)) (.node 262142 (.node 262141 .leaf .leaf)
    (.node 262143 .leaf .leaf))))
private def tree7RR : NatTree := .node 262096 tree7RRL tree7RRR
private def tree7R : NatTree := .node 261888 tree7RL tree7RR
private def tree7 : NatTree := .node 260496 tree7L tree7R
private def tree8LLL : NatTree :=
  (.node 151552 (.node 131072 (.node 65536 (.node 0 .leaf .leaf) .leaf) (.node 147456 .leaf .leaf))
    (.node 200704 (.node 196608 .leaf .leaf) (.node 212992 .leaf .leaf)))
private def tree8LLR : NatTree :=
  (.node 245760 (.node 229376 (.node 219136 (.node 218112 .leaf .leaf) .leaf)
    (.node 233472 .leaf .leaf)) (.node 250368 (.node 249856 .leaf .leaf)
    (.node 250880 .leaf .leaf)))
private def tree8LL : NatTree := .node 217088 tree8LLL tree8LLR
private def tree8LRL : NatTree :=
  (.node 253504 (.node 252928 (.node 252416 (.node 251904 .leaf .leaf) .leaf)
    (.node 253440 .leaf .leaf)) (.node 253952 (.node 253568 .leaf .leaf)
    (.node 258048 .leaf .leaf)))
private def tree8LRR : NatTree :=
  (.node 259712 (.node 259600 (.node 259584 (.node 259072 .leaf .leaf) .leaf)
    (.node 259648 .leaf .leaf)) (.node 260608 (.node 260096 .leaf .leaf)
    (.node 260624 .leaf .leaf)))
private def tree8LR : NatTree := .node 258560 tree8LRL tree8LRR
private def tree8L : NatTree := .node 251392 tree8LL tree8LR
private def tree8RLL : NatTree :=
  (.node 261648 (.node 261376 (.node 261120 (.node 260736 .leaf .leaf) .leaf)
    (.node 261632 .leaf .leaf)) (.node 261712 (.node 261696 .leaf .leaf)
    (.node 261760 .leaf .leaf)))
private def tree8RLR : NatTree :=
  (.node 261952 (.node 261888 (.node 261840 (.node 261824 .leaf .leaf) .leaf)
    (.node 261904 .leaf .leaf)) (.node 261972 (.node 261968 .leaf .leaf)
    (.node 262016 .leaf .leaf)))
private def tree8RL : NatTree := .node 261776 tree8RLL tree8RLR
private def tree8RR : NatTree :=
  (.node 262128 (.node 262102 (.node 262096 (.node 262080 (.node 262036 .leaf .leaf) .leaf)
    (.node 262100 .leaf .leaf)) (.node 262108 (.node 262104 .leaf .leaf)
    (.node 262112 .leaf .leaf))) (.node 262140 (.node 262134 (.node 262132 .leaf .leaf)
    (.node 262136 .leaf .leaf)) (.node 262142 (.node 262141 .leaf .leaf)
    (.node 262143 .leaf .leaf))))
private def tree8R : NatTree := .node 262032 tree8RL tree8RR
private def tree8 : NatTree := .node 260672 tree8L tree8R
private def tree9LL : NatTree :=
  (.node 229376 (.node 131072 (.node 65536 (.node 0 .leaf .leaf) .leaf) (.node 212992
    (.node 196608 .leaf .leaf) .leaf)) (.node 247808 (.node 245760 (.node 233472 .leaf .leaf) .leaf)
    (.node 249856 .leaf .leaf)))
private def tree9LR : NatTree :=
  (.node 260096 (.node 258048 (.node 253952 (.node 252416 .leaf .leaf) .leaf)
    (.node 259072 .leaf .leaf)) (.node 260864 (.node 260736 (.node 260608 .leaf .leaf) .leaf)
    (.node 261120 .leaf .leaf)))
private def tree9L : NatTree := .node 251904 tree9LL tree9LR
private def tree9RL : NatTree :=
  (.node 261952 (.node 261760 (.node 261632 (.node 261376 .leaf .leaf) .leaf) (.node 261888
    (.node 261776 .leaf .leaf) .leaf)) (.node 262064 (.node 262032 (.node 262016 .leaf .leaf) .leaf)
    (.node 262080 .leaf .leaf)))
private def tree9RR : NatTree :=
  (.node 262136 (.node 262128 (.node 262112 (.node 262104 .leaf .leaf) .leaf)
    (.node 262132 .leaf .leaf)) (.node 262142 (.node 262141 (.node 262140 .leaf .leaf) .leaf)
    (.node 262143 .leaf .leaf)))
private def tree9R : NatTree := .node 262096 tree9RL tree9RR
private def tree9 : NatTree := .node 261248 tree9L tree9R
private def tree10L : NatTree :=
  (.node 249856 (.node 196608 (.node 65536 (.node 0 .leaf .leaf) (.node 131072 .leaf .leaf))
    (.node 229376 (.node 212992 .leaf .leaf) (.node 245760 .leaf .leaf))) (.node 260096
    (.node 258048 (.node 253952 .leaf .leaf) (.node 259072 .leaf .leaf)) (.node 261376
    (.node 261120 .leaf .leaf) .leaf)))
private def tree10R : NatTree :=
  (.node 262128 (.node 262080 (.node 261952 (.node 261888 .leaf .leaf) (.node 262016 .leaf .leaf))
    (.node 262112 (.node 262096 .leaf .leaf) .leaf)) (.node 262141 (.node 262136
    (.node 262132 .leaf .leaf) (.node 262140 .leaf .leaf)) (.node 262143
    (.node 262142 .leaf .leaf) .leaf)))
private def tree10 : NatTree := .node 261632 tree10L tree10R

private def checkPow2Lo (base : Nat) : Nat → Bool
  | 0 => sLoTree.mem (applyNetBits loFlat base)
  | d + 1 => checkPow2Lo base d && checkPow2Lo (base + 2 ^ d) d

private theorem checkPow2Lo_sound :
    ∀ d base : Nat, checkPow2Lo base d = true →
      ∀ k : Nat, k < 2 ^ d → sLoTree.mem (applyNetBits loFlat (base + k)) = true
  | 0, base, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkPow2Lo] using h
  | d + 1, base, h, k, hk => by
    simp only [checkPow2Lo, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2Lo_sound d base h.1 k hlt
    · have hsub := checkPow2Lo_sound d (base + 2 ^ d) h.2 (k - 2 ^ d) (by omega)
      have heq : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
      rwa [heq] at hsub

private theorem checkPow2Lo_0 : checkPow2Lo 0 7 = true := by decide
private theorem checkPow2Lo_1 : checkPow2Lo 128 7 = true := by decide
private theorem checkPow2Lo_2 : checkPow2Lo 256 7 = true := by decide
private theorem checkPow2Lo_3 : checkPow2Lo 384 7 = true := by decide

private theorem loFlat_range (x : Nat) (hx : x < 512) :
    sLoTree.mem (applyNetBits loFlat x) = true := by
  by_cases h1 : x < 128
  · simpa using checkPow2Lo_sound 7 0 checkPow2Lo_0 x h1
  · by_cases h2 : x < 256
    · have h := checkPow2Lo_sound 7 128 checkPow2Lo_1 (x - 128) (by omega)
      have heq : 128 + (x - 128) = x := by omega
      rwa [heq] at h
    · by_cases h3 : x < 384
      · have h := checkPow2Lo_sound 7 256 checkPow2Lo_2 (x - 256) (by omega)
        have heq : 256 + (x - 256) = x := by omega
        rwa [heq] at h
      · have h := checkPow2Lo_sound 7 384 checkPow2Lo_3 (x - 384) (by omega)
        have heq : 384 + (x - 384) = x := by omega
        rwa [heq] at h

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

private theorem checkPow2Hi_0 : checkPow2Hi 0 7 = true := by decide
private theorem checkPow2Hi_1 : checkPow2Hi 128 7 = true := by decide
private theorem checkPow2Hi_2 : checkPow2Hi 256 7 = true := by decide
private theorem checkPow2Hi_3 : checkPow2Hi 384 7 = true := by decide

private theorem hiRel_range (x : Nat) (hx : x < 512) : applyNetBits hiRel x ∈ sHiList := by
  by_cases h1 : x < 128
  · simpa using checkPow2Hi_sound 7 0 checkPow2Hi_0 x h1
  · by_cases h2 : x < 256
    · have h := checkPow2Hi_sound 7 128 checkPow2Hi_1 (x - 128) (by omega)
      have heq : 128 + (x - 128) = x := by omega
      rwa [heq] at h
    · by_cases h3 : x < 384
      · have h := checkPow2Hi_sound 7 256 checkPow2Hi_2 (x - 256) (by omega)
        have heq : 256 + (x - 256) = x := by omega
        rwa [heq] at h
      · have h := checkPow2Hi_sound 7 384 checkPow2Hi_3 (x - 384) (by omega)
        have heq : 384 + (x - 384) = x := by omega
        rwa [heq] at h

private theorem sLo_lt_512 : sLoTree.allP (fun x => decide (x < 512)) = true := by decide
private theorem sHi_lt_512 : ∀ x ∈ sHiList, x < 512 := by decide

private theorem okCross9_sLoTreeLLL :
    sLoTreeLLL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeLLR :
    sLoTreeLLR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeLL :
    sLoTreeLL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 288 sLoTreeLLL
    sLoTreeLLR (by decide) okCross9_sLoTreeLLL okCross9_sLoTreeLLR
private theorem okCross9_sLoTreeLRL :
    sLoTreeLRL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeLRR :
    sLoTreeLRR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeLR :
    sLoTreeLR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 362 sLoTreeLRL
    sLoTreeLRR (by decide) okCross9_sLoTreeLRL okCross9_sLoTreeLRR
private theorem okCross9_sLoTreeL :
    sLoTreeL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 332 sLoTreeLL
    sLoTreeLR (by decide) okCross9_sLoTreeLL okCross9_sLoTreeLR
private theorem okCross9_sLoTreeRLL :
    sLoTreeRLL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeRLR :
    sLoTreeRLR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeRL :
    sLoTreeRL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 392 sLoTreeRLL
    sLoTreeRLR (by decide) okCross9_sLoTreeRLL okCross9_sLoTreeRLR
private theorem okCross9_sLoTreeRRL :
    sLoTreeRRL.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeRRR :
    sLoTreeRRR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true := by decide
private theorem okCross9_sLoTreeRR :
    sLoTreeRR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 496 sLoTreeRRL
    sLoTreeRRR (by decide) okCross9_sLoTreeRRL okCross9_sLoTreeRRR
private theorem okCross9_sLoTreeR :
    sLoTreeR.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) =
      true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 460 sLoTreeRL
    sLoTreeRR (by decide) okCross9_sLoTreeRL okCross9_sLoTreeRR
private theorem okCross9_sLoTree :
    sLoTree.allP (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) = true :=
  allP_node (fun a => sHiList.all (fun b => tree4.mem ((a &&& b) + (a ||| b) * 512))) 376 sLoTreeL
    sLoTreeR (by decide) okCross9_sLoTreeL okCross9_sLoTreeR
private theorem okL4_tree4LLLLLL :
    tree4LLLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLLLR :
    tree4LLLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLLL :
    tree4LLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 139520 tree4LLLLLL tree4LLLLLR (by decide)
    okL4_tree4LLLLLL okL4_tree4LLLLLR
private theorem okL4_tree4LLLLRL :
    tree4LLLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLLRR :
    tree4LLLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLLR :
    tree4LLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 161026 tree4LLLLRL tree4LLLLRR (by decide)
    okL4_tree4LLLLRL okL4_tree4LLLLRR
private theorem okL4_tree4LLLL :
    tree4LLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 152576 tree4LLLLL tree4LLLLR (by decide)
    okL4_tree4LLLLL okL4_tree4LLLLR
private theorem okL4_tree4LLLRLL :
    tree4LLLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLRLR :
    tree4LLLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLRL :
    tree4LLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 175424 tree4LLLRLL tree4LLLRLR (by decide)
    okL4_tree4LLLRLL okL4_tree4LLLRLR
private theorem okL4_tree4LLLRRL :
    tree4LLLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLRRR :
    tree4LLLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLLRR :
    tree4LLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 183298 tree4LLLRRL tree4LLLRRR (by decide)
    okL4_tree4LLLRRL okL4_tree4LLLRRR
private theorem okL4_tree4LLLR :
    tree4LLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 181250 tree4LLLRL tree4LLLRR (by decide)
    okL4_tree4LLLRL okL4_tree4LLLRR
private theorem okL4_tree4LLL : tree4LLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 170240 tree4LLLL tree4LLLR (by decide)
    okL4_tree4LLLL okL4_tree4LLLR
private theorem okL4_tree4LLRLLL :
    tree4LLRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRLLR :
    tree4LLRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRLL :
    tree4LLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 187714 tree4LLRLLL tree4LLRLLR (by decide)
    okL4_tree4LLRLLL okL4_tree4LLRLLR
private theorem okL4_tree4LLRLRL :
    tree4LLRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRLRR :
    tree4LLRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRLR :
    tree4LLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 190720 tree4LLRLRL tree4LLRLRR (by decide)
    okL4_tree4LLRLRL okL4_tree4LLRLRR
private theorem okL4_tree4LLRL :
    tree4LLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 189712 tree4LLRLL tree4LLRLR (by decide)
    okL4_tree4LLRLL okL4_tree4LLRLR
private theorem okL4_tree4LLRRLL :
    tree4LLRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRRLR :
    tree4LLRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRRL :
    tree4LLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 192768 tree4LLRRLL tree4LLRRLR (by decide)
    okL4_tree4LLRRLL okL4_tree4LLRRLR
private theorem okL4_tree4LLRRRL :
    tree4LLRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRRRR :
    tree4LLRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LLRRR :
    tree4LLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 195842 tree4LLRRRL tree4LLRRRR (by decide)
    okL4_tree4LLRRRL okL4_tree4LLRRRR
private theorem okL4_tree4LLRR :
    tree4LLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 193872 tree4LLRRL tree4LLRRR (by decide)
    okL4_tree4LLRRL okL4_tree4LLRRR
private theorem okL4_tree4LLR : tree4LLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 191808 tree4LLRL tree4LLRR (by decide)
    okL4_tree4LLRL okL4_tree4LLRR
private theorem okL4_tree4LL : tree4LL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 185632 tree4LLL tree4LLR (by decide)
    okL4_tree4LLL okL4_tree4LLR
private theorem okL4_tree4LRLLLL :
    tree4LRLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLLLR :
    tree4LRLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLLL :
    tree4LRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 196416 tree4LRLLLL tree4LRLLLR (by decide)
    okL4_tree4LRLLLL okL4_tree4LRLLLR
private theorem okL4_tree4LRLLRL :
    tree4LRLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLLRR :
    tree4LRLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLLR :
    tree4LRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 209920 tree4LRLLRL tree4LRLLRR (by decide)
    okL4_tree4LRLLRL okL4_tree4LRLLRR
private theorem okL4_tree4LRLL :
    tree4LRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 200960 tree4LRLLL tree4LRLLR (by decide)
    okL4_tree4LRLLL okL4_tree4LRLLR
private theorem okL4_tree4LRLRLL :
    tree4LRLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLRLR :
    tree4LRLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLRL :
    tree4LRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 222498 tree4LRLRLL tree4LRLRLR (by decide)
    okL4_tree4LRLRLL okL4_tree4LRLRLR
private theorem okL4_tree4LRLRRL :
    tree4LRLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLRRR :
    tree4LRLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRLRR :
    tree4LRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 233728 tree4LRLRRL tree4LRLRRR (by decide)
    okL4_tree4LRLRRL okL4_tree4LRLRRR
private theorem okL4_tree4LRLR :
    tree4LRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 226690 tree4LRLRL tree4LRLRR (by decide)
    okL4_tree4LRLRL okL4_tree4LRLRR
private theorem okL4_tree4LRL : tree4LRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 218112 tree4LRLL tree4LRLR (by decide)
    okL4_tree4LRLL okL4_tree4LRLR
private theorem okL4_tree4LRRLLL :
    tree4LRRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRLLR :
    tree4LRRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRLL :
    tree4LRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 240000 tree4LRRLLL tree4LRRLLR (by decide)
    okL4_tree4LRRLLL okL4_tree4LRRLLR
private theorem okL4_tree4LRRLRL :
    tree4LRRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRLRR :
    tree4LRRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRLR :
    tree4LRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 244096 tree4LRRLRL tree4LRRLRR (by decide)
    okL4_tree4LRRLRL okL4_tree4LRRLRR
private theorem okL4_tree4LRRL :
    tree4LRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 242688 tree4LRRLL tree4LRRLR (by decide)
    okL4_tree4LRRLL okL4_tree4LRRLR
private theorem okL4_tree4LRRRLL :
    tree4LRRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRRLR :
    tree4LRRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRRL :
    tree4LRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 246816 tree4LRRRLL tree4LRRRLR (by decide)
    okL4_tree4LRRRLL okL4_tree4LRRRLR
private theorem okL4_tree4LRRRRL :
    tree4LRRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRRRR :
    tree4LRRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4LRRRR :
    tree4LRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 250336 tree4LRRRRL tree4LRRRRR (by decide)
    okL4_tree4LRRRRL okL4_tree4LRRRRR
private theorem okL4_tree4LRRR :
    tree4LRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 248128 tree4LRRRL tree4LRRRR (by decide)
    okL4_tree4LRRRL okL4_tree4LRRRR
private theorem okL4_tree4LRR : tree4LRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 245188 tree4LRRL tree4LRRR (by decide)
    okL4_tree4LRRL okL4_tree4LRRR
private theorem okL4_tree4LR : tree4LR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 236864 tree4LRL tree4LRR (by decide)
    okL4_tree4LRL okL4_tree4LRR
private theorem okL4_tree4L : tree4L.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 195936 tree4LL tree4LR (by decide)
    okL4_tree4LL okL4_tree4LR
private theorem okL4_tree4RLLLLL :
    tree4RLLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLLLR :
    tree4RLLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLLL :
    tree4RLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 253218 tree4RLLLLL tree4RLLLLR (by decide)
    okL4_tree4RLLLLL okL4_tree4RLLLLR
private theorem okL4_tree4RLLLRL :
    tree4RLLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLLRR :
    tree4RLLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLLR :
    tree4RLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 255072 tree4RLLLRL tree4RLLLRR (by decide)
    okL4_tree4RLLLRL okL4_tree4RLLLRR
private theorem okL4_tree4RLLL :
    tree4RLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 254224 tree4RLLLL tree4RLLLR (by decide)
    okL4_tree4RLLLL okL4_tree4RLLLR
private theorem okL4_tree4RLLRLL :
    tree4RLLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLRLR :
    tree4RLLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLRL :
    tree4RLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 255840 tree4RLLRLL tree4RLLRLR (by decide)
    okL4_tree4RLLRLL okL4_tree4RLLRLR
private theorem okL4_tree4RLLRRL :
    tree4RLLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLRRR :
    tree4RLLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLLRR :
    tree4RLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 257282 tree4RLLRRL tree4RLLRRR (by decide)
    okL4_tree4RLLRRL okL4_tree4RLLRRR
private theorem okL4_tree4RLLR :
    tree4RLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 256324 tree4RLLRL tree4RLLRR (by decide)
    okL4_tree4RLLRL okL4_tree4RLLRR
private theorem okL4_tree4RLL : tree4RLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 255346 tree4RLLL tree4RLLR (by decide)
    okL4_tree4RLLL okL4_tree4RLLR
private theorem okL4_tree4RLRLLL :
    tree4RLRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRLLR :
    tree4RLRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRLL :
    tree4RLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 257824 tree4RLRLLL tree4RLRLLR (by decide)
    okL4_tree4RLRLLL okL4_tree4RLRLLR
private theorem okL4_tree4RLRLRL :
    tree4RLRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRLRR :
    tree4RLRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRLR :
    tree4RLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 258424 tree4RLRLRL tree4RLRLRR (by decide)
    okL4_tree4RLRLRL okL4_tree4RLRLRR
private theorem okL4_tree4RLRL :
    tree4RLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 258080 tree4RLRLL tree4RLRLR (by decide)
    okL4_tree4RLRLL okL4_tree4RLRLR
private theorem okL4_tree4RLRRLL :
    tree4RLRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRRLR :
    tree4RLRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRRL :
    tree4RLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 259376 tree4RLRRLL tree4RLRRLR (by decide)
    okL4_tree4RLRRLL okL4_tree4RLRRLR
private theorem okL4_tree4RLRRRL :
    tree4RLRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRRRR :
    tree4RLRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RLRRR :
    tree4RLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 259520 tree4RLRRRL tree4RLRRRR (by decide)
    okL4_tree4RLRRRL okL4_tree4RLRRRR
private theorem okL4_tree4RLRR :
    tree4RLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 259448 tree4RLRRL tree4RLRRR (by decide)
    okL4_tree4RLRRL okL4_tree4RLRRR
private theorem okL4_tree4RLR : tree4RLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 259074 tree4RLRL tree4RLRR (by decide)
    okL4_tree4RLRL okL4_tree4RLRR
private theorem okL4_tree4RL : tree4RL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 257380 tree4RLL tree4RLR (by decide)
    okL4_tree4RLL okL4_tree4RLR
private theorem okL4_tree4RRLLLL :
    tree4RRLLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLLLR :
    tree4RRLLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLLL :
    tree4RRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 260082 tree4RRLLLL tree4RRLLLR (by decide)
    okL4_tree4RRLLLL okL4_tree4RRLLLR
private theorem okL4_tree4RRLLRL :
    tree4RRLLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLLRR :
    tree4RRLLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLLR :
    tree4RRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 260520 tree4RRLLRL tree4RRLLRR (by decide)
    okL4_tree4RRLLRL okL4_tree4RRLLRR
private theorem okL4_tree4RRLL :
    tree4RRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 260436 tree4RRLLL tree4RRLLR (by decide)
    okL4_tree4RRLLL okL4_tree4RRLLR
private theorem okL4_tree4RRLRLL :
    tree4RRLRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLRLR :
    tree4RRLRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLRL :
    tree4RRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261416 tree4RRLRLL tree4RRLRLR (by decide)
    okL4_tree4RRLRLL okL4_tree4RRLRLR
private theorem okL4_tree4RRLRRL :
    tree4RRLRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLRRR :
    tree4RRLRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRLRR :
    tree4RRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261496 tree4RRLRRL tree4RRLRRR (by decide)
    okL4_tree4RRLRRL okL4_tree4RRLRRR
private theorem okL4_tree4RRLR :
    tree4RRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261464 tree4RRLRL tree4RRLRR (by decide)
    okL4_tree4RRLRL okL4_tree4RRLRR
private theorem okL4_tree4RRL : tree4RRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 260604 tree4RRLL tree4RRLR (by decide)
    okL4_tree4RRLL okL4_tree4RRLR
private theorem okL4_tree4RRRLLL :
    tree4RRRLLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRLLR :
    tree4RRRLLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRLL :
    tree4RRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261594 tree4RRRLLL tree4RRRLLR (by decide)
    okL4_tree4RRRLLL okL4_tree4RRRLLR
private theorem okL4_tree4RRRLRL :
    tree4RRRLRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRLRR :
    tree4RRRLRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRLR :
    tree4RRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261928 tree4RRRLRL tree4RRRLRR (by decide)
    okL4_tree4RRRLRL okL4_tree4RRRLRR
private theorem okL4_tree4RRRL :
    tree4RRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261626 tree4RRRLL tree4RRRLR (by decide)
    okL4_tree4RRRLL okL4_tree4RRRLR
private theorem okL4_tree4RRRRLL :
    tree4RRRRLL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRRLR :
    tree4RRRRLR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRRL :
    tree4RRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 262012 tree4RRRRLL tree4RRRRLR (by decide)
    okL4_tree4RRRRLL okL4_tree4RRRRLR
private theorem okL4_tree4RRRRRL :
    tree4RRRRRL.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRRRR :
    tree4RRRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true := by decide
private theorem okL4_tree4RRRRR :
    tree4RRRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 262120 tree4RRRRRL tree4RRRRRR (by decide)
    okL4_tree4RRRRRL okL4_tree4RRRRRR
private theorem okL4_tree4RRRR :
    tree4RRRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 262082 tree4RRRRL tree4RRRRR (by decide)
    okL4_tree4RRRRL okL4_tree4RRRRR
private theorem okL4_tree4RRR : tree4RRR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261984 tree4RRRL tree4RRRR (by decide)
    okL4_tree4RRRL okL4_tree4RRRR
private theorem okL4_tree4RR : tree4RR.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 261546 tree4RRL tree4RRR (by decide)
    okL4_tree4RRL okL4_tree4RRR
private theorem okL4_tree4R : tree4R.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 259578 tree4RL tree4RR (by decide)
    okL4_tree4RL okL4_tree4RR
private theorem okL4_tree4 : tree4.allP (fun x => tree5.mem (applyNetBits layer4 x)) = true :=
  allP_node (fun x => tree5.mem (applyNetBits layer4 x)) 251328 tree4L tree4R (by decide)
    okL4_tree4L okL4_tree4R
private theorem okL5_tree5LLLLL :
    tree5LLLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLLLR :
    tree5LLLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLLL :
    tree5LLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 149760 tree5LLLLL tree5LLLLR (by decide)
    okL5_tree5LLLLL okL5_tree5LLLLR
private theorem okL5_tree5LLLRL :
    tree5LLLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLLRR :
    tree5LLLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLLR :
    tree5LLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 212992 tree5LLLRL tree5LLLRR (by decide)
    okL5_tree5LLLRL okL5_tree5LLLRR
private theorem okL5_tree5LLL : tree5LLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 160000 tree5LLLL tree5LLLR (by decide)
    okL5_tree5LLLL okL5_tree5LLLR
private theorem okL5_tree5LLRLL :
    tree5LLRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLRLR :
    tree5LLRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLRL :
    tree5LLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 220160 tree5LLRLL tree5LLRLR (by decide)
    okL5_tree5LLRLL okL5_tree5LLRLR
private theorem okL5_tree5LLRRL :
    tree5LLRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLRRR :
    tree5LLRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LLRR :
    tree5LLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 224516 tree5LLRRL tree5LLRRR (by decide)
    okL5_tree5LLRRL okL5_tree5LLRRR
private theorem okL5_tree5LLR : tree5LLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 221584 tree5LLRL tree5LLRR (by decide)
    okL5_tree5LLRL okL5_tree5LLRR
private theorem okL5_tree5LL : tree5LL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 216452 tree5LLL tree5LLR (by decide)
    okL5_tree5LLL okL5_tree5LLR
private theorem okL5_tree5LRLLL :
    tree5LRLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRLLR :
    tree5LRLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRLL :
    tree5LRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 227716 tree5LRLLL tree5LRLLR (by decide)
    okL5_tree5LRLLL okL5_tree5LRLLR
private theorem okL5_tree5LRLRL :
    tree5LRLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRLRR :
    tree5LRLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRLR :
    tree5LRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 228772 tree5LRLRL tree5LRLRR (by decide)
    okL5_tree5LRLRL okL5_tree5LRLRR
private theorem okL5_tree5LRL : tree5LRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 228484 tree5LRLL tree5LRLR (by decide)
    okL5_tree5LRLL okL5_tree5LRLR
private theorem okL5_tree5LRRLL :
    tree5LRRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRRLR :
    tree5LRRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRRL :
    tree5LRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 245760 tree5LRRLL tree5LRRLR (by decide)
    okL5_tree5LRRLL okL5_tree5LRRLR
private theorem okL5_tree5LRRRL :
    tree5LRRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRRRR :
    tree5LRRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5LRRR :
    tree5LRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 252164 tree5LRRRL tree5LRRRR (by decide)
    okL5_tree5LRRRL okL5_tree5LRRRR
private theorem okL5_tree5LRR : tree5LRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 249216 tree5LRRL tree5LRRR (by decide)
    okL5_tree5LRRL okL5_tree5LRRR
private theorem okL5_tree5LR : tree5LR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 229268 tree5LRL tree5LRR (by decide)
    okL5_tree5LRL okL5_tree5LRR
private theorem okL5_tree5L : tree5L.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 225920 tree5LL tree5LR (by decide)
    okL5_tree5LL okL5_tree5LR
private theorem okL5_tree5RLLLL :
    tree5RLLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLLLR :
    tree5RLLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLLL :
    tree5RLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 254352 tree5RLLLL tree5RLLLR (by decide)
    okL5_tree5RLLLL okL5_tree5RLLLR
private theorem okL5_tree5RLLRL :
    tree5RLLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLLRR :
    tree5RLLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLLR :
    tree5RLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 257430 tree5RLLRL tree5RLLRR (by decide)
    okL5_tree5RLLRL okL5_tree5RLLRR
private theorem okL5_tree5RLL : tree5RLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 256512 tree5RLLL tree5RLLR (by decide)
    okL5_tree5RLLL okL5_tree5RLLR
private theorem okL5_tree5RLRLL :
    tree5RLRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLRLR :
    tree5RLRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLRL :
    tree5RLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 258992 tree5RLRLL tree5RLRLR (by decide)
    okL5_tree5RLRLL okL5_tree5RLRLR
private theorem okL5_tree5RLRRL :
    tree5RLRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLRRR :
    tree5RLRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RLRR :
    tree5RLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 260564 tree5RLRRL tree5RLRRR (by decide)
    okL5_tree5RLRRL okL5_tree5RLRRR
private theorem okL5_tree5RLR : tree5RLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 260372 tree5RLRL tree5RLRR (by decide)
    okL5_tree5RLRL okL5_tree5RLRR
private theorem okL5_tree5RL : tree5RL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 258448 tree5RLL tree5RLR (by decide)
    okL5_tree5RLL okL5_tree5RLR
private theorem okL5_tree5RRLLL :
    tree5RRLLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRLLR :
    tree5RRLLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRLL :
    tree5RRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 261120 tree5RRLLL tree5RRLLR (by decide)
    okL5_tree5RRLLL okL5_tree5RRLLR
private theorem okL5_tree5RRLRL :
    tree5RRLRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRLRR :
    tree5RRLRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRLR :
    tree5RRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 261588 tree5RRLRL tree5RRLRR (by decide)
    okL5_tree5RRLRL okL5_tree5RRLRR
private theorem okL5_tree5RRL : tree5RRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 261504 tree5RRLL tree5RRLR (by decide)
    okL5_tree5RRLL okL5_tree5RRLR
private theorem okL5_tree5RRRLL :
    tree5RRRLL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRRLR :
    tree5RRRLR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRRL :
    tree5RRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 262028 tree5RRRLL tree5RRRLR (by decide)
    okL5_tree5RRRLL okL5_tree5RRRLR
private theorem okL5_tree5RRRRL :
    tree5RRRRL.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRRRR :
    tree5RRRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true := by decide
private theorem okL5_tree5RRRR :
    tree5RRRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 262110 tree5RRRRL tree5RRRRR (by decide)
    okL5_tree5RRRRL okL5_tree5RRRRR
private theorem okL5_tree5RRR : tree5RRR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 262070 tree5RRRL tree5RRRR (by decide)
    okL5_tree5RRRL okL5_tree5RRRR
private theorem okL5_tree5RR : tree5RR.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 261888 tree5RRL tree5RRR (by decide)
    okL5_tree5RRL okL5_tree5RRR
private theorem okL5_tree5R : tree5R.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 260992 tree5RL tree5RR (by decide)
    okL5_tree5RL okL5_tree5RR
private theorem okL5_tree5 : tree5.allP (fun x => tree6.mem (applyNetBits layer5 x)) = true :=
  allP_node (fun x => tree6.mem (applyNetBits layer5 x)) 253188 tree5L tree5R (by decide)
    okL5_tree5L okL5_tree5R
private theorem okL6_tree6LLLL :
    tree6LLLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LLLR :
    tree6LLLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LLL : tree6LLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 206848 tree6LLLL tree6LLLR (by decide)
    okL6_tree6LLLL okL6_tree6LLLR
private theorem okL6_tree6LLRL :
    tree6LLRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LLRR :
    tree6LLRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LLR : tree6LLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 226816 tree6LLRL tree6LLRR (by decide)
    okL6_tree6LLRL okL6_tree6LLRR
private theorem okL6_tree6LL : tree6LL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 222208 tree6LLL tree6LLR (by decide)
    okL6_tree6LLL okL6_tree6LLR
private theorem okL6_tree6LRLL :
    tree6LRLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LRLR :
    tree6LRLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LRL : tree6LRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 243712 tree6LRLL tree6LRLR (by decide)
    okL6_tree6LRLL okL6_tree6LRLR
private theorem okL6_tree6LRRL :
    tree6LRRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LRRR :
    tree6LRRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6LRR : tree6LRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 258560 tree6LRRL tree6LRRR (by decide)
    okL6_tree6LRRL okL6_tree6LRRR
private theorem okL6_tree6LR : tree6LR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 253952 tree6LRL tree6LRR (by decide)
    okL6_tree6LRL okL6_tree6LRR
private theorem okL6_tree6L : tree6L.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 228736 tree6LL tree6LR (by decide)
    okL6_tree6LL okL6_tree6LR
private theorem okL6_tree6RLLL :
    tree6RLLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RLLR :
    tree6RLLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RLL : tree6RLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 259972 tree6RLLL tree6RLLR (by decide)
    okL6_tree6RLLL okL6_tree6RLLR
private theorem okL6_tree6RLRL :
    tree6RLRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RLRR :
    tree6RLRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RLR : tree6RLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 261376 tree6RLRL tree6RLRR (by decide)
    okL6_tree6RLRL okL6_tree6RLRR
private theorem okL6_tree6RL : tree6RL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 260928 tree6RLL tree6RLR (by decide)
    okL6_tree6RLL okL6_tree6RLR
private theorem okL6_tree6RRLL :
    tree6RRLL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RRLR :
    tree6RRLR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RRL : tree6RRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 261928 tree6RRLL tree6RRLR (by decide)
    okL6_tree6RRLL okL6_tree6RRLR
private theorem okL6_tree6RRRL :
    tree6RRRL.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RRRR :
    tree6RRRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true := by decide
private theorem okL6_tree6RRR : tree6RRR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 262116 tree6RRRL tree6RRRR (by decide)
    okL6_tree6RRRL okL6_tree6RRRR
private theorem okL6_tree6RR : tree6RR.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 262048 tree6RRL tree6RRR (by decide)
    okL6_tree6RRL okL6_tree6RRR
private theorem okL6_tree6R : tree6R.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 261596 tree6RL tree6RR (by decide)
    okL6_tree6RL okL6_tree6RR
private theorem okL6_tree6 : tree6.allP (fun x => tree7.mem (applyNetBits layer6 x)) = true :=
  allP_node (fun x => tree7.mem (applyNetBits layer6 x)) 259408 tree6L tree6R (by decide)
    okL6_tree6L okL6_tree6R
private theorem okL7_tree7LLLL :
    tree7LLLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LLLR :
    tree7LLLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LLL : tree7LLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 196608 tree7LLLL tree7LLLR (by decide)
    okL7_tree7LLLL okL7_tree7LLLR
private theorem okL7_tree7LLRL :
    tree7LLRL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LLRR :
    tree7LLRR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LLR : tree7LLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 228480 tree7LLRL tree7LLRR (by decide)
    okL7_tree7LLRL okL7_tree7LLRR
private theorem okL7_tree7LL : tree7LL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 224256 tree7LLL tree7LLR (by decide)
    okL7_tree7LLL okL7_tree7LLR
private theorem okL7_tree7LRLL :
    tree7LRLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LRLR :
    tree7LRLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LRL : tree7LRL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 252672 tree7LRLL tree7LRLR (by decide)
    okL7_tree7LRLL okL7_tree7LRLR
private theorem okL7_tree7LRR :
    tree7LRR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7LR : tree7LR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 257216 tree7LRL tree7LRR (by decide)
    okL7_tree7LRL okL7_tree7LRR
private theorem okL7_tree7L : tree7L.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 249856 tree7LL tree7LR (by decide)
    okL7_tree7LL okL7_tree7LR
private theorem okL7_tree7RLLL :
    tree7RLLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RLLR :
    tree7RLLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RLL : tree7RLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 260996 tree7RLLL tree7RLLR (by decide)
    okL7_tree7RLLL okL7_tree7RLLR
private theorem okL7_tree7RLR :
    tree7RLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RL : tree7RL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 261312 tree7RLL tree7RLR (by decide)
    okL7_tree7RLL okL7_tree7RLR
private theorem okL7_tree7RRLL :
    tree7RRLL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RRLR :
    tree7RRLR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RRL : tree7RRL.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 262032 tree7RRLL tree7RRLR (by decide)
    okL7_tree7RRLL okL7_tree7RRLR
private theorem okL7_tree7RRR :
    tree7RRR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true := by decide
private theorem okL7_tree7RR : tree7RR.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 262096 tree7RRL tree7RRR (by decide)
    okL7_tree7RRL okL7_tree7RRR
private theorem okL7_tree7R : tree7R.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 261888 tree7RL tree7RR (by decide)
    okL7_tree7RL okL7_tree7RR
private theorem okL7_tree7 : tree7.allP (fun x => tree8.mem (applyNetBits layer7 x)) = true :=
  allP_node (fun x => tree8.mem (applyNetBits layer7 x)) 260496 tree7L tree7R (by decide)
    okL7_tree7L okL7_tree7R
private theorem okL8_tree8LLL :
    tree8LLL.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8LLR :
    tree8LLR.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8LL : tree8LL.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 217088 tree8LLL tree8LLR (by decide)
    okL8_tree8LLL okL8_tree8LLR
private theorem okL8_tree8LRL :
    tree8LRL.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8LRR :
    tree8LRR.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8LR : tree8LR.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 258560 tree8LRL tree8LRR (by decide)
    okL8_tree8LRL okL8_tree8LRR
private theorem okL8_tree8L : tree8L.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 251392 tree8LL tree8LR (by decide)
    okL8_tree8LL okL8_tree8LR
private theorem okL8_tree8RLL :
    tree8RLL.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8RLR :
    tree8RLR.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8RL : tree8RL.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 261776 tree8RLL tree8RLR (by decide)
    okL8_tree8RLL okL8_tree8RLR
private theorem okL8_tree8RR :
    tree8RR.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true := by decide
private theorem okL8_tree8R : tree8R.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 262032 tree8RL tree8RR (by decide)
    okL8_tree8RL okL8_tree8RR
private theorem okL8_tree8 : tree8.allP (fun x => tree9.mem (applyNetBits layer8 x)) = true :=
  allP_node (fun x => tree9.mem (applyNetBits layer8 x)) 260672 tree8L tree8R (by decide)
    okL8_tree8L okL8_tree8R
private theorem okL9_tree9LL :
    tree9LL.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true := by decide
private theorem okL9_tree9LR :
    tree9LR.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true := by decide
private theorem okL9_tree9L : tree9L.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true :=
  allP_node (fun x => tree10.mem (applyNetBits layer9 x)) 251904 tree9LL tree9LR (by decide)
    okL9_tree9LL okL9_tree9LR
private theorem okL9_tree9RL :
    tree9RL.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true := by decide
private theorem okL9_tree9RR :
    tree9RR.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true := by decide
private theorem okL9_tree9R : tree9R.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true :=
  allP_node (fun x => tree10.mem (applyNetBits layer9 x)) 262096 tree9RL tree9RR (by decide)
    okL9_tree9RL okL9_tree9RR
private theorem okL9_tree9 : tree9.allP (fun x => tree10.mem (applyNetBits layer9 x)) = true :=
  allP_node (fun x => tree10.mem (applyNetBits layer9 x)) 261248 tree9L tree9R (by decide)
    okL9_tree9L okL9_tree9R
private theorem okL10_tree10L :
    tree10L.allP (fun x => isSorted18 (applyNetBits layer10 x)) = true := by decide
private theorem okL10_tree10R :
    tree10R.allP (fun x => isSorted18 (applyNetBits layer10 x)) = true := by decide
private theorem okL10_tree10 : tree10.allP (fun x => isSorted18 (applyNetBits layer10 x)) = true :=
  allP_node (fun x => isSorted18 (applyNetBits layer10 x)) 261632 tree10L tree10R (by decide)
    okL10_tree10L okL10_tree10R

private theorem net11_sorts_bits (x : Nat) (hx : x < 262144) :
    isSorted18 (applyLayersBits net11 x) = true := by
  let lo : Nat := x % 512
  let hi : Nat := x / 512
  have hlo_lt : lo < 512 := Nat.mod_lt x (by decide)
  have hhi_lt : hi < 512 := by omega
  have hx_eq : x = lo + hi * 512 := by omega
  unfold net11 applyLayersBits
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hx_eq, prefix3_split lo hi hlo_lt]
  have hlo'_mem : sLoTree.mem (applyNetBits loFlat lo) = true := loFlat_range lo hlo_lt
  have hlo'_lt : applyNetBits loFlat lo < 512 :=
    of_decide_eq_true (NatTree.allP_sound _ sLoTree sLo_lt_512 _ hlo'_mem)
  have hhi'_mem : applyNetBits hiRel hi ∈ sHiList := hiRel_range hi hhi_lt
  have hhi'_lt : applyNetBits hiRel hi < 512 := sHi_lt_512 _ hhi'_mem
  rw [layer3_eq_and_or _ _ hlo'_lt hhi'_lt]
  have hrow := NatTree.allP_sound _ sLoTree okCross9_sLoTree _ hlo'_mem
  have hm4 : tree4.mem ((applyNetBits loFlat lo &&& applyNetBits hiRel hi) +
      (applyNetBits loFlat lo ||| applyNetBits hiRel hi) * 512) = true :=
    List.all_eq_true.mp hrow _ hhi'_mem
  have hm5 := NatTree.allP_sound _ tree4 okL4_tree4 _ hm4
  have hm6 := NatTree.allP_sound _ tree5 okL5_tree5 _ hm5
  have hm7 := NatTree.allP_sound _ tree6 okL6_tree6 _ hm6
  have hm8 := NatTree.allP_sound _ tree7 okL7_tree7 _ hm7
  have hm9 := NatTree.allP_sound _ tree8 okL8_tree8 _ hm8
  have hm10 := NatTree.allP_sound _ tree9 okL9_tree9 _ hm9
  exact NatTree.allP_sound _ tree10 okL10_tree10 _ hm10

private theorem isSorted18_mono (x : Nat) (h : isSorted18 x = true) :
    ∀ i j : Fin 18, i ≤ j → x.testBit i.val = true → x.testBit j.val = true := by
  have hstep : ∀ d i : Nat, i + d < 18 → x.testBit i = true → x.testBit (i + d) = true := by
    intro d
    induction d with
    | zero => intro i _ hi; simpa using hi
    | succ d ih =>
      intro i hlt hi
      have hmid : x.testBit (i + d) = true := ih i (by omega) hi
      have hk := isSorted18_adj x h (i + d) (by omega) hmid
      simpa [Nat.add_assoc] using hk
  intro i j hij hi
  have hdiff : j.val = i.val + (j.val - i.val) := by omega
  rw [hdiff]
  exact hstep (j.val - i.val) i.val (by omega) hi

private theorem net11_sorts_all (v : Fin 18 → Nat) : Monotone (applyNetwork net11 v) := by
  intro i j hij
  let t : Nat := applyNetwork net11 v i
  let b : Fin 18 → Bool := fun k => geBool t (v k)
  let x : Nat := encode18 b
  have hb_eq : (fun k => geBool t (v k)) = fun k : Fin 18 => x.testBit k.val := by
    funext k
    exact (testBit_encode18 b k).symm
  have hvalid : ∀ L ∈ net11, ∀ c ∈ L, c.1 < c.2 :=
    fun L hL => (net11_layers_valid L hL).1
  have hth : (fun k => geBool t (applyNetwork net11 v k)) =
      (fun k => (applyLayersBits net11 x).testBit k.val) := by
    rw [applyNetwork_thresh net11 v t, hb_eq, ← applyLayersBits_eq net11 hvalid x]
  have hi_true : (applyLayersBits net11 x).testBit i.val = true := by
    have h1 := congrFun hth i
    have hle : geBool t (applyNetwork net11 v i) = true := (geBool_eq_true t t).mpr (le_refl t)
    rw [← h1]
    exact hle
  have hj_true : (applyLayersBits net11 x).testBit j.val = true :=
    isSorted18_mono (applyLayersBits net11 x) (net11_sorts_bits x (encode18_lt b)) i j hij hi_true
  have h2 := congrFun hth j
  rw [hj_true] at h2
  exact (geBool_eq_true t (applyNetwork net11 v j)).mp h2

end SortingNetworkDepthEighteenProof

theorem BR.solution : Boundless.Problems.Curated.SortingNetworkDepthEighteen.Upper :=
  ⟨SortingNetworkDepthEighteenProof.net11,
    SortingNetworkDepthEighteenProof.net11_length,
    SortingNetworkDepthEighteenProof.net11_layers_valid,
    SortingNetworkDepthEighteenProof.net11_sorts_all⟩

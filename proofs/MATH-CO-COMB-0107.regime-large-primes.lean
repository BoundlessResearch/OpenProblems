import Boundless.Problems.Curated.AlonJaegerTarsiPrimeFields
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Log

open Boundless.Problems.Curated.AlonJaegerTarsiPrimeFields

private def IsS1Type (p : ℕ) (S : Finset (ZMod p)) : Prop :=
  ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ a ∧ 2 * a = b + c

private lemma isS1Type_step {p : ℕ} {S : Finset (ZMod p)} (hS : IsS1Type p S)
    {a : ZMod p} (ha : a ∈ S) :
    ∃ d : ZMod p, d ≠ 0 ∧
      ∀ r : ZMod p, r = 0 ∨ r = 1 ∨ r = -1 → a + r * d ∈ S := by
  rcases hS a ha with ⟨b, hb, c, hc, hba, hsum⟩
  refine ⟨b - a, sub_ne_zero.mpr hba, fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl
  · simpa using ha
  · simpa [add_sub_cancel] using hb
  · have hcc : a + (-1) * (b - a) = c := by
      calc
        a + (-1) * (b - a) = 2 * a - b := by ring
        _ = (b + c) - b := by rw [hsum]
        _ = c := by ring
    rwa [hcc]

private lemma isS1Type_shift {p : ℕ} {S : Finset (ZMod p)}
    (hS : IsS1Type p S) (s : ZMod p) :
    IsS1Type p (S.image (· + s)) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases hS a ha with ⟨b, hb, c, hc, hba, hsum⟩
  refine ⟨b + s, Finset.mem_image_of_mem _ hb,
    c + s, Finset.mem_image_of_mem _ hc, ?_, ?_⟩
  · intro h
    exact hba (add_right_cancel h)
  · calc
      2 * (a + s) = 2 * a + 2 * s := by ring
      _ = (b + c) + 2 * s := by rw [hsum]
      _ = (b + s) + (c + s) := by ring

private lemma isS1Type_smul {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsS1Type p S) {u : ZMod p} (hu : u ≠ 0) :
    IsS1Type p (S.image (u * ·)) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases hS a ha with ⟨b, hb, c, hc, hba, hsum⟩
  refine ⟨u * b, Finset.mem_image_of_mem _ hb,
    u * c, Finset.mem_image_of_mem _ hc, ?_, ?_⟩
  · intro h
    exact hba (mul_left_cancel₀ hu h)
  · calc
      2 * (u * a) = u * (2 * a) := by ring
      _ = u * (b + c) := by rw [hsum]
      _ = u * b + u * c := by ring

private lemma exists_shift_ne_zero {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hcard : S.card < p) :
    ∃ s : ZMod p, ∀ a ∈ S, a + s ≠ 0 := by
  let bad := S.image (fun a : ZMod p => -a)
  have hbad : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le hcard
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (ZMod p)) ⊆ bad := by
    intro s _
    rcases h s with ⟨a, ha, hzero⟩
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    exact (eq_neg_of_add_eq_zero_right hzero).symm
  exact absurd (Finset.card_le_card hsub) (not_le_of_gt hbad)

private def explicitData : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [ (67, [(0, 1, 66), (1, 3, 66), (3, 0, 6), (6, 1, 11),
      (11, 35, 54), (35, 0, 3), (54, 6, 35), (66, 11, 54)]),
    (71, [(0, 1, 70), (1, 3, 70), (3, 14, 63), (14, 36, 63),
      (36, 0, 1), (55, 3, 36), (63, 0, 55), (70, 14, 55)]),
    (73, [(0, 1, 72), (1, 3, 72), (3, 0, 6), (6, 20, 65),
      (20, 3, 37), (37, 0, 1), (65, 20, 37), (72, 6, 65)]),
    (83, [(0, 1, 82), (1, 0, 2), (2, 1, 3), (3, 7, 82), (7, 0, 14),
      (14, 44, 67), (44, 2, 3), (67, 7, 44), (82, 14, 67)]),
    (89, [(0, 1, 88), (1, 0, 2), (2, 0, 4), (4, 0, 8), (8, 1, 15),
      (15, 47, 72), (47, 1, 4), (72, 8, 47), (88, 15, 72)]),
    (97, [(0, 1, 96), (1, 0, 2), (2, 0, 4), (4, 0, 8), (8, 26, 87),
      (26, 1, 51), (51, 1, 4), (87, 26, 51), (96, 8, 87)]),
    (101, [(0, 1, 100), (1, 0, 2), (2, 5, 100), (5, 1, 9), (9, 0, 18),
      (18, 56, 81), (56, 2, 9), (81, 5, 56), (100, 18, 81)]),
    (103, [(0, 1, 102), (1, 0, 2), (2, 5, 102), (5, 0, 10), (10, 1, 19),
      (19, 59, 82), (59, 5, 10), (82, 2, 59), (102, 19, 82)]),
    (107, [(0, 1, 106), (1, 0, 2), (2, 0, 4), (4, 9, 106), (9, 29, 96),
      (29, 2, 56), (56, 1, 4), (96, 29, 56), (106, 9, 96)]),
    (109, [(0, 1, 108), (1, 0, 2), (2, 5, 108), (5, 1, 9), (9, 29, 98),
      (29, 0, 58), (58, 2, 5), (98, 29, 58), (108, 9, 98)]),
    (113, [(0, 1, 112), (1, 0, 2), (2, 5, 112), (5, 29, 94), (17, 5, 29),
      (29, 0, 58), (58, 1, 2), (94, 17, 58), (112, 17, 94)]),
    (127, [(0, 1, 126), (1, 0, 2), (2, 5, 126), (5, 17, 120), (17, 65, 96),
      (65, 1, 2), (96, 0, 65), (120, 17, 96), (126, 5, 120)]),
    (131, [(0, 1, 130), (1, 3, 130), (3, 0, 6), (6, 1, 11), (11, 35, 118),
      (35, 0, 70), (70, 3, 6), (118, 35, 70), (130, 11, 118)]),
    (137, [(0, 1, 136), (1, 3, 136), (3, 0, 6), (6, 62, 87), (37, 1, 73),
      (62, 37, 87), (73, 3, 6), (87, 0, 37), (136, 62, 73)]),
    (139, [(0, 1, 138), (1, 3, 138), (3, 0, 6), (6, 0, 12), (12, 38, 125),
      (38, 3, 73), (73, 1, 6), (125, 38, 73), (138, 12, 125)]),
    (149, [(0, 1, 148), (1, 3, 148), (3, 0, 6), (6, 20, 141), (20, 76, 113),
      (76, 0, 3), (113, 1, 76), (141, 20, 113), (148, 6, 141)]),
    (151, [(0, 1, 150), (1, 3, 150), (3, 0, 6), (6, 20, 143), (20, 76, 115),
      (76, 0, 1), (115, 3, 76), (143, 20, 115), (150, 6, 143)]),
    (157, [(0, 1, 156), (1, 3, 156), (3, 0, 6), (6, 3, 9), (9, 3, 15),
      (15, 1, 29), (29, 89, 126), (89, 6, 15), (126, 6, 89), (156, 29, 126)]),
    (163, [(0, 1, 162), (1, 3, 162), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 6, 28), (28, 86, 133), (86, 0, 9), (133, 17, 86), (162, 28, 133)]),
    (167, [(0, 1, 166), (1, 3, 166), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 3, 31), (31, 95, 134), (95, 6, 17), (134, 6, 95), (166, 31, 134)]),
    (173, [(0, 1, 172), (1, 3, 172), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 0, 34), (34, 9, 59), (59, 6, 112), (112, 17, 34), (172, 59, 112)]),
    (179, [(0, 1, 178), (1, 3, 178), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 0, 34), (34, 6, 62), (62, 9, 115), (115, 17, 34), (178, 62, 115)]),
    (181, [(0, 1, 180), (1, 3, 180), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 81, 134), (81, 0, 162), (134, 6, 81), (162, 9, 134), (180, 17, 162)]),
    (191, [(0, 1, 190), (1, 3, 190), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 53, 172), (53, 6, 100), (100, 0, 9), (172, 53, 100), (190, 17, 172)]),
    (193, [(0, 1, 192), (1, 3, 192), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 0, 34), (34, 104, 157), (104, 6, 9), (157, 17, 104), (192, 34, 157)]),
    (197, [(0, 1, 196), (1, 3, 196), (3, 0, 6), (6, 3, 9), (9, 1, 17),
      (17, 53, 178), (53, 0, 106), (106, 6, 9), (178, 53, 106), (196, 17, 178)]),
    (257, [(0, 1, 256), (1, 3, 256), (3, 0, 6), (6, 3, 9), (9, 0, 18), (18, 1, 35),
      (35, 9, 61), (61, 35, 87), (87, 6, 168), (168, 18, 61), (256, 87, 168)]) ]

private def checkWitnessS1 (p : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  let xs := ws.map Prod.fst
  !ws.isEmpty &&
  ws.length ^ 2 < p - 1 &&
  ws.all fun t =>
    t.1 < p && t.2.1 ∈ xs && t.2.2 ∈ xs && t.2.1 != t.1 &&
    (2 * t.1) % p == (t.2.1 + t.2.2) % p

private theorem explicit_all_ok :
    explicitData.all (fun e => checkWitnessS1 e.1 e.2) = true := by
  decide

private theorem small_prime_covered :
    (List.range 199).all (fun p =>
      p <= 61 || p == 79 || [2, 3, 5, 7, 11, 13].any (fun d => d < p && p % d == 0) ||
        explicitData.any fun e => e.1 == p) = true := by
  decide

private lemma set_of_checkWitnessS1 {p : ℕ} [Fact p.Prime] {ws : List (ℕ × ℕ × ℕ)}
    (hok : checkWitnessS1 p ws = true) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ IsS1Type p S ∧ S.card ^ 2 < p - 1 := by
  simp only [checkWitnessS1, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_map, bne_iff_ne, beq_iff_eq] at hok
  rcases hok with ⟨⟨hne, hsq⟩, hall⟩
  let xs := ws.map Prod.fst
  have hlt : ∀ a ∈ ws.map Prod.fst, a < p := by
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨t, ht, rfl⟩
    exact (hall t ht).1.1.1.1
  let f : ℕ → ZMod p := fun k => (k : ZMod p)
  have hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
    intro a ha b hb hfab
    have hmod := congrArg ZMod.val hfab
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha),
      Nat.mod_eq_of_lt (hlt b hb)] at hmod
    exact hmod
  let S := (xs.map f).toFinset
  have hS_ne : S.Nonempty := by
    rcases ws with _ | ⟨t0, rest⟩
    · simp at hne
    · exact ⟨f t0.1, List.mem_toFinset.mpr (by simp [xs])⟩
  have hcard : S.card ≤ ws.length := by
    calc
      S.card ≤ (xs.map f).length := List.toFinset_card_le _
      _ = ws.length := by simp [xs]
  refine ⟨S, hS_ne, ?_, lt_of_le_of_lt (Nat.pow_le_pow_left hcard 2) hsq⟩
  intro y hy
  rw [List.mem_toFinset, List.mem_map] at hy
  rcases hy with ⟨a, ha, rfl⟩
  rw [List.mem_map] at ha
  rcases ha with ⟨t, ht, rfl⟩
  have hti := hall t ht
  rcases hti with ⟨⟨⟨⟨_, hb'⟩, hc'⟩, hba⟩, hmod⟩
  rcases hb' with ⟨b, hb, hbeq⟩
  rcases hc' with ⟨c, hc, hceq⟩
  refine ⟨f b.1, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hb)),
    f c.1, List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hc)), ?_, ?_⟩
  · intro h
    apply hba
    rw [← hbeq]
    exact hinj b.1 (List.mem_map_of_mem hb) t.1 (List.mem_map_of_mem ht) h
  · have hcast : ((2 * t.1 : ℕ) : ZMod p) = ((b.1 + c.1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (2 * t.1) (b.1 + c.1) p).mpr (by rw [hbeq, hceq]; exact hmod)
    push_cast at hcast
    exact hcast

private def halves : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => (n + 2) :: halves ((n + 2) / 2)

private lemma halves_cases {m : ℕ} (hm : 2 ≤ m) :
    halves m = m :: halves (m / 2) := by
  rcases m with _ | _ | n
  · omega
  · omega
  · rw [show n + 1 + 1 = n + 2 by omega]
    exact halves.eq_3 n

private lemma halves_pos {m x : ℕ} (hx : x ∈ halves m) : 1 ≤ x ∧ x ≤ m := by
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases m with _ | _ | n
    · rw [halves.eq_1] at hx
      simp at hx
    · rw [halves.eq_2] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      omega
    · have hm : 2 ≤ n + 1 + 1 := by omega
      rw [halves_cases hm, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · omega
      · have hlt : (n + 1 + 1) / 2 < n + 1 + 1 := by omega
        have hrec := ih _ hlt hx'
        omega

private lemma halves_head {m : ℕ} (hm : 1 ≤ m) : m ∈ halves m := by
  rcases m with _ | _ | n
  · omega
  · rw [halves.eq_2]
    simp
  · rw [halves_cases (by omega)]
    exact List.mem_cons_self

private lemma halves_one {m : ℕ} (hm : 1 ≤ m) : 1 ∈ halves m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n
    · omega
    · rw [halves.eq_2]
      simp
    · rw [halves_cases (by omega), List.mem_cons]
      right
      exact ih ((n + 1 + 1) / 2) (by omega) (by omega)

private lemma halves_parent {m x : ℕ} (hx : x ∈ halves m) (hxm : x ≠ m) :
    ∃ y ∈ halves m, y = 2 * x ∨ y = 2 * x + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n
    · rw [halves.eq_1] at hx
      simp at hx
    · rw [halves.eq_2] at hx
      simp only [List.mem_singleton] at hx
      exact absurd hx hxm
    · rw [halves_cases (by omega), List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact absurd rfl hxm
      · by_cases hx2 : x = (n + 1 + 1) / 2
        · refine ⟨n + 1 + 1, halves_head (by omega), ?_⟩
          omega
        · have hlt : (n + 1 + 1) / 2 < n + 1 + 1 := by omega
          rcases ih _ hlt hx' hx2 with ⟨y, hy, hyx⟩
          refine ⟨y, ?_, hyx⟩
          rw [halves_cases (by omega), List.mem_cons]
          exact Or.inr hy

private lemma halves_length {m : ℕ} (hm : 1 ≤ m) :
    (halves m).length ≤ Nat.log 2 m + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | n
    · omega
    · simp [halves]
    · have hrec := ih ((n + 1 + 1) / 2) (by omega) (by omega)
      have hlog : Nat.log 2 ((n + 1 + 1) / 2) + 1 ≤ Nat.log 2 (n + 1 + 1) := by
        have hp : 2 ^ (Nat.log 2 ((n + 1 + 1) / 2) + 1) ≤ n + 1 + 1 := by
          have h1 : 2 ^ Nat.log 2 ((n + 1 + 1) / 2) ≤ (n + 1 + 1) / 2 :=
            Nat.pow_log_le_self 2 (by omega)
          rw [pow_succ']
          omega
        exact Nat.le_log_of_pow_le (by norm_num) hp
      rw [halves_cases (by omega), List.length_cons]
      omega

private lemma natCast_zmod_ne {p : ℕ} {a b : ℕ} (ha : a < p) (hb : b < p)
    (hne : a ≠ b) : (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hv := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hne hv

private lemma neg_natCast_zmod_ne {p : ℕ} {a b : ℕ} (hpos : 0 < a + b)
    (hlt : a + b < p) : -(a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hsum : ((a + b : ℕ) : ZMod p) = 0 := by
    push_cast
    calc
      (a : ZMod p) + (b : ZMod p) = (a : ZMod p) + -(a : ZMod p) := by rw [← h]
      _ = 0 := by ring
  have hv := congrArg ZMod.val hsum
  simp only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hv
  omega

private def sn1Set (p : ℕ) : Finset (ZMod p) :=
  let m := if p % 4 = 1 then (p - 1) / 4 else (p + 1) / 4
  let pos := (halves m).toFinset.image fun x : ℕ => (x : ZMod p)
  let neg := (halves m).toFinset.image fun x : ℕ => -(x : ZMod p)
  {0, (((p - 1) / 2 : ℕ) : ZMod p)} ∪ pos ∪ neg

private lemma sn1Set_spec {p : ℕ} (hp : p.Prime) (hp199 : 199 ≤ p) (hp257 : p ≠ 257) :
    (sn1Set p).Nonempty ∧ IsS1Type p (sn1Set p) ∧ (sn1Set p).card ^ 2 < p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let m := if p % 4 = 1 then (p - 1) / 4 else (p + 1) / 4
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hm_pos : 1 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hm4 : 4 * m ≤ p + 1 := by
    dsimp [m]
    split_ifs <;> omega
  have h2m_lt : 2 * m < p := by omega
  let h : ZMod p := (((p - 1) / 2 : ℕ) : ZMod p)
  have hmem0 : (0 : ZMod p) ∈ sn1Set p := by simp [sn1Set]
  have hmemh : h ∈ sn1Set p := by simp [sn1Set, h]
  have hmem_pos : ∀ x ∈ halves m, (x : ZMod p) ∈ sn1Set p := by
    intro x hx
    simp only [sn1Set, Finset.mem_union, List.mem_toFinset, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  have hmem_neg : ∀ x ∈ halves m, -(x : ZMod p) ∈ sn1Set p := by
    intro x hx
    simp only [sn1Set, Finset.mem_union, List.mem_toFinset, Finset.mem_image]
    exact Or.inr ⟨x, hx, rfl⟩
  have hm_mem : m ∈ halves m := halves_head hm_pos
  have h1_mem : 1 ∈ halves m := halves_one hm_pos
  have h1_z : (1 : ZMod p) ∈ sn1Set p := by simpa using hmem_pos 1 h1_mem
  have hm1_z : (-1 : ZMod p) ∈ sn1Set p := by simpa using hmem_neg 1 h1_mem
  have hs1 : IsS1Type p (sn1Set p) := by
    intro a ha
    simp only [sn1Set, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, Finset.mem_image] at ha
    rcases ha with ((rfl | rfl) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · refine ⟨1, h1_z, -1, hm1_z, one_ne_zero, by ring⟩
    · refine ⟨-1, hm1_z, 0, hmem0, ?_, ?_⟩
      · have hne := neg_natCast_zmod_ne (p := p) (a := 1) (b := (p - 1) / 2) (by omega) (by omega)
        push_cast at hne
        exact hne
      · have h2p : ((2 * ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
          congr 1
          omega
        push_cast at h2p
        rw [h2p, Nat.cast_sub (by omega), ZMod.natCast_self]
        ring
    · rcases halves_pos hx with ⟨hx1, hxm⟩
      by_cases heq : x = m
      · by_cases hmod4 : p % 4 = 1
        · have hmval : m = (p - 1) / 4 := by dsimp [m]; simp [hmod4]
          refine ⟨h, hmemh, 0, hmem0, ?_, ?_⟩
          · exact (natCast_zmod_ne (p := p) (a := x) (b := (p - 1) / 2)
              (by omega) (by omega) (by omega)).symm
          · have h2x : ((2 * x : ℕ) : ZMod p) = (((p - 1) / 2 : ℕ) : ZMod p) := by
              congr 1
              omega
            push_cast at h2x
            simpa [h] using h2x
        · have hmval : m = (p + 1) / 4 := by dsimp [m]; simp [hmod4]
          refine ⟨h, hmemh, 1, h1_z, ?_, ?_⟩
          · exact (natCast_zmod_ne (p := p) (a := x) (b := (p - 1) / 2)
              (by omega) (by omega) (by omega)).symm
          · have h2x : ((2 * x : ℕ) : ZMod p) = (((p - 1) / 2 + 1 : ℕ) : ZMod p) := by
              congr 1
              omega
            push_cast at h2x
            simpa [h] using h2x
      · rcases halves_parent hx heq with ⟨y, hy, rfl | rfl⟩
        · rcases halves_pos hy with ⟨_, hym⟩
          refine ⟨((2 * x : ℕ) : ZMod p), hmem_pos (2 * x) hy, 0, hmem0, ?_, ?_⟩
          · exact (natCast_zmod_ne (p := p) (a := x) (b := 2 * x)
              (by omega) (by omega) (by omega)).symm
          · push_cast; ring
        · rcases halves_pos hy with ⟨_, hym⟩
          refine ⟨((2 * x + 1 : ℕ) : ZMod p), hmem_pos (2 * x + 1) hy, -1, hm1_z, ?_, ?_⟩
          · exact (natCast_zmod_ne (p := p) (a := x) (b := 2 * x + 1)
              (by omega) (by omega) (by omega)).symm
          · push_cast; ring
    · rcases halves_pos hx with ⟨hx1, hxm⟩
      by_cases heq : x = m
      · by_cases hmod4 : p % 4 = 1
        · have hmval : m = (p - 1) / 4 := by dsimp [m]; simp [hmod4]
          refine ⟨h, hmemh, 1, h1_z, ?_, ?_⟩
          · exact (neg_natCast_zmod_ne (p := p) (a := x) (b := (p - 1) / 2)
              (by omega) (by omega)).symm
          · have hsum : (((p - 1) / 2 + 1 + 2 * x : ℕ) : ZMod p) = (p : ZMod p) := by
              congr 1
              omega
            rw [ZMod.natCast_self] at hsum
            push_cast at hsum
            have hh : h + 1 + 2 * (x : ZMod p) = 0 := by simpa [h] using hsum
            calc
              2 * -(x : ZMod p) = h + 1 - (h + 1 + 2 * (x : ZMod p)) := by ring
              _ = h + 1 - 0 := by rw [hh]
              _ = h + 1 := by ring
        · have hmval : m = (p + 1) / 4 := by dsimp [m]; simp [hmod4]
          refine ⟨h, hmemh, 0, hmem0, ?_, ?_⟩
          · exact (neg_natCast_zmod_ne (p := p) (a := x) (b := (p - 1) / 2)
              (by omega) (by omega)).symm
          · have hsum : (((p - 1) / 2 + 2 * x : ℕ) : ZMod p) = (p : ZMod p) := by
              congr 1
              omega
            rw [ZMod.natCast_self] at hsum
            push_cast at hsum
            have hh : h + 2 * (x : ZMod p) = 0 := by simpa [h] using hsum
            calc
              2 * -(x : ZMod p) = h - (h + 2 * (x : ZMod p)) := by ring
              _ = h - 0 := by rw [hh]
              _ = h + 0 := by ring
      · rcases halves_parent hx heq with ⟨y, hy, rfl | rfl⟩
        · rcases halves_pos hy with ⟨_, hym⟩
          refine ⟨-((2 * x : ℕ) : ZMod p), hmem_neg (2 * x) hy, 0, hmem0, ?_, ?_⟩
          · intro heq'
            exact natCast_zmod_ne (p := p) (a := x) (b := 2 * x)
              (by omega) (by omega) (by omega) (neg_inj.mp heq'.symm)
          · push_cast; ring
        · rcases halves_pos hy with ⟨_, hym⟩
          refine ⟨-((2 * x + 1 : ℕ) : ZMod p), hmem_neg (2 * x + 1) hy, 1, h1_z, ?_, ?_⟩
          · intro heq'
            exact natCast_zmod_ne (p := p) (a := x) (b := 2 * x + 1)
              (by omega) (by omega) (by omega) (neg_inj.mp heq'.symm)
          · push_cast; ring
  have hlog : Nat.log 2 m + 2 ≤ Nat.log 2 (p + 1) := by
    have hp2 : 2 ^ (Nat.log 2 m + 2) ≤ p + 1 := by
      have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      rw [pow_add]
      nlinarith
    exact Nat.le_log_of_pow_le (by norm_num) hp2
  have hcard : (sn1Set p).card ≤ 2 * Nat.log 2 (p + 1) := by
    have hc0 : ({0, h} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    have hcp : ((halves m).toFinset.image fun x : ℕ => (x : ZMod p)).card ≤ (halves m).length :=
      le_trans Finset.card_image_le (List.toFinset_card_le _)
    have hcn : ((halves m).toFinset.image fun x : ℕ => -(x : ZMod p)).card ≤ (halves m).length :=
      le_trans Finset.card_image_le (List.toFinset_card_le _)
    have hlen := halves_length hm_pos
    have hcu : (sn1Set p).card ≤
        ({0, h} : Finset (ZMod p)).card +
        ((halves m).toFinset.image fun x : ℕ => (x : ZMod p)).card +
        ((halves m).toFinset.image fun x : ℕ => -(x : ZMod p)).card := by
      dsimp [sn1Set]
      exact le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have hsq_log : (2 * Nat.log 2 (p + 1)) ^ 2 < p - 1 := by
    have hbig : ∀ k ≥ 10, 4 * k ^ 2 + 2 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hquad : 8 * k + 4 ≤ 4 * k ^ 2 + 2 := by nlinarith
        omega
    by_cases hk10 : 10 ≤ Nat.log 2 (p + 1)
    · have hpow : 2 ^ Nat.log 2 (p + 1) ≤ p + 1 := Nat.pow_log_le_self 2 (by omega)
      have hb := hbig _ hk10
      have : 4 * (Nat.log 2 (p + 1)) ^ 2 < p - 1 := by omega
      linarith
    · have hlt_1024 : p + 1 < 2 ^ 10 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mp
        (by omega)
      have hge_200 : 2 ^ 7 ≤ p + 1 := by norm_num at *; omega
      have hlog_ge : 7 ≤ Nat.log 2 (p + 1) := Nat.le_log_of_pow_le (by norm_num) hge_200
      have hlog_le : Nat.log 2 (p + 1) ≤ 9 := by omega
      interval_cases hlv : Nat.log 2 (p + 1)
      · norm_num; omega
      · have hp256 : 2 ^ 8 ≤ p + 1 := by rw [← hlv]; exact Nat.pow_log_le_self 2 (by omega)
        have h255 : ¬ Nat.Prime 255 := by
          intro hpr
          have hd : 3 ∣ 255 := by norm_num
          rcases hpr.eq_one_or_self_of_dvd 3 hd <;> omega
        have h256 : ¬ Nat.Prime 256 := by
          intro hpr
          have hd : 2 ∣ 256 := by norm_num
          rcases hpr.eq_one_or_self_of_dvd 2 hd <;> omega
        have hne255 : p ≠ 255 := fun heq => h255 (heq ▸ hp)
        have hne256 : p ≠ 256 := fun heq => h256 (heq ▸ hp)
        norm_num
        omega
      · have hp512 : 2 ^ 9 ≤ p + 1 := by rw [← hlv]; exact Nat.pow_log_le_self 2 (by omega)
        norm_num
        omega
  exact ⟨⟨0, hmem0⟩, hs1, lt_of_le_of_lt (Nat.pow_le_pow_left hcard 2) hsq_log⟩

private def ws257 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 256), (1, 3, 256), (3, 0, 6), (6, 3, 9), (9, 0, 18), (18, 1, 35),
    (35, 9, 61), (61, 35, 87), (87, 6, 168), (168, 18, 61), (256, 87, 168)]

private theorem ws257_ok : checkWitnessS1 257 ws257 = true := by
  decide

private lemma exists_good_s1 {p : ℕ} (hp : p.Prime) (hp61 : 61 < p) (hp79 : p ≠ 79) :
    ∃ A : Finset (ZMod p),
      A.Nonempty ∧ IsS1Type p A ∧ (∀ a ∈ A, a ≠ 0) ∧ A.card ^ 2 < p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ⟨S, hSne, hS1, hSsq⟩ :
      ∃ S : Finset (ZMod p), S.Nonempty ∧ IsS1Type p S ∧ S.card ^ 2 < p - 1 := by
    by_cases hp199 : 199 ≤ p
    · by_cases hp257 : p = 257
      · subst hp257
        exact set_of_checkWitnessS1 ws257_ok
      · exact ⟨sn1Set p, sn1Set_spec hp hp199 hp257⟩
    · have hp_lt : p < 199 := by omega
      have hcov := List.all_eq_true.mp small_prime_covered p (List.mem_range.mpr hp_lt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
        Bool.and_eq_true, Prod.exists] at hcov
      rcases hcov with ((hle | rfl) | ⟨d, hd, hdp, hmod⟩) | ⟨a, ws, hex, rfl⟩
      · omega
      · exact absurd rfl hp79
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · simp at hd
        · omega
      · exact set_of_checkWitnessS1 (List.all_eq_true.mp explicit_all_ok (a, ws) hex)
  have hSlt : S.card < p := by
    cases hsc : S.card with
    | zero => exact False.elim (Finset.Nonempty.ne_empty hSne (Finset.card_eq_zero.mp hsc))
    | succ k =>
      rw [hsc] at hSsq
      have h1 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      omega
  rcases exists_shift_ne_zero hSlt with ⟨s, hs⟩
  refine ⟨S.image (· + s), hSne.image _, isS1Type_shift hS1 s, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hs a ha
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left Finset.card_image_le 2) hSsq

private lemma basis_avoidance {p n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (hM : M.det ≠ 0)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAs1 : IsS1Type p A)
    (hAnz : ∀ a ∈ A, a ≠ 0) (hAsq : A.card ^ 2 < p - 1) :
    ∃ B : Fin (n + 1) → Finset (ZMod p),
      (∀ i, (B i).Nonempty ∧ IsS1Type p (B i) ∧ ∀ b ∈ B i, b ≠ 0) ∧
      ∀ x z : Fin (n + 1) → ZMod p,
        (∀ i, x i ∈ A) → (∀ i, z i ∈ B i) → x ≠ M.transpose.mulVec z := by
  let NZ : Finset (ZMod p) := Finset.univ.erase 0
  have hNZ : NZ.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let Lam := Fintype.piFinset (fun _ : Fin (n + 1) => NZ)
  have hLam : Lam.card = (p - 1) ^ (n + 1) := by
    simp [Lam, Fintype.card_piFinset, hNZ]
  let Svec := Fintype.piFinset (fun _ : Fin (n + 1) => A)
  have hSvec : Svec.card = A.card ^ (n + 1) := by
    simp [Svec, Fintype.card_piFinset]
  let Pairs := Svec ×ˢ Svec
  have hPairs : Pairs.card < Lam.card := by
    rw [Finset.card_product, hSvec, hLam, ← mul_pow, ← sq]
    exact Nat.pow_lt_pow_left hAsq (Nat.succ_ne_zero n)
  let badLam : (Fin (n + 1) → ZMod p) × (Fin (n + 1) → ZMod p) → (Fin (n + 1) → ZMod p) :=
    fun xy i => (M.transpose⁻¹.mulVec xy.1) i * (xy.2 i)⁻¹
  have hImg : (Pairs.image badLam).card < Lam.card :=
    lt_of_le_of_lt Finset.card_image_le hPairs
  have hEx : ∃ lam ∈ Lam, lam ∉ Pairs.image badLam := by
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card h) (not_le_of_gt hImg)
  rcases hEx with ⟨lam, hlam_mem, hlam_bad⟩
  have hlam_nz : ∀ i, lam i ≠ 0 := by
    intro i
    have hi := (Fintype.mem_piFinset.mp hlam_mem) i
    exact (Finset.mem_erase.mp hi).1
  refine ⟨fun i => A.image (lam i * ·), ?_, ?_⟩
  · intro i
    refine ⟨hAne.image _, isS1Type_smul hAs1 (hlam_nz i), ?_⟩
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    exact mul_ne_zero (hlam_nz i) (hAnz v hv)
  · intro x z hx hz heq
    have hz' : ∀ i, ∃ y, y ∈ A ∧ lam i * y = z i := fun i => Finset.mem_image.mp (hz i)
    choose y hyA hyz using hz'
    have hxy_mem : (x, y) ∈ Pairs :=
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hx, Fintype.mem_piFinset.mpr hyA⟩
    apply hlam_bad
    refine Finset.mem_image.mpr ⟨(x, y), hxy_mem, ?_⟩
    ext i
    have hMt_det : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hM
    have hinv : M.transpose⁻¹.mulVec x = z := by
      have : M.transpose⁻¹.mulVec (M.transpose.mulVec z) = z := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMt_det, Matrix.one_mulVec]
      rw [heq, this]
    simp only [badLam, hinv, ← hyz i]
    have hy_nz : y i ≠ 0 := hAnz (y i) (hyA i)
    calc (lam i * y i) * (y i)⁻¹ = lam i * (y i * (y i)⁻¹) := mul_assoc _ _ _
      _ = lam i * 1 := by rw [mul_inv_cancel₀ hy_nz]
      _ = lam i := mul_one _

private abbrev G (p m : ℕ) := Fin m → ZMod p

private noncomputable def gZ {p m : ℕ} (v : G p m) : AddMonoidAlgebra ℤ (G p m) :=
  AddMonoidAlgebra.single v 1

private noncomputable def gP {p m : ℕ} (v : G p m) : AddMonoidAlgebra (ZMod p) (G p m) :=
  AddMonoidAlgebra.single v 1

private noncomputable def tZ {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p)) :
    AddMonoidAlgebra ℤ (G p m) :=
  (∏ i : Fin m, (1 - gZ (Pi.single i 1))) * (∏ i : Fin m, (1 - gZ (M i)))

private noncomputable def tP {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p)) :
    AddMonoidAlgebra (ZMod p) (G p m) :=
  (∏ i : Fin m, (1 - gP (Pi.single i 1))) * (∏ i : Fin m, (1 - gP (M i)))

private def dotHom {p m : ℕ} (w : G p m) : G p m →+ ZMod p where
  toFun v := ∑ i, w i * v i
  map_zero' := by simp
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]

private lemma dotHom_single {p m : ℕ} (w : G p m) (i : Fin m) :
    dotHom w (Pi.single i 1) = w i := by
  simp [dotHom, Pi.single_apply]

private lemma dotHom_row {p m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p))
    (w : G p m) (i : Fin m) : dotHom w (M i) = M.mulVec w i := by
  simp only [dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

private lemma sum_single_zmod {p m : ℕ} [Fact p.Prime] (d : G p m) (hd : d ≠ 0) :
    ∃ k : ℤ, (∑ w : G p m, AddMonoidAlgebra.single (dotHom w d) (1 : ℤ)) =
      k • (∑ t : ZMod p, AddMonoidAlgebra.single t (1 : ℤ)) := by
  have hcoord : ∃ i : Fin m, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  rcases hcoord with ⟨i, hdi⟩
  let W0 : Finset (G p m) := Finset.univ.filter fun w : G p m => w i = 0
  have hbij : (∑ w : G p m, AddMonoidAlgebra.single (dotHom w d) (1 : ℤ)) =
      ∑ w0 ∈ W0, ∑ t : ZMod p,
        AddMonoidAlgebra.single (dotHom (Function.update w0 i t) d) (1 : ℤ) := by
    have hprod : (∑ w0 ∈ W0, ∑ t : ZMod p,
        AddMonoidAlgebra.single (dotHom (Function.update w0 i t) d) (1 : ℤ)) =
        ∑ p0 ∈ W0 ×ˢ (Finset.univ : Finset (ZMod p)),
          AddMonoidAlgebra.single (dotHom (Function.update p0.1 i p0.2) d) (1 : ℤ) :=
      (Finset.sum_product' W0 (Finset.univ : Finset (ZMod p))
        (fun w0 t => AddMonoidAlgebra.single (dotHom (Function.update w0 i t) d) (1 : ℤ))).symm
    rw [hprod]
    exact Finset.sum_bij (fun (w : G p m) _ => (Function.update w i 0, w i))
      (fun w _ => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩)
      (fun w1 _ w2 _ heq => by
        rcases Prod.mk.inj heq with ⟨hupd, hwi⟩
        ext j
        by_cases hj : j = i
        · subst hj; exact hwi
        · have := congrFun hupd j
          simpa [Function.update_of_ne hj] using this)
      (fun p0 hp0 => by
        rcases p0 with ⟨w0, t⟩
        rcases Finset.mem_product.mp hp0 with ⟨hw0, _⟩
        have hw0i : w0 i = 0 := (Finset.mem_filter.mp hw0).2
        refine ⟨Function.update w0 i t, Finset.mem_univ _, Prod.ext ?_ (by simp)⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [hw0i]
        · simp [Function.update_of_ne hj])
      (fun w _ => by
        congr 2
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp)
  have hinner : ∀ w0 ∈ W0,
      (∑ t : ZMod p, AddMonoidAlgebra.single (dotHom (Function.update w0 i t) d) (1 : ℤ)) =
      ∑ t : ZMod p, AddMonoidAlgebra.single t (1 : ℤ) := by
    intro w0 hw0
    have hw0i : w0 i = 0 := (Finset.mem_filter.mp hw0).2
    have hlin : ∀ t : ZMod p,
        dotHom (Function.update w0 i t) d = t * d i + dotHom w0 d := by
      intro t
      simp only [dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => w0 j * d j) (Finset.mem_univ i)]
      simp only [Function.update_self, hw0i, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp_rw [hlin]
    let e : ZMod p ≃ ZMod p :=
      (Equiv.mulRight₀ (d i) hdi).trans (Equiv.addRight (dotHom w0 d))
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hbij, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  exact ⟨(W0.card : ℤ), by simp [zsmul_eq_mul]⟩

private lemma sum_exists_smul {α R : Type*} [DecidableEq α] [AddCommMonoid R] [Module ℤ R]
    (s : Finset α) (f : α → R) (N : R) (hf : ∀ a ∈ s, ∃ k : ℤ, f a = k • N) :
    ∃ k : ℤ, (∑ a ∈ s, f a) = k • N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨k1, hk1⟩
    rcases ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    rw [Finset.sum_insert has, hk1, hk2, add_smul]

private lemma prod_one_sub_p_one {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (M : Matrix (Fin m) (Fin m) (ZMod p))
    (hfail : ∀ x : G p m, (∃ i, x i = 0) ∨ (∃ i, M.mulVec x i = 0)) :
    tP M = 0 := by
  have hp_pos : (0 : ℤ) < p := by omega
  have hZ : tZ M = 0 := by
    have heval : ∀ w : G p m,
        AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w) (tZ M) = 0 := by
      intro w
      rw [tZ, map_mul, map_prod, map_prod]
      rcases hfail w with ⟨i, hwi⟩ | ⟨i, hMwi⟩
      · have hzero : AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w)
            (1 - gZ (Pi.single i 1)) = 0 := by
          simp only [map_sub, map_one, gZ, AddMonoidAlgebra.mapDomainRingHom_apply,
            AddMonoidAlgebra.mapDomain_single, dotHom_single, hwi]
          rw [AddMonoidAlgebra.one_def, sub_self]
        have hprod : (∏ j : Fin m, AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w)
            (1 - gZ (Pi.single j 1))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        rw [hprod, zero_mul]
      · have hzero : AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w) (1 - gZ (M i)) = 0 := by
          simp only [map_sub, map_one, gZ, AddMonoidAlgebra.mapDomainRingHom_apply,
            AddMonoidAlgebra.mapDomain_single, dotHom_row, hMwi]
          rw [AddMonoidAlgebra.one_def, sub_self]
        have hprod : (∏ j : Fin m, AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w)
            (1 - gZ (M j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        rw [hprod, mul_zero]
    ext u
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hsum_w : (∑ w : G p m, AddMonoidAlgebra.single (-(dotHom w u)) (1 : ℤ) *
        AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w) (tZ M)) = 0 := by
      simp [heval]
    have hexpand : (∑ w : G p m, AddMonoidAlgebra.single (-(dotHom w u)) (1 : ℤ) *
        AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w) (tZ M)) =
        ∑ v : G p m, (tZ M).coeff v •
          (∑ w : G p m, AddMonoidAlgebra.single (dotHom w (v - u)) (1 : ℤ)) := by
      have ht_sum : ∀ w : G p m, AddMonoidAlgebra.mapDomainRingHom ℤ (dotHom w) (tZ M) =
          ∑ v : G p m, AddMonoidAlgebra.single (dotHom w v) ((tZ M).coeff v) := by
        intro w
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (tZ M)]
        rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _), map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      simp_rw [ht_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, one_mul, map_sub, add_comm (-(dotHom w u)),
        ← sub_eq_add_neg]
      ext z
      simp [AddMonoidAlgebra.coeff_single]
    rw [hexpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hsum_w
    have hu_term : (tZ M).coeff u •
        (∑ w : G p m, AddMonoidAlgebra.single (dotHom w (u - u)) (1 : ℤ)) =
        ((tZ M).coeff u * (p : ℤ) ^ m) • AddMonoidAlgebra.single (0 : ZMod p) (1 : ℤ) := by
      have hcard : (Finset.univ : Finset (G p m)).card = p ^ m := by
        simp [ZMod.card]
      simp only [sub_self, map_zero, Finset.sum_const, hcard, nsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    let traceN : AddMonoidAlgebra ℤ (ZMod p) :=
      ∑ t : ZMod p, AddMonoidAlgebra.single t (1 : ℤ)
    have hrest : ∃ k : ℤ,
        (∑ v ∈ Finset.univ.erase u, (tZ M).coeff v •
          (∑ w : G p m, AddMonoidAlgebra.single (dotHom w (v - u)) (1 : ℤ))) =
        k • traceN := by
      refine sum_exists_smul _ _ traceN fun v hv => ?_
      have hne : v - u ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hv).1
      rcases sum_single_zmod (v - u) hne with ⟨kv, hkv⟩
      exact ⟨(tZ M).coeff v * kv, by rw [hkv, smul_smul]⟩
    rcases hrest with ⟨k, hk⟩
    rw [hu_term, hk] at hsum_w
    have heval_diff := congrArg (fun φ : AddMonoidAlgebra ℤ (ZMod p) =>
      φ.coeff 0 - φ.coeff 1) hsum_w
    have hne01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have hs0_0 : (AddMonoidAlgebra.single (0 : ZMod p) (1 : ℤ)).coeff 0 = 1 := by
      simp [AddMonoidAlgebra.coeff_single]
    have hs0_1 : (AddMonoidAlgebra.single (0 : ZMod p) (1 : ℤ)).coeff 1 = 0 := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro h; exact absurd h hne01
    have hN_c : ∀ a : ZMod p, traceN.coeff a = 1 := by
      intro a
      simp [traceN, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, hs0_0, hs0_1, hN_c, mul_one, mul_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at heval_diff
    have hev : (tZ M).coeff u * (p : ℤ) ^ m = 0 := by linarith
    have hpm : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m (by omega)
    exact (mul_eq_zero.mp hev).resolve_right hpm
  let toMod : AddMonoidAlgebra ℤ (G p m) →ₐ[ℤ] AddMonoidAlgebra (ZMod p) (G p m) :=
    AddMonoidAlgebra.lift ℤ (AddMonoidAlgebra (ZMod p) (G p m)) (G p m)
      { toFun := fun x => gP (Multiplicative.toAdd x)
        map_one' := by simp [gP]; rfl
        map_mul' := fun x y => by
          simp [gP, AddMonoidAlgebra.single_mul_single] }
  have htoMod_g : ∀ v : G p m, toMod (gZ v) = gP v := by
    intro v
    dsimp [toMod, gZ]
    rw [AddMonoidAlgebra.lift_single]
    simp [one_smul]
    rfl
  have hcast : toMod (tZ M) = tP M := by
    simp only [tZ, tP, map_mul, map_prod, map_sub, map_one, htoMod_g]
  rw [← hcast, hZ, map_zero]

private lemma single_sub_nsmul_dvd {p m : ℕ} (r : ℕ) (v : G p m) :
    ∃ q : AddMonoidAlgebra (ZMod p) (G p m),
      (1 - gP (r • v)) = (1 - gP v) * q := by
  induction r with
  | zero =>
    refine ⟨0, ?_⟩
    rw [zero_nsmul, gP, ← AddMonoidAlgebra.one_def, sub_self, mul_zero]
  | succ r ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q + gP (r • v), ?_⟩
    rw [mul_add, ← hq, succ_nsmul']
    have hmul : (1 - gP v) * gP (r • v) = gP (r • v) - gP (v + r • v) := by
      simp [sub_mul, gP, AddMonoidAlgebra.single_mul_single]
    rw [hmul]
    ring

private lemma single_sub_smul_dvd {p m : ℕ} [Fact p.Prime] {c : ZMod p} (v : G p m) :
    ∃ q : AddMonoidAlgebra (ZMod p) (G p m),
      (1 - gP (c • v)) = (1 - gP v) * q := by
  have hval : c.val • v = c • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) c.val v, ZMod.natCast_zmod_val]
  rw [← hval]
  exact single_sub_nsmul_dvd c.val v

private lemma prod_one_sub_gP {p m : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → G p m) :
    (∏ i ∈ s, (1 - gP (v i))) =
      ∑ t ∈ s.powerset, ((-1 : ZMod p) ^ t.card) • gP (∑ i ∈ t, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [gP]; rfl
  | @insert a s has ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht hti
      rcases Finset.mem_image.mp hti with ⟨u, _, rfl⟩
      exact has (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
    rw [Finset.prod_insert has, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => has (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat, pow_succ, mul_neg_one]
      ext w
      simp [gP, AddMonoidAlgebra.single_mul_single, smul_eq_mul]
    · intro u hu w hw heq
      have hau : a ∉ u := fun h => has (Finset.mem_powerset.mp hu h)
      have haw : a ∉ w := fun h => has (Finset.mem_powerset.mp hw h)
      calc u = (insert a u).erase a := (Finset.erase_insert hau).symm
        _ = (insert a w).erase a := congrArg (Finset.erase · a) heq
        _ = w := Finset.erase_insert haw

private lemma coeff_prod_mul_expand {p m : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (v₁ : ι₁ → G p m) (s₂ : Finset ι₂) (v₂ : ι₂ → G p m) (w : G p m) :
    ((∏ i ∈ s₁, (1 - gP (v₁ i))) * (∏ j ∈ s₂, (1 - gP (v₂ j)))).coeff w =
      ∑ t₁ ∈ s₁.powerset, ∑ t₂ ∈ s₂.powerset,
        (-1 : ZMod p) ^ (t₁.card + t₂.card) *
          (if (∑ i ∈ t₁, v₁ i) + (∑ j ∈ t₂, v₂ j) = w then 1 else 0) := by
  rw [prod_one_sub_gP, prod_one_sub_gP, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  have hmul : (((-1 : ZMod p) ^ t₁.card • gP (∑ i ∈ t₁, v₁ i)) *
      ((-1 : ZMod p) ^ t₂.card • gP (∑ j ∈ t₂, v₂ j))) =
      ((-1 : ZMod p) ^ (t₁.card + t₂.card)) •
        gP ((∑ i ∈ t₁, v₁ i) + (∑ j ∈ t₂, v₂ j)) := by
    dsimp only [gP]
    rw [smul_mul_smul_comm, ← pow_add, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, gP,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]

private lemma one_drop_row {p n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (hM : M.det ≠ 0)
    (hT : tP M = 0)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAs1 : IsS1Type p A)
    (hAnz : ∀ a ∈ A, a ≠ 0) (hAsq : A.card ^ 2 < p - 1) :
    ∃ j : Fin (n + 1),
      (∏ i : Fin (n + 1), (1 - gP (Pi.single i 1))) *
        (∏ i ∈ Finset.univ.erase j, (1 - gP (M i))) = 0 := by
  rcases basis_avoidance M hM hAne hAs1 hAnz hAsq with ⟨B, hB, hAvoid⟩
  let Sfin : Finset (G p (n + 1)) := Fintype.piFinset fun _ => A
  have hSfin_ne : Sfin.Nonempty := by
    rcases hAne with ⟨a0, ha0⟩
    exact ⟨fun _ => a0, Fintype.mem_piFinset.mpr fun _ => ha0⟩
  let zof : G p (n + 1) → G p (n + 1) := fun v => M.transpose⁻¹.mulVec v
  let Iof : G p (n + 1) → Finset (Fin (n + 1)) :=
    fun v => Finset.univ.filter fun i => zof v i ∈ B i
  rcases Finset.exists_max_image Sfin (fun v => (Iof v).card) hSfin_ne with ⟨u, huS, huMax⟩
  have hu_lt : (Iof u).card < n + 1 := by
    by_contra hge
    have hcard_eq : (Iof u).card = Fintype.card (Fin (n + 1)) := by
      have hle := Finset.card_le_univ (Iof u)
      rw [Fintype.card_fin] at hle ⊢
      omega
    have hfull : Iof u = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
    have hzB : ∀ i, zof u i ∈ B i := fun i => by
      have : i ∈ Iof u := by rw [hfull]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    have hMt_det : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hM
    have hrec : u = M.transpose.mulVec (zof u) := by
      dsimp [zof]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMt_det, Matrix.one_mulVec]
    exact hAvoid u (zof u) (Fintype.mem_piFinset.mp huS) hzB hrec
  have hex_j : ∃ j : Fin (n + 1), j ∉ Iof u := by
    by_contra h
    push Not at h
    have : Iof u = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [this, Finset.card_univ, Fintype.card_fin] at hu_lt
    omega
  rcases hex_j with ⟨j, hjI⟩
  have hjnot : zof u j ∉ B j := fun h => hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  have hlam : ∀ i : Fin (n + 1), ∃ d : ZMod p, d ≠ 0 ∧
      ∀ r : ZMod p, r = 0 ∨ r = 1 ∨ r = -1 → u i + r * d ∈ A :=
    fun i => isS1Type_step hAs1 (Fintype.mem_piFinset.mp huS i)
  choose lam hlam_nz hlam_step using hlam
  have hmu : ∀ i : Fin (n + 1), ∃ d : ZMod p, d ≠ 0 ∧
      ((i ∈ Iof u → ∀ r : ZMod p, r = 0 ∨ r = 1 ∨ r = -1 → zof u i + r * d ∈ B i) ∧
       (i = j → zof u j + d ∈ B j)) := by
    intro i
    by_cases hij : i = j
    · subst hij
      rcases (hB i).1 with ⟨bi, hbi⟩
      refine ⟨bi - zof u i, sub_ne_zero.mpr (fun h => hjnot (by rwa [← h])), ?_⟩
      refine ⟨fun hi => absurd hi hjI, fun _ => ?_⟩
      simpa [add_sub_cancel] using hbi
    · by_cases hiI : i ∈ Iof u
      · have hziB : zof u i ∈ B i := (Finset.mem_filter.mp hiI).2
        rcases isS1Type_step (hB i).2.1 hziB with ⟨d, hd, hst⟩
        exact ⟨d, hd, ⟨fun _ => hst, fun h => absurd h hij⟩⟩
      · exact ⟨1, one_ne_zero, ⟨fun h => absurd h hiI, fun h => absurd h hij⟩⟩
  choose mu hmu_nz hmu_prop using hmu
  let sJ : Finset (Fin (n + 1)) := Finset.univ.erase j
  let L1 : AddMonoidAlgebra (ZMod p) (G p (n + 1)) :=
    ∏ i : Fin (n + 1), (1 - gP (lam i • Pi.single i 1))
  let L2 : AddMonoidAlgebra (ZMod p) (G p (n + 1)) :=
    ∏ i ∈ sJ, (1 - gP (mu i • M i))
  have hL_full : L1 * (L2 * (1 - gP (mu j • M j))) = 0 := by
    have he : ∀ i : Fin (n + 1),
        ∃ qe : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
          (1 - gP (lam i • Pi.single i 1)) = (1 - gP (Pi.single i 1)) * qe :=
      fun i => single_sub_smul_dvd (Pi.single i 1)
    have ha : ∀ i : Fin (n + 1),
        ∃ qa : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
          (1 - gP (mu i • M i)) = (1 - gP (M i)) * qa :=
      fun i => single_sub_smul_dvd (M i)
    choose qe hqe using he
    choose qa hqa using ha
    have hL2_full : L2 * (1 - gP (mu j • M j)) =
        ∏ i : Fin (n + 1), (1 - gP (mu i • M i)) := by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun i => 1 - gP (mu i • M i)) (Finset.mem_univ j)
    rw [hL2_full]
    have hp1 : L1 = (∏ i : Fin (n + 1), (1 - gP (Pi.single i 1))) * (∏ i : Fin (n + 1), qe i) := by
      dsimp [L1]
      simp_rw [hqe, Finset.prod_mul_distrib]
    have hp2 : (∏ i : Fin (n + 1), (1 - gP (mu i • M i))) =
        (∏ i : Fin (n + 1), (1 - gP (M i))) * (∏ i : Fin (n + 1), qa i) := by
      simp_rw [hqa, Finset.prod_mul_distrib]
    rw [hp1, hp2]
    have hrearr : ((∏ i : Fin (n + 1), (1 - gP (Pi.single i 1))) * (∏ i, qe i)) *
        ((∏ i, (1 - gP (M i))) * (∏ i, qa i)) =
        tP M * ((∏ i, qe i) * (∏ i, qa i)) := by
      dsimp [tP]
      ring
    rw [hrearr, hT, zero_mul]
  have hL12 : L1 * L2 = 0 := by
    have hsupp : ∀ w : G p (n + 1),
        (∃ k1 ∈ Finset.univ.powerset, ∃ k2 ∈ sJ.powerset,
          w = (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i)) →
        (L1 * L2).coeff w = 0 := by
      rintro w ⟨k1, _, k2, hk2, rfl⟩
      have hk2_j : j ∉ k2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hk2 h)).1 rfl
      let w0 := (∑ i ∈ k1, lam i • Pi.single i 1) +
        (∑ i ∈ insert j k2, mu i • M i)
      have hw0_eq : (L1 * (L2 * (1 - gP (mu j • M j)))).coeff w0 = 0 := by
        rw [hL_full, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hL2_full : L2 * (1 - gP (mu j • M j)) =
          ∏ i : Fin (n + 1), (1 - gP (mu i • M i)) := by
        rw [mul_comm]
        exact Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)
      rw [hL2_full, coeff_prod_mul_expand] at hw0_eq
      have hj_nsJ : j ∉ sJ := Finset.notMem_erase j _
      have huniv_pow : (Finset.univ : Finset (Fin (n + 1))).powerset =
          sJ.powerset ∪ sJ.powerset.image (insert j) := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
        exact Finset.powerset_insert sJ j
      have hdisj : Disjoint sJ.powerset (sJ.powerset.image (insert j)) := by
        rw [Finset.disjoint_left]
        intro t ht hti
        rcases Finset.mem_image.mp hti with ⟨u', _, rfl⟩
        exact hj_nsJ (Finset.mem_powerset.mp ht (Finset.mem_insert_self j u'))
      have hvanish : ∀ l1 ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
          ∀ l2 ∈ sJ.powerset,
            (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) ≠ w0 := by
        intro l1 _ l2 hl2 heqw
        have hl2j : j ∉ l2 := fun h => hj_nsJ (Finset.mem_powerset.mp hl2 h)
        let lhs := u + ((∑ i ∈ l1, lam i • Pi.single i 1) - (∑ i ∈ k1, lam i • Pi.single i 1))
        let rhs := u + ((∑ i ∈ insert j k2, mu i • M i) - (∑ i ∈ l2, mu i • M i))
        have hlr : lhs = rhs := by
          dsimp [lhs, rhs]
          have hsub_eq : (∑ i ∈ l1, lam i • Pi.single i 1) - (∑ i ∈ k1, lam i • Pi.single i 1) =
              (∑ i ∈ insert j k2, mu i • M i) - (∑ i ∈ l2, mu i • M i) := by
            rw [sub_eq_sub_iff_add_eq_add]
            calc (∑ i ∈ l1, lam i • Pi.single i 1) + ∑ i ∈ l2, mu i • M i
                = w0 := heqw
              _ = (∑ i ∈ insert j k2, mu i • M i) + ∑ i ∈ k1, lam i • Pi.single i 1 := by
                  dsimp [w0]; abel
          rw [hsub_eq]
        have hlhs_S : lhs ∈ Sfin := by
          rw [Fintype.mem_piFinset]
          intro i
          have hci : lhs i = u i + ((if i ∈ l1 then (1 : ZMod p) else 0) -
              (if i ∈ k1 then (1 : ZMod p) else 0)) * lam i := by
            simp only [lhs, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
            simp only [Finset.sum_ite_eq]
            split_ifs <;> ring
          rw [hci]
          refine hlam_step i _ ?_
          split_ifs <;> simp
        have hMt_det : IsUnit M.transpose.det := by
          rw [Matrix.det_transpose]
          exact isUnit_iff_ne_zero.mpr hM
        have hz_lhs : ∀ i, zof lhs i = zof u i +
            ((if i ∈ insert j k2 then (1 : ZMod p) else 0) -
             (if i ∈ l2 then (1 : ZMod p) else 0)) * mu i := by
          intro i
          have hsum_row : ∀ (t : Finset (Fin (n + 1))),
              (∑ r ∈ t, mu r • M r) = M.transpose.mulVec (fun r => if r ∈ t then mu r else 0) := by
            intro t
            ext c
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
              dotProduct, Matrix.transpose_apply]
            have hite : (∑ r ∈ t, mu r * M r c) =
                ∑ r : Fin (n + 1), if r ∈ t then mu r * M r c else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hite]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
          have hu_eq : u = M.transpose.mulVec (zof u) := by
            dsimp [zof]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMt_det, Matrix.one_mulVec]
          have hrhs_mv : rhs = M.transpose.mulVec (fun r => zof u r +
              ((if r ∈ insert j k2 then (1 : ZMod p) else 0) -
               (if r ∈ l2 then (1 : ZMod p) else 0)) * mu r) := by
            dsimp [rhs]
            conv_lhs => rw [hu_eq, hsum_row, hsum_row, ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
            congr 1
            ext r
            simp only [Pi.add_apply, Pi.sub_apply]
            split_ifs <;> ring
          rw [hlr, hrhs_mv]
          have hzinj : ∀ v, zof (M.transpose.mulVec v) = v := fun v => by
            dsimp [zof]
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMt_det, Matrix.one_mulVec]
          rw [hzinj]
        have hIsub : insert j (Iof u) ⊆ Iof lhs := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hz_lhs i]
          rcases Finset.mem_insert.mp hi with rfl | hiI
          · have h1 : (if i ∈ insert i k2 then (1 : ZMod p) else 0) = 1 := by simp
            have h2 : (if i ∈ l2 then (1 : ZMod p) else 0) = 0 := by simp [hl2j]
            rw [h1, h2, sub_zero, one_mul]
            exact (hmu_prop i).2 rfl
          · refine (hmu_prop i).1 hiI _ ?_
            split_ifs <;> simp
        have hle := Finset.card_le_card hIsub
        rw [Finset.card_insert_of_notMem hjI] at hle
        exact absurd (huMax lhs hlhs_S) (not_le_of_gt hle)
      have hterm_rewrite : ∀ l1 : Finset (Fin (n + 1)),
          (∑ l2 ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            (-1 : ZMod p) ^ (l1.card + l2.card) *
              (if (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) = w0
                then 1 else 0)) =
          - ∑ l2 ∈ sJ.powerset,
            (-1 : ZMod p) ^ (l1.card + l2.card) *
              (if (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) =
                (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i) then 1 else 0) := by
        intro l1
        rw [huniv_pow, Finset.sum_union hdisj]
        have hz1 : (∑ l2 ∈ sJ.powerset, (-1 : ZMod p) ^ (l1.card + l2.card) *
            (if (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) = w0
              then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun l2 hl2 => ?_
          have hne := hvanish l1 (Finset.mem_powerset.mpr (Finset.subset_univ _)) l2 hl2
          simp [hne]
        rw [hz1, zero_add, Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun l2 hl2 => ?_
          have hl2j : j ∉ l2 := fun h => hj_nsJ (Finset.mem_powerset.mp hl2 h)
          rw [Finset.card_insert_of_notMem hl2j, Nat.add_succ, pow_succ, mul_neg_one, neg_mul]
          have hsum_ins : (∑ i ∈ insert j l2, mu i • M i) =
              mu j • M j + ∑ i ∈ l2, mu i • M i := Finset.sum_insert hl2j
          have hcond : ((∑ i ∈ l1, lam i • Pi.single i 1) +
              (∑ i ∈ insert j l2, mu i • M i) = w0) ↔
              ((∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) =
              (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i)) := by
            have hk_ins : (∑ i ∈ insert j k2, mu i • M i) =
                mu j • M j + ∑ i ∈ k2, mu i • M i := Finset.sum_insert hk2_j
            dsimp [w0]
            rw [hsum_ins, hk_ins]
            constructor <;> intro he
            · exact add_right_cancel (by
                calc (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) + mu j • M j
                    = (∑ i ∈ l1, lam i • Pi.single i 1) +
                        (mu j • M j + ∑ i ∈ l2, mu i • M i) := by abel
                  _ = (∑ i ∈ k1, lam i • Pi.single i 1) +
                        (mu j • M j + ∑ i ∈ k2, mu i • M i) := he
                  _ = (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i) + mu j • M j :=
                        by abel)
            · calc (∑ i ∈ l1, lam i • Pi.single i 1) + (mu j • M j + ∑ i ∈ l2, mu i • M i)
                  = (∑ i ∈ l1, lam i • Pi.single i 1) + (∑ i ∈ l2, mu i • M i) + mu j • M j :=
                      by abel
                _ = (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i) + mu j • M j :=
                      by rw [he]
                _ = (∑ i ∈ k1, lam i • Pi.single i 1) + (mu j • M j + ∑ i ∈ k2, mu i • M i) :=
                      by abel
          rw [if_congr hcond rfl rfl]
        · intro u1 hu1 u2 hu2 hequ
          have h1 : j ∉ u1 := fun h => hj_nsJ (Finset.mem_powerset.mp hu1 h)
          have h2 : j ∉ u2 := fun h => hj_nsJ (Finset.mem_powerset.mp hu2 h)
          calc u1 = (insert j u1).erase j := (Finset.erase_insert h1).symm
            _ = (insert j u2).erase j := congrArg (Finset.erase · j) hequ
            _ = u2 := Finset.erase_insert h2
      simp_rw [hterm_rewrite, Finset.sum_neg_distrib, neg_eq_zero] at hw0_eq
      rw [coeff_prod_mul_expand]
      exact hw0_eq
    ext w
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_prod_mul_expand]
    by_cases hw : ∃ k1 ∈ Finset.univ.powerset, ∃ k2 ∈ sJ.powerset,
        w = (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i)
    · have := hsupp w hw
      rwa [coeff_prod_mul_expand] at this
    · refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 hk2 => ?_
      have hneq : (∑ i ∈ k1, lam i • Pi.single i 1) + (∑ i ∈ k2, mu i • M i) ≠ w :=
        fun h => hw ⟨k1, hk1, k2, hk2, h.symm⟩
      split_ifs with heqw'
      · exact absurd heqw' hneq
      · exact mul_zero _
  have he_inv : ∀ i : Fin (n + 1),
      ∃ qe : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
        (1 - gP (Pi.single i 1)) = (1 - gP (lam i • Pi.single i 1)) * qe := by
    intro i
    have hi : (lam i)⁻¹ • (lam i • Pi.single i 1) = Pi.single i 1 := by
      rw [smul_smul, inv_mul_cancel₀ (hlam_nz i), one_smul]
    rcases single_sub_smul_dvd (c := (lam i)⁻¹) (lam i • Pi.single i 1) with ⟨qe, hqe⟩
    rw [hi] at hqe
    exact ⟨qe, hqe⟩
  have ha_inv : ∀ i : Fin (n + 1),
      ∃ qa : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
        (1 - gP (M i)) = (1 - gP (mu i • M i)) * qa := by
    intro i
    have hi : (mu i)⁻¹ • (mu i • M i) = M i := by
      rw [smul_smul, inv_mul_cancel₀ (hmu_nz i), one_smul]
    rcases single_sub_smul_dvd (c := (mu i)⁻¹) (mu i • M i) with ⟨qa, hqa⟩
    rw [hi] at hqa
    exact ⟨qa, hqa⟩
  choose qe hqe using he_inv
  choose qa hqa using ha_inv
  refine ⟨j, ?_⟩
  have h1 : (∏ i : Fin (n + 1), (1 - gP (Pi.single i 1))) = L1 * (∏ i, qe i) := by
    dsimp [L1]
    simp_rw [hqe, Finset.prod_mul_distrib]
  have h2 : (∏ i ∈ sJ, (1 - gP (M i))) = L2 * (∏ i ∈ sJ, qa i) := by
    dsimp [L2]
    simp_rw [hqa, Finset.prod_mul_distrib]
  rw [h1, show Finset.univ.erase j = sJ from rfl, h2]
  have hre : (L1 * ∏ i, qe i) * (L2 * ∏ i ∈ sJ, qa i) =
      (L1 * L2) * ((∏ i, qe i) * (∏ i ∈ sJ, qa i)) := by ring
  rw [hre, hL12, zero_mul]

private lemma coeff_single_mul {p m : ℕ} [Fact p.Prime] (u : G p m)
    (f : AddMonoidAlgebra (ZMod p) (G p m)) (w : G p m) :
    (gP u * f).coeff w = f.coeff (w - u) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _),
    Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ x : G p m,
      (gP u * AddMonoidAlgebra.single x (f.coeff x)).coeff w =
        if x = w - u then f.coeff x else 0 := by
    intro x
    rw [gP, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hinj : (u + x = w) ↔ (x = w - u) :=
      ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
    simp only [hinj]
  have hsum_single : (∑ x : G p m,
      (gP u * AddMonoidAlgebra.single x (f.coeff x)).coeff w) =
      ∑ x : G p m, if x = w - u then f.coeff x else 0 :=
    Finset.sum_congr rfl fun x _ => hterm x
  rw [hsum_single]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma coeff_one_sub_single_mul {p m : ℕ} [Fact p.Prime] (u : G p m)
    (f : AddMonoidAlgebra (ZMod p) (G p m)) (w : G p m) :
    ((1 - gP u) * f).coeff w = f.coeff w - f.coeff (w - u) := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_single_mul]

private def ins {p n : ℕ} (l : Fin (n + 1)) (t : ZMod p) (v' : G p n) : G p (n + 1) :=
  Fin.insertNth (α := fun _ => ZMod p) l t v'

private def projOp {p n : ℕ} [Fact p.Prime] (l : Fin (n + 1))
    (f : AddMonoidAlgebra (ZMod p) (G p (n + 1))) (v' : G p n) : ZMod p :=
  ∑ t : ZMod p, t * f.coeff (ins l t v')

private lemma projOp_zero {p n : ℕ} [Fact p.Prime] (l : Fin (n + 1)) (v' : G p n) :
    projOp l (0 : AddMonoidAlgebra (ZMod p) (G p (n + 1))) v' = 0 := by
  simp [projOp]

private lemma projOp_add {p n : ℕ} [Fact p.Prime] (l : Fin (n + 1))
    (f h : AddMonoidAlgebra (ZMod p) (G p (n + 1))) (v' : G p n) :
    projOp l (f + h) v' = projOp l f v' + projOp l h v' := by
  simp [projOp, AddMonoidAlgebra.coeff_add, mul_add, Finset.sum_add_distrib]

private def embHom {p n : ℕ} (l : Fin (n + 1)) : G p n →+ G p (n + 1) where
  toFun v' := ins l 0 v'
  map_zero' := by
    ext k
    by_cases hkl : k = l
    · rw [hkl]; simp [ins]
    · rcases Fin.exists_succAbove_eq hkl with ⟨c, rfl⟩; simp [ins]
  map_add' a b := by
    ext k
    by_cases hkl : k = l
    · rw [hkl]; simp [ins]
    · rcases Fin.exists_succAbove_eq hkl with ⟨c, rfl⟩; simp [ins]

private lemma insertNth_sub_single {p n : ℕ} (l : Fin (n + 1)) (t : ZMod p) (v' : G p n) :
    ins l t v' - Pi.single l (1 : ZMod p) = ins l (t - 1) v' := by
  ext k
  by_cases hkl : k = l
  · rw [hkl]; simp [ins]
  · rcases Fin.exists_succAbove_eq hkl with ⟨c, rfl⟩
    simp [ins, Fin.succAbove_ne]

private lemma projOp_sq_kill {p n : ℕ} [Fact p.Prime] (l : Fin (n + 1))
    (η : AddMonoidAlgebra (ZMod p) (G p (n + 1))) (v' : G p n) :
    projOp l ((1 - gP (Pi.single l 1)) * ((1 - gP (Pi.single l 1)) * η)) v' = 0 := by
  let el : G p (n + 1) := Pi.single l 1
  have hsub1 : ∀ t : ZMod p, ins l t v' - el = ins l (t - 1) v' :=
    fun t => insertNth_sub_single l t v'
  have hsub2 : ∀ t : ZMod p, ins l (t - 1) v' - el = ins l (t - 2) v' := by
    intro t
    rw [insertNth_sub_single]
    congr 1
    ring
  have hterm : ∀ t : ZMod p,
      ((1 - gP el) * ((1 - gP el) * η)).coeff (ins l t v') =
      η.coeff (ins l t v') - 2 * η.coeff (ins l (t - 1) v') + η.coeff (ins l (t - 2) v') := by
    intro t
    rw [coeff_one_sub_single_mul, coeff_one_sub_single_mul, coeff_one_sub_single_mul,
      hsub1, hsub2]
    ring
  simp only [projOp, el, hterm]
  let φ : ZMod p → ZMod p := fun t => η.coeff (ins l t v')
  have hsum_rew : (∑ t : ZMod p, t * (φ t - 2 * φ (t - 1) + φ (t - 2))) =
      (∑ t : ZMod p, t * φ t) - 2 * (∑ t : ZMod p, t * φ (t - 1)) +
        (∑ t : ZMod p, t * φ (t - 2)) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hs1 : (∑ t : ZMod p, t * φ (t - 1)) = ∑ u : ZMod p, (u + 1) * φ u :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun x => by simp)
  have hs2 : (∑ t : ZMod p, t * φ (t - 2)) = ∑ u : ZMod p, (u + 2) * φ u :=
    Fintype.sum_equiv (Equiv.subRight 2) _ _ (fun x => by simp)
  rw [hsum_rew, hs1, hs2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  ring

private lemma projOp_one_sub_embed {p n : ℕ} [Fact p.Prime] (l : Fin (n + 1))
    (ψ : AddMonoidAlgebra (ZMod p) (G p n)) (v' : G p n) :
    projOp l ((1 - gP (Pi.single l 1)) *
      AddMonoidAlgebra.mapDomainRingHom (ZMod p) (embHom l) ψ) v' = -ψ.coeff v' := by
  have hcoeff : ∀ t : ZMod p, ∀ w' : G p n,
      (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (embHom l) ψ).coeff (ins l t w') =
        if t = 0 then ψ.coeff w' else 0 := by
    intro t w'
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single ψ]
    rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _), map_sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ x : G p n,
        (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (embHom l)
          (AddMonoidAlgebra.single x (ψ.coeff x))).coeff (ins l t w') =
          if t = 0 ∧ x = w' then ψ.coeff x else 0 := by
      intro x
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have heq : (embHom l x = ins l t w') ↔ (t = 0 ∧ x = w') := by
        constructor
        · intro h
          have hl := congrFun h l
          simp only [embHom, ins, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Fin.insertNth_apply_same] at hl
          refine ⟨hl.symm, ?_⟩
          ext c
          have hc := congrFun h (l.succAbove c)
          simpa [embHom, ins] using hc
        · rintro ⟨rfl, rfl⟩
          rfl
      simp_rw [heq]
    have hcong : (∑ x : G p n,
        (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (embHom l)
          (AddMonoidAlgebra.single x (ψ.coeff x))).coeff (ins l t w')) =
        ∑ x : G p n, if t = 0 ∧ x = w' then ψ.coeff x else 0 :=
      Finset.sum_congr rfl fun x _ => hterm x
    rw [hcong]
    rw [Finset.sum_eq_single w']
    · split_ifs <;> simp_all
    · intro x _ hne
      simp [hne]
    · intro hw'
      exact absurd (Finset.mem_univ w') hw'
  simp only [projOp, coeff_one_sub_single_mul, insertNth_sub_single, hcoeff]
  have hsum_t : (∑ t : ZMod p, t * ((if t = 0 then ψ.coeff v' else 0) -
      (if t - 1 = 0 then ψ.coeff v' else 0))) = -ψ.coeff v' := by
    have h1 : ∀ t : ZMod p, (t - 1 = 0) ↔ (t = 1) := fun t => sub_eq_zero
    simp_rw [h1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  exact hsum_t

private lemma prod_add_mul {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (a b : ι → R) (x : R) :
    ∃ q : R, (∏ i ∈ s, (a i + x * b i)) = (∏ i ∈ s, a i) + x * q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s his ih =>
    rcases ih with ⟨q, hq⟩
    rw [Finset.prod_insert his, Finset.prod_insert his, hq]
    refine ⟨a i * q + b i * ((∏ j ∈ s, a j) + x * q), ?_⟩
    ring

private lemma tP_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAs1 : IsS1Type p A)
    (hAnz : ∀ a ∈ A, a ≠ 0) (hAsq : A.card ^ 2 < p - 1) :
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod p)), M.det ≠ 0 → tP M ≠ 0
  | 0, M, _ => by
    intro h0
    have heval : (1 : AddMonoidAlgebra (ZMod p) (G p 0)).coeff 0 = 0 := by
      have ht : tP M = 1 := by simp [tP]
      rw [← ht, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at heval
  | n + 1, M, hM => by
    intro hT
    rcases one_drop_row M hM hT hAne hAs1 hAnz hAsq with ⟨j, hdrop⟩
    have hex_l : ∃ l : Fin (n + 1), (M.submatrix j.succAbove l.succAbove).det ≠ 0 := by
      by_contra h
      push Not at h
      apply hM
      rw [Matrix.det_succ_row M j]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [h l, mul_zero]
    rcases hex_l with ⟨l, hM'⟩
    let M' := M.submatrix j.succAbove l.succAbove
    let emb : G p n →+ G p (n + 1) := embHom l
    let phi := AddMonoidAlgebra.mapDomainRingHom (ZMod p) emb
    let el : G p (n + 1) := Pi.single l 1
    have hemb_single : ∀ c : Fin n, emb (Pi.single c 1) = Pi.single (l.succAbove c) 1 := by
      intro c
      ext k
      by_cases hkl : k = l
      · rw [hkl]; simp [emb, embHom, ins, (Fin.succAbove_ne l c).symm]
      · rcases Fin.exists_succAbove_eq hkl with ⟨c', rfl⟩
        simp [emb, embHom, ins, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have hprod_e : (∏ i : Fin (n + 1), (1 - gP (Pi.single i 1))) =
        (1 - gP el) * phi (∏ c : Fin n, (1 - gP (Pi.single c 1))) := by
      rw [Fin.prod_univ_succAbove _ l, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      dsimp only [phi, gP]
      rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, hemb_single c]
    have hrow_decomp : ∀ r : Fin n,
        M (j.succAbove r) = emb (M' r) + (M (j.succAbove r) l) • el := by
      intro r
      ext k
      by_cases hkl : k = l
      · rw [hkl]; simp [emb, embHom, ins, el]
      · rcases Fin.exists_succAbove_eq hkl with ⟨c, rfl⟩
        simp [emb, embHom, ins, el, M', Matrix.submatrix_apply, Fin.succAbove_ne]
    have hterm_a : ∀ r : Fin n, ∃ q : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
        (1 - gP (M (j.succAbove r))) = phi (1 - gP (M' r)) + (1 - gP el) * q := by
      intro r
      rcases single_sub_smul_dvd (c := M (j.succAbove r) l) el with ⟨q, hq⟩
      refine ⟨gP (emb (M' r)) * q, ?_⟩
      rw [hrow_decomp r]
      have hsub_add : 1 - gP (emb (M' r) + (M (j.succAbove r) l) • el) =
          (1 - gP (emb (M' r))) +
            gP (emb (M' r)) * (1 - gP ((M (j.succAbove r) l) • el)) := by
        have hmul : gP (emb (M' r)) * (1 - gP ((M (j.succAbove r) l) • el)) =
            gP (emb (M' r)) - gP (emb (M' r) + (M (j.succAbove r) l) • el) := by
          simp [mul_sub, gP, AddMonoidAlgebra.single_mul_single]
        rw [hmul]
        ring
      rw [hsub_add, hq, ← mul_assoc, mul_comm (gP (emb (M' r))) (1 - gP el), mul_assoc]
      congr 1
      dsimp only [phi, gP]
      rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
    choose qr hqr using hterm_a
    have hprod_a_erase : (∏ i ∈ Finset.univ.erase j, (1 - gP (M i))) =
        ∏ r : Fin n, (1 - gP (M (j.succAbove r))) := by
      refine (Finset.prod_bij (fun r _ => j.succAbove r) ?_ ?_ ?_ ?_).symm
      · intro r _
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, Finset.mem_univ _⟩
      · intro r1 _ r2 _ heq
        exact Fin.succAbove_right_injective heq
      · intro i hi
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1 with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _
        rfl
    have hprod_a : ∃ Q : AddMonoidAlgebra (ZMod p) (G p (n + 1)),
        (∏ i ∈ Finset.univ.erase j, (1 - gP (M i))) =
        phi (∏ r : Fin n, (1 - gP (M' r))) + (1 - gP el) * Q := by
      rcases prod_add_mul Finset.univ (fun r => phi (1 - gP (M' r))) qr (1 - gP el) with
        ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      rw [hprod_a_erase]
      have hcongr : (∏ r : Fin n, (1 - gP (M (j.succAbove r)))) =
          ∏ r : Fin n, (phi (1 - gP (M' r)) + (1 - gP el) * qr r) :=
        Finset.prod_congr rfl fun r _ => hqr r
      rw [hcongr, hQ, map_prod]
    rcases hprod_a with ⟨Q, hQ⟩
    rw [hprod_e, hQ] at hdrop
    let F := phi (∏ c : Fin n, (1 - gP (Pi.single c 1)))
    have hdecomp : (1 - gP el) * phi (tP M') +
        (1 - gP el) * ((1 - gP el) * (F * Q)) = 0 := by
      calc (1 - gP el) * phi (tP M') + (1 - gP el) * ((1 - gP el) * (F * Q))
          = (1 - gP el) * F * (phi (∏ r : Fin n, (1 - gP (M' r))) + (1 - gP el) * Q) := by
              dsimp [F, tP]
              rw [map_mul]
              ring
        _ = 0 := hdrop
    have htM' : tP M' = 0 := by
      ext v'
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hp0 := congrArg (fun x => projOp l x v') hdecomp
      rw [projOp_add, projOp_sq_kill, add_zero, projOp_zero] at hp0
      have hp1 : projOp l ((1 - gP el) * phi (tP M')) v' = -(tP M').coeff v' :=
        projOp_one_sub_embed l (tP M') v'
      rw [hp1] at hp0
      exact neg_eq_zero.mp hp0
    exact tP_ne_zero hp5 hAne hAs1 hAnz hAsq M' hM' htM'

theorem BR.solution : LargePrimes := by
  intro p hp hp61 hp79 n M hM
  have : Fact p.Prime := ⟨hp⟩
  rcases exists_good_s1 hp hp61 hp79 with ⟨A, hAne, hAs1, hAnz, hAsq⟩
  by_contra hfail
  push Not at hfail
  have hT : tP M = 0 := prod_one_sub_p_one (by omega) M fun x => by
    by_cases hx : ∀ i, x i ≠ 0
    · rcases hfail x hx with ⟨i, hi⟩
      exact Or.inr ⟨i, hi⟩
    · push Not at hx
      exact Or.inl hx
  exact absurd hT (tP_ne_zero (by omega) hAne hAs1 hAnz hAsq M hM)

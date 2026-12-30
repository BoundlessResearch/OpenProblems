import Boundless.Problems.Curated.PatternAvoidabilityIndex
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole

open Boundless.Problems.Curated.PatternAvoidabilityIndex

namespace NLP0023

/-! ### Basic occurrence lemmas -/

theorem occ_append {k : ℕ} (w : ℕ → Fin k) (i : ℕ) (u v : List (Fin k)) :
    OccursAt w i (u ++ v) ↔ OccursAt w i u ∧ OccursAt w (i + u.length) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem?_append_left hj] at this
    · have := h (u.length + j) (by simp; omega)
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ← Nat.add_assoc] at this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < u.length
    · rw [List.getElem?_append_left hj']; exact h1 j hj'
    · rw [List.getElem?_append_right (by omega)]
      have := h2 (j - u.length) (by simp at hj; omega)
      rwa [show i + u.length + (j - u.length) = i + j by omega] at this

theorem occ_same {k : ℕ} {w : ℕ → Fin k} {a b : ℕ} {u : List (Fin k)}
    (ha : OccursAt w a u) (hb : OccursAt w b u) : ∀ j < u.length, w (a + j) = w (b + j) := by
  intro j hj
  have h1 := ha j hj
  have h2 := hb j hj
  rw [h1] at h2
  exact Option.some.inj h2

theorem occ_flatMap_mem {k : ℕ} {w : ℕ → Fin k} {β : Type} (F : β → List (Fin k)) :
    ∀ (l : List β) (i : ℕ), OccursAt w i (l.flatMap F) → ∀ a ∈ l, ∃ i', OccursAt w i' (F a)
  | [], _, _, a, ha => by simp at ha
  | b :: l, i, h, a, ha => by
    rw [List.flatMap_cons, occ_append] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨i, h.1⟩
    · exact occ_flatMap_mem F l _ h.2 a ha

/-! ### 2-adic valuation -/

def v2 (m : ℕ) : ℕ := if h : m ≠ 0 ∧ m % 2 = 0 then v2 (m / 2) + 1 else 0
termination_by m
decreasing_by omega

theorem v2_odd (o : ℕ) (ho : o % 2 = 1) : v2 o = 0 := by
  rw [v2, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]

theorem v2_two_pow_mul (o : ℕ) (ho : o % 2 = 1) : ∀ s, v2 (2 ^ s * o) = s
  | 0 => by simp [v2_odd o ho]
  | s + 1 => by
    have hp := Nat.two_pow_pos s
    have e : 2 ^ (s + 1) * o = 2 * (2 ^ s * o) := by rw [pow_succ]; ring
    have hc : 2 ^ (s + 1) * o ≠ 0 ∧ 2 ^ (s + 1) * o % 2 = 0 := by
      rw [e]
      refine ⟨?_, Nat.mul_mod_right 2 _⟩
      have : 0 < 2 ^ s * o := Nat.mul_pos hp (by omega)
      omega
    rw [v2]
    split
    · rw [e, Nat.mul_div_cancel_left _ (by norm_num), v2_two_pow_mul o ho s]
    · exact absurd hc ‹_›

theorem exists_two_pow_mul_odd' : ∀ d : ℕ, d ≠ 0 → ∃ s o, o % 2 = 1 ∧ d = 2 ^ s * o
  | d, hd => by
    by_cases h : d % 2 = 1
    · exact ⟨0, d, h, by simp⟩
    · have hlt : d / 2 < d := by omega
      obtain ⟨s, o, ho, e⟩ := exists_two_pow_mul_odd' (d / 2) (by omega)
      refine ⟨s + 1, o, ho, ?_⟩
      rw [pow_succ]
      have : d = 2 * (d / 2) := by omega
      rw [this, e]; ring

/-! ### The avoiding word -/

def nn : ℕ := 2 ^ 160
def QQ : ℕ := 8 * nn + 1

theorem QQ_pos : 0 < QQ := by unfold QQ; omega

def letter (i : ℕ) : Fin (2 * QQ) :=
  ⟨2 * ((i + 1) % QQ) + v2 (i + 1) % 2, by
    have := Nat.mod_lt (i + 1) QQ_pos
    have := Nat.mod_lt (v2 (i + 1)) (show 0 < 2 by norm_num)
    omega⟩

theorem letter_eq {a b : ℕ} (h : letter a = letter b) :
    (a + 1) % QQ = (b + 1) % QQ ∧ v2 (a + 1) % 2 = v2 (b + 1) % 2 := by
  have := congrArg Fin.val h
  simp only [letter] at this
  have := Nat.mod_lt (v2 (a + 1)) (show 0 < 2 by norm_num)
  have := Nat.mod_lt (v2 (b + 1)) (show 0 < 2 by norm_num)
  omega

/-- Lemma R(i): equal factors of length `L` at distance `d = 2^s o` satisfy `L < 4 * 2^s`. -/
theorem rep_short {a d L s o : ℕ} (ho : o % 2 = 1) (hd : d = 2 ^ s * o)
    (heq : ∀ j < L, letter (a + j) = letter (a + d + j)) : L < 4 * 2 ^ s := by
  by_contra hL
  rw [Nat.not_lt] at hL
  have hPpos : 0 < 2 ^ s := Nat.two_pow_pos s
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ s = P := ⟨_, rfl⟩
  rw [hP] at hPpos hL hd
  set k0 := (a + 1) / (4 * P)
  have h1 : 4 * P * k0 ≤ a + 1 := Nat.div_mul_le_self (a + 1) (4 * P) |>.trans_eq' (by ring)
  have h2 : a + 1 < 4 * P * (k0 + 1) := by
    have := Nat.lt_div_mul_add (a := a + 1) (show 0 < 4 * P by omega)
    calc a + 1 < (a + 1) / (4 * P) * (4 * P) + 4 * P := this
      _ = 4 * P * (k0 + 1) := by ring
  -- choose m ≡ 2P mod 4P inside [a+1, a+4P]
  obtain ⟨o1, ho1, hm1, hm2⟩ : ∃ o1, o1 % 2 = 1 ∧ a + 1 ≤ 2 * P * o1 ∧ 2 * P * o1 < a + 1 + 4 * P := by
    by_cases hc : a + 1 ≤ 4 * P * k0 + 2 * P
    · refine ⟨2 * k0 + 1, by omega, ?_, ?_⟩
      · have : 2 * P * (2 * k0 + 1) = 4 * P * k0 + 2 * P := by ring
        omega
      · have : 2 * P * (2 * k0 + 1) = 4 * P * k0 + 2 * P := by ring
        omega
    · refine ⟨2 * k0 + 3, by omega, ?_, ?_⟩
      · have : 2 * P * (2 * k0 + 3) = 4 * P * (k0 + 1) + 2 * P := by ring
        omega
      · have : 2 * P * (2 * k0 + 3) = 4 * P * k0 + 6 * P := by ring
        omega
  have hj : 2 * P * o1 - (a + 1) < L := by omega
  have := letter_eq (heq _ hj)
  have e1 : a + (2 * P * o1 - (a + 1)) + 1 = 2 ^ (s + 1) * o1 := by
    rw [pow_succ, hP]; have : 2 * P * o1 = P * 2 * o1 := by ring
    omega
  have e2 : a + d + (2 * P * o1 - (a + 1)) + 1 = 2 ^ s * (2 * o1 + o) := by
    rw [hP, hd]
    have : P * (2 * o1 + o) = 2 * P * o1 + P * o := by ring
    omega
  rw [e1, e2, v2_two_pow_mul o1 ho1, v2_two_pow_mul _ (by omega)] at this
  omega

theorem QQ_coprime_pow (s : ℕ) : Nat.Coprime QQ (2 ^ s) := by
  apply Nat.Coprime.pow_right
  show Nat.gcd QQ 2 = 1
  unfold QQ nn
  decide

/-- Lemma R(ii): distance is large compared to length. -/
theorem rep_far {a b : ℕ} {u : List (Fin (2 * QQ))} (ha : OccursAt letter a u)
    (hb : OccursAt letter b u) (hab : a < b) (hu : 1 ≤ u.length) :
    QQ * u.length < 4 * (b - a) := by
  have heq := occ_same ha hb
  obtain ⟨s, o, ho, hd⟩ := exists_two_pow_mul_odd' (b - a) (by omega)
  have hs : u.length < 4 * 2 ^ s := by
    apply rep_short (a := a) ho hd
    intro j hj
    rw [show a + (b - a) + j = b + j by omega]
    exact heq j hj
  have h0 := (letter_eq (heq 0 (by omega))).1
  have hQd : QQ ∣ b - a := by
    have : (a + 0 + 1) + (b - a) ≡ (a + 0 + 1) + 0 [MOD QQ] := by
      show _ % QQ = _ % QQ
      rw [show a + 0 + 1 + (b - a) = b + 0 + 1 by omega]
      exact h0.symm
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ this)
  have hQo : QQ ∣ o := by
    rw [hd] at hQd
    exact (QQ_coprime_pow s).dvd_of_dvd_mul_left hQd
  have hole : QQ ≤ o := Nat.le_of_dvd (by omega) hQo
  have : QQ * 2 ^ s ≤ b - a := by rw [hd, mul_comm]; exact Nat.mul_le_mul_left _ hole
  calc QQ * u.length < QQ * (4 * 2 ^ s) := Nat.mul_lt_mul_of_pos_left hs QQ_pos
    _ = 4 * (QQ * 2 ^ s) := by ring
    _ ≤ 4 * (b - a) := Nat.mul_le_mul_left 4 this

/-- Lemma R(iii): starts of equal factors agree modulo a large power of two. -/
theorem rep_mod {a b : ℕ} {u : List (Fin (2 * QQ))} (ha : OccursAt letter a u)
    (hb : OccursAt letter b u) (hu : 1 ≤ u.length) :
    ∃ s, u.length < 4 * 2 ^ s ∧ a ≡ b [MOD 2 ^ s] := by
  have key : ∀ a b, OccursAt letter a u → OccursAt letter b u → a < b →
      ∃ s, u.length < 4 * 2 ^ s ∧ a ≡ b [MOD 2 ^ s] := by
    intro a b ha hb hab
    have heq := occ_same ha hb
    obtain ⟨s, o, ho, hd⟩ := exists_two_pow_mul_odd' (b - a) (by omega)
    refine ⟨s, rep_short (a := a) ho hd ?_, ?_⟩
    · intro j hj
      rw [show a + (b - a) + j = b + j by omega]
      exact heq j hj
    · have : 2 ^ s ∣ b - a := ⟨o, hd⟩
      exact (Nat.modEq_iff_dvd' hab.le).2 this
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b ha hb h
  · refine ⟨u.length, ?_, rfl⟩
    have := Nat.lt_two_pow_self (n := u.length)
    omega
  · obtain ⟨s, h1, h2⟩ := key b a hb ha h
    exact ⟨s, h1, h2.symm⟩


/-! ### The pattern -/

def vG : ℕ := 0
def vH : ℕ := 1
def vX (i : ℕ) : ℕ := 7 * i + 2
def vT (i : ℕ) : ℕ := 7 * i + 3
def vL (i : ℕ) : ℕ := 7 * i + 4
def vR (i : ℕ) : ℕ := 7 * i + 5
def vY (i : ℕ) : ℕ := 7 * i + 6

/-- `B = X_0 ⋯ X_{n-1}`. -/
def Bv : List ℕ := (List.range nn).map vX
/-- `E_i = L_i T_i R_i`. -/
def Ev (i : ℕ) : List ℕ := [vL i, vT i, vR i]
/-- `F G F H F`. -/
def five {α : Type} (F g h : List α) : List α := F ++ g ++ F ++ h ++ F

/-- The fragments of Ochem's formula `K_n` (arXiv:2612.26006), listed in order. -/
def frag (j : ℕ) : List ℕ :=
  if j < nn then [vX j, vT j, vX j]
  else if j = nn then five Bv [vG] [vH]
  else five (Ev (j - nn - 1)) [vG] [vH]

/-- The pattern associated with the formula: fragments separated by fresh variables. -/
def pat : List ℕ := (List.range (2 * nn + 1)).flatMap (fun j => frag j ++ [vY j])

theorem five_flatMap {α β : Type} (F g h : List α) (f : α → List β) :
    (five F g h).flatMap f = five (F.flatMap f) (g.flatMap f) (h.flatMap f) := by
  simp [five, List.flatMap_append]

theorem five_occ {k : ℕ} {w : ℕ → Fin k} {a : ℕ} {F g h : List (Fin k)}
    (hocc : OccursAt w a (five F g h)) :
    OccursAt w a F ∧ OccursAt w (a + F.length) g ∧ OccursAt w (a + F.length + g.length) F ∧
    OccursAt w (a + F.length + g.length + F.length) h ∧
    OccursAt w (a + F.length + g.length + F.length + h.length) F := by
  simp only [five, occ_append, List.length_append] at hocc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hocc
  exact ⟨h1, h2, by simpa [Nat.add_assoc] using h3, by simpa [Nat.add_assoc] using h4,
    by simpa [Nat.add_assoc] using h5⟩

theorem QQ_ge : 21 ≤ QQ := by unfold QQ nn; norm_num

theorem five_long {a : ℕ} {F g h : List (Fin (2 * QQ))}
    (hocc : OccursAt letter a (five F g h)) (hF : 1 ≤ F.length) :
    4 * F.length < g.length ∧ 4 * F.length < h.length := by
  obtain ⟨h1, -, h3, -, h5⟩ := five_occ hocc
  have e1 := rep_far h1 h3 (by omega) hF
  have e2 := rep_far h3 h5 (by omega) hF
  have := Nat.mul_le_mul_right F.length QQ_ge
  constructor <;> omega

theorem same_len {a1 a2 : ℕ} {F1 F2 g h : List (Fin (2 * QQ))}
    (o1 : OccursAt letter a1 (five F1 g h)) (o2 : OccursAt letter a2 (five F2 g h))
    (hF1 : 1 ≤ F1.length) (hF2 : 1 ≤ F2.length) : F1.length = F2.length := by
  obtain ⟨g1, g2⟩ := five_long o1 hF1
  obtain ⟨g3, g4⟩ := five_long o2 hF2
  obtain ⟨-, p1, -, q1, -⟩ := five_occ o1
  obtain ⟨-, p2, -, q2, -⟩ := five_occ o2
  obtain ⟨s1, hs1, m1⟩ := rep_mod p1 p2 (by omega)
  obtain ⟨s2, hs2, m2⟩ := rep_mod q1 q2 (by omega)
  have key : ∀ D, D ∣ 2 ^ s1 → D ∣ 2 ^ s2 → F1.length < D → F2.length < D →
      F1.length = F2.length := by
    intro D d1 d2 l1 l2
    have m1' := Nat.ModEq.of_dvd d1 m1
    have m2' := Nat.ModEq.of_dvd d2 m2
    have m3 : (a1 + F1.length) + (g.length + F1.length) ≡
        (a2 + F2.length) + (g.length + F2.length) [MOD D] := by
      simpa [Nat.add_assoc] using m2'
    have m4 := Nat.ModEq.add_left_cancel m1' m3
    have m5 := Nat.ModEq.add_left_cancel' _ m4
    exact Nat.ModEq.eq_of_lt_of_lt m5 l1 l2
  rcases le_total s1 s2 with h12 | h12
  · exact key (2 ^ s1) dvd_rfl (Nat.pow_dvd_pow 2 h12) (by omega) (by omega)
  · exact key (2 ^ s2) (Nat.pow_dvd_pow 2 h12) dvd_rfl (by omega) (by omega)

theorem frag_X {i : ℕ} (hi : i < nn) : frag i = [vX i, vT i, vX i] := by simp [frag, hi]

theorem frag_B : frag nn = five Bv [vG] [vH] := by simp [frag]

theorem mem_pat_X {i : ℕ} (hi : i < nn) : vX i ∈ pat := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), ?_⟩
  rw [frag_X hi]; simp

theorem mem_pat_T {i : ℕ} (hi : i < nn) : vT i ∈ pat := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), ?_⟩
  rw [frag_X hi]; simp

theorem frag_E {i : ℕ} : frag (nn + 1 + i) = five (Ev i) [vG] [vH] := by
  have h1 : ¬ nn + 1 + i < nn := by omega
  have h2 : nn + 1 + i ≠ nn := by omega
  rw [frag, show nn + 1 + i - nn - 1 = i by omega]
  simp [h1, h2]

theorem mem_pat_L {i : ℕ} (hi : i < nn) : vL i ∈ pat := by
  refine List.mem_flatMap.2 ⟨nn + 1 + i, List.mem_range.2 (by omega), ?_⟩
  rw [frag_E]; simp [five, Ev]

theorem mem_pat_R {i : ℕ} (hi : i < nn) : vR i ∈ pat := by
  refine List.mem_flatMap.2 ⟨nn + 1 + i, List.mem_range.2 (by omega), ?_⟩
  rw [frag_E]; simp [five, Ev]

theorem nn_pos : 0 < nn := by unfold nn; norm_num

/-- Part (a): the word `letter` over `2 * QQ` letters avoids `pat`. -/
theorem avoid : ¬ Encounters letter pat := by
  rintro ⟨h, hne, i0, hocc⟩
  have hfr : ∀ j < 2 * nn + 1, ∃ a, OccursAt letter a ((frag j).flatMap h) := by
    intro j hj
    rw [pat, List.flatMap_assoc] at hocc
    obtain ⟨a, ha⟩ := occ_flatMap_mem _ _ _ hocc j (List.mem_range.2 hj)
    rw [List.flatMap_append, occ_append] at ha
    exact ⟨a, ha.1⟩
  -- lengths of the variable images
  have hx : ∀ i < nn, 1 ≤ (h (vX i)).length := fun i hi =>
    List.length_pos_iff.2 (hne _ (mem_pat_X hi))
  have hl : ∀ i < nn, 1 ≤ (h (vL i)).length := fun i hi =>
    List.length_pos_iff.2 (hne _ (mem_pat_L hi))
  have hr : ∀ i < nn, 1 ≤ (h (vR i)).length := fun i hi =>
    List.length_pos_iff.2 (hne _ (mem_pat_R hi))
  have hBlen : (Bv.flatMap h).length = ((List.range nn).map (fun i => (h (vX i)).length)).sum := by
    rw [Bv, List.flatMap_map, List.length_flatMap]
  -- the B-fragment
  obtain ⟨aB, oB⟩ := hfr nn (by omega)
  rw [frag_B, five_flatMap] at oB
  -- choose a longest X image
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.range nn)
    (fun i => (h (vX i)).length) ⟨0, Finset.mem_range.2 nn_pos⟩
  rw [Finset.mem_range] at hi
  have hBle : (Bv.flatMap h).length ≤ nn * (h (vX i)).length := by
    rw [hBlen]
    have := List.sum_le_length_nsmul ((List.range nn).map (fun i => (h (vX i)).length))
      (h (vX i)).length (by
        intro y hy
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hy
        exact himax i' (Finset.mem_range.2 (List.mem_range.1 hi')))
    simpa using this
  have hxB : (h (vX i)).length ≤ (Bv.flatMap h).length := by
    rw [hBlen]
    apply List.le_sum_of_mem
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have hB1 : 1 ≤ (Bv.flatMap h).length := le_trans (hx i hi) hxB
  -- the E_i-fragment
  obtain ⟨aE, oE⟩ := hfr (nn + 1 + i) (by omega)
  rw [frag_E, five_flatMap] at oE
  have hElen : ((Ev i).flatMap h).length =
      (h (vL i)).length + (h (vT i)).length + (h (vR i)).length := by
    simp [Ev, Nat.add_assoc]
  have hEB := same_len oB oE hB1 (by rw [hElen]; have := hl i hi; omega)
  -- the X_i-fragment
  obtain ⟨aX, oX⟩ := hfr i (by omega)
  rw [frag_X hi] at oX
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at oX
  rw [occ_append, occ_append] at oX
  obtain ⟨o1, -, o2⟩ := oX
  have := rep_far o1 o2 (by have := hx i hi; omega) (hx i hi)
  have hl1 := hl i hi
  have hr1 := hr i hi
  have hQ : QQ * (h (vX i)).length = 8 * (nn * (h (vX i)).length) + (h (vX i)).length := by
    unfold QQ; ring
  omega

/-! ### Windows of a function, recurrence -/

/-- The window `y a, y (a+1), …, y (a+L-1)`. -/
def win {β : Type} (y : ℕ → β) (a L : ℕ) : List β := (List.range L).map (fun j => y (a + j))

@[simp] theorem win_len {β : Type} (y : ℕ → β) (a L : ℕ) : (win y a L).length = L := by
  simp [win]

theorem win_getElem {β : Type} (y : ℕ → β) (a L j : ℕ) (hj : j < (win y a L).length) :
    (win y a L)[j] = y (a + j) := by
  simp [win]

theorem win_add {β : Type} (y : ℕ → β) (a L1 L2 : ℕ) :
    win y a (L1 + L2) = win y a L1 ++ win y (a + L1) L2 := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [win_getElem]
  by_cases hj : j < L1
  · rw [List.getElem_append_left (by simpa using hj), win_getElem]
  · rw [List.getElem_append_right (by simp; omega), win_getElem]
    simp only [win_len]
    congr 1
    omega

theorem eq_win_of_append {β : Type} {y : ℕ → β} {a L : ℕ} {s U t : List β}
    (h : s ++ U ++ t = win y a L) : U = win y (a + s.length) U.length := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [win_getElem]
  have hl : (s ++ U ++ t).length = L := by rw [h]; simp
  have : (s ++ U ++ t)[s.length + j]'(by simp; omega) = U[j] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp
  rw [← this]
  simp only [h]
  rw [win_getElem, Nat.add_assoc]

theorem occ_win {k : ℕ} (w : ℕ → Fin k) (a L : ℕ) : OccursAt w a (win w a L) := by
  intro j hj
  rw [List.getElem?_eq_getElem hj, win_getElem]

theorem win_of_occ {k : ℕ} {w : ℕ → Fin k} {a : ℕ} {u : List (Fin k)} (h : OccursAt w a u) :
    u = win w a u.length := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [win_getElem]
  have := h j h1
  rw [List.getElem?_eq_getElem h1] at this
  exact Option.some.inj this

/-- `u` occurs at arbitrarily large positions of `w`. -/
def Rec {k : ℕ} (w : ℕ → Fin k) (u : List (Fin k)) : Prop := ∀ M, ∃ i, M ≤ i ∧ OccursAt w i u

theorem rec_nil {k : ℕ} (w : ℕ → Fin k) : Rec w [] := fun M => ⟨M, le_rfl, fun j hj => by simp at hj⟩

theorem rec_ext {k : ℕ} (w : ℕ → Fin k) (u : List (Fin k)) (hu : Rec w u) :
    ∃ c, Rec w (u ++ [c]) := by
  by_contra hcon
  have : ∀ c, ∃ M, ∀ i, M ≤ i → ¬ OccursAt w i (u ++ [c]) := by
    intro c
    by_contra hc
    apply hcon ⟨c, fun M => ?_⟩
    by_contra hM
    exact hc ⟨M, fun i hi ho => hM ⟨i, hi, ho⟩⟩
  choose M hM using this
  obtain ⟨i, hi, hocc⟩ := hu (Finset.univ.sup M)
  apply hM (w (i + u.length)) i (le_trans (Finset.le_sup (Finset.mem_univ _)) hi)
  rw [occ_append]
  refine ⟨hocc, ?_⟩
  intro j hj
  simp at hj
  subst hj
  simp

theorem rec_len {k : ℕ} (w : ℕ → Fin k) : ∀ N, ∃ Y : List (Fin k), Y.length = N ∧ Rec w Y
  | 0 => ⟨[], rfl, rec_nil w⟩
  | N + 1 => by
    obtain ⟨Y, hY, hR⟩ := rec_len w N
    obtain ⟨c, hc⟩ := rec_ext w Y hR
    exact ⟨Y ++ [c], by simp [hY], hc⟩

theorem rec_infix {k : ℕ} {w : ℕ → Fin k} {u Y : List (Fin k)} (hY : Rec w Y) (h : u <:+: Y) :
    Rec w u := by
  obtain ⟨s, t, rfl⟩ := h
  intro M
  obtain ⟨i, hi, hocc⟩ := hY M
  rw [occ_append, occ_append] at hocc
  exact ⟨i + s.length, by omega, hocc.1.2⟩

/-- Place recurrent words one after another with nonempty gaps. -/
theorem place {k : ℕ} (w : ℕ → Fin k) : ∀ (m : ℕ) (F : ℕ → List (Fin k)),
    (∀ j < m, Rec w (F j)) → ∀ M, ∃ s, M ≤ s ∧ ∃ ys : ℕ → List (Fin k), (∀ j, ys j ≠ []) ∧
      OccursAt w s ((List.range m).flatMap (fun j => F j ++ ys j))
  | 0, F, _, M => ⟨M, le_rfl, fun _ => [w 0], fun _ => by simp, fun j hj => by simp at hj⟩
  | m + 1, F, hF, M => by
    obtain ⟨s, hs, hocc⟩ := hF 0 (by omega) M
    obtain ⟨s', hs', ys, hys, hocc'⟩ := place w m (fun j => F (j + 1))
      (fun j hj => hF (j + 1) (by omega)) (s + (F 0).length + 1)
    refine ⟨s, hs, fun j => if j = 0 then win w (s + (F 0).length) (s' - (s + (F 0).length))
      else ys (j - 1), ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        intro h
        have := congrArg List.length h
        simp at this
        omega
      · simp only [hj, ↓reduceIte]; exact hys _
    · have e : (List.range (m + 1)).flatMap (fun j => F j ++
          (if j = 0 then win w (s + (F 0).length) (s' - (s + (F 0).length)) else ys (j - 1))) =
          F 0 ++ win w (s + (F 0).length) (s' - (s + (F 0).length)) ++
          (List.range m).flatMap (fun j => F (j + 1) ++ ys j) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp
      rw [e, occ_append, occ_append]
      refine ⟨⟨hocc, occ_win _ _ _⟩, ?_⟩
      rw [List.length_append, win_len, show s + ((F 0).length + (s' - (s + (F 0).length))) = s' by omega]
      exact hocc'

/-! ### Separated copies, good words -/

/-- `x` has two separated copies in `U`. -/
def Sep {α : Type} (U x : List α) : Prop := ∃ t, t ≠ [] ∧ x ++ t ++ x <:+: U

/-- Every letter of `U` has two separated copies in `U`. -/
def Good {α : Type} (U : List α) : Prop := ∀ c ∈ U, Sep U [c]

theorem sep_infix {α : Type} {U x y : List α} (h : Sep U x) (hy : y <:+: x) : Sep U y := by
  obtain ⟨t, ht, hx⟩ := h
  obtain ⟨a, b, rfl⟩ := hy
  refine ⟨b ++ t ++ a, by simp [ht], List.IsInfix.trans ⟨a, b, ?_⟩ hx⟩
  simp

theorem sep_mono {α : Type} {U V x : List α} (h : Sep U x) (hUV : U <:+: V) : Sep V x := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨t, ht, hx.trans hUV⟩

theorem first_occ {α : Type} [DecidableEq α] (c : α) :
    ∀ l : List α, c ∈ l → ∃ l1 l2, l = l1 ++ c :: l2 ∧ c ∉ l1
  | [], h => by simp at h
  | d :: l, h => by
    by_cases hd : d = c
    · exact ⟨[], l, by simp [hd], by simp⟩
    · have : c ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hd
        · exact h
      obtain ⟨l1, l2, rfl, hc⟩ := first_occ c l this
      exact ⟨d :: l1, l2, by simp, by simp [hc, Ne.symm hd]⟩

theorem split_not_sep {α : Type} [DecidableEq α] (l : List α) (c : α) (hc : c ∈ l)
    (hns : ¬ Sep l [c]) : ∃ l1 R l2, l = l1 ++ R ++ l2 ∧ R.length ≤ 2 ∧ c ∉ l1 ∧ c ∉ l2 := by
  obtain ⟨l1, l2, rfl, h1⟩ := first_occ c l hc
  by_cases h2 : c ∈ l2
  · cases l2 with
    | nil => simp at h2
    | cons d l2 =>
      by_cases hd : d = c
      · subst hd
        by_cases h3 : d ∈ l2
        · exfalso
          obtain ⟨p, q, rfl, -⟩ := first_occ d l2 h3
          exact hns ⟨d :: p, by simp, l1, q, by simp⟩
        · exact ⟨l1, [d, d], l2, by simp, by simp, h1, h3⟩
      · exfalso
        have h3 : c ∈ l2 := by
          rcases List.mem_cons.1 h2 with h | h
          · exact absurd h.symm hd
          · exact h
        obtain ⟨p, q, rfl, -⟩ := first_occ c l2 h3
        exact hns ⟨d :: p, by simp, l1, q, by simp⟩
  · exact ⟨l1, [c], l2, by simp, by simp, h1, h2⟩

def Nj (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => 2 * Nj n j + 2

theorem Nj_ge (n : ℕ) : ∀ j, n ≤ Nj n j
  | 0 => le_rfl
  | j + 1 => by have := Nj_ge n j; simp only [Nj]; omega

theorem Nj_mono (n j : ℕ) : Nj n j ≤ Nj n (j + 1) := by simp only [Nj]; omega

/-- Lemma L1: a long word on few letters has a good factor of length between `n` and `Nj n j`. -/
theorem good_factor {α : Type} [DecidableEq α] (n : ℕ) (hn : 1 ≤ n) :
    ∀ (j : ℕ) (S : Finset α), S.card ≤ j → ∀ V : List α, (∀ c ∈ V, c ∈ S) → Nj n j ≤ V.length →
      ∃ U, U <:+: V ∧ Good U ∧ n ≤ U.length ∧ U.length ≤ Nj n j
  | 0, S, hS, V, hV, hlen => by
    exfalso
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
    cases V with
    | nil => simp [Nj] at hlen; omega
    | cons c V => have := hV c (by simp); simp [hS0] at this
  | j + 1, S, hS, V, hV, hlen => by
    set V0 := V.take (Nj n (j + 1)) with hV0
    have hV0len : V0.length = Nj n (j + 1) := by simp [hV0]; omega
    have hV0inf : V0 <:+: V := (List.take_prefix _ _).isInfix
    by_cases hg : Good V0
    · exact ⟨V0, hV0inf, hg, by rw [hV0len]; exact Nj_ge n _, by rw [hV0len]⟩
    · obtain ⟨c, hc, hns⟩ : ∃ c ∈ V0, ¬ Sep V0 [c] := by
        by_contra hcon
        apply hg
        intro c hc
        by_contra hs
        exact hcon ⟨c, hc, hs⟩
      obtain ⟨l1, R, l2, he, hR, h1, h2⟩ := split_not_sep V0 c hc hns
      have hcS : c ∈ S := hV c (List.mem_of_mem_take hc)
      have hcard : (S.erase c).card ≤ j := by
        rw [Finset.card_erase_of_mem hcS]; omega
      have hlens : l1.length + R.length + l2.length = Nj n (j + 1) := by
        rw [← hV0len, he]; simp only [List.length_append]
      have key : ∀ l : List α, l <:+: V0 → c ∉ l → Nj n j ≤ l.length →
          ∃ U, U <:+: V ∧ Good U ∧ n ≤ U.length ∧ U.length ≤ Nj n (j + 1) := by
        intro l hl hcl hll
        obtain ⟨U, hU1, hU2, hU3, hU4⟩ := good_factor n hn j (S.erase c) hcard l (by
          intro d hd
          refine Finset.mem_erase.2 ⟨?_, hV d (List.mem_of_mem_take (hl.subset hd))⟩
          rintro rfl
          exact hcl hd) hll
        exact ⟨U, (hU1.trans hl).trans hV0inf, hU2, hU3, hU4.trans (Nj_mono n j)⟩
      by_cases hl1 : Nj n j ≤ l1.length
      · exact key l1 ⟨[], R ++ l2, by rw [he]; simp⟩ h1 hl1
      · apply key l2 ⟨l1 ++ R, [], by rw [he]; simp⟩ h2
        simp only [Nj] at hlens
        omega

/-! ### Refining a partition -/

theorem refine_step {α : Type} (P : List α → Prop) (hP : ∀ x y, P x → y <:+: x → P y) :
    ∀ ps : List (List α), (∀ x ∈ ps, x ≠ [] ∧ P x) → ps.length < ps.flatten.length →
      ∃ ps' : List (List α), ps'.flatten = ps.flatten ∧ ps'.length = ps.length + 1 ∧
        ∀ x ∈ ps', x ≠ [] ∧ P x
  | [], _, h => by simp at h
  | x :: rest, hps, hlen => by
    have hx := hps x (by simp)
    match x, hx with
    | [], hx => exact absurd rfl hx.1
    | [a], hx =>
      have hrest : rest.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      obtain ⟨ps', h1, h2, h3⟩ := refine_step P hP rest (fun y hy => hps y (by simp [hy])) hrest
      refine ⟨[a] :: ps', by simp [h1], by simp [h2], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h3 y hy
    | a :: b :: x', hx =>
      refine ⟨[a] :: (b :: x') :: rest, by simp, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨by simp, hP _ _ hx.2 ⟨[], b :: x', by simp⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨by simp, hP _ _ hx.2 ⟨[a], [], by simp⟩⟩
      · exact hps y (by simp [hy])

theorem refine_to {α : Type} (P : List α → Prop) (hP : ∀ x y, P x → y <:+: x → P y) :
    ∀ (m : ℕ) (ps : List (List α)), (∀ x ∈ ps, x ≠ [] ∧ P x) →
      ps.length + m ≤ ps.flatten.length →
      ∃ ps' : List (List α), ps'.flatten = ps.flatten ∧ ps'.length = ps.length + m ∧
        ∀ x ∈ ps', x ≠ [] ∧ P x
  | 0, ps, h1, _ => ⟨ps, rfl, rfl, h1⟩
  | m + 1, ps, h1, h2 => by
    obtain ⟨ps1, e1, e2, e3⟩ := refine_step P hP ps h1 (by omega)
    obtain ⟨ps2, f1, f2, f3⟩ := refine_to P hP m ps1 e3 (by rw [e1, e2]; omega)
    exact ⟨ps2, f1.trans e1, by rw [f2, e2]; ring, f3⟩

/-! ### Lemma L2: partition of a good word into few separated pieces -/

theorem list_eq_win {β : Type} (U : List β) (d : β) : U = win (fun i => U.getD i d) 0 U.length := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [win_getElem]
  simp [List.getElem?_eq_getElem h1]

theorem win_add3 {β : Type} (y : ℕ → β) (b L1 L2 L3 : ℕ) :
    win y b (L1 + L2 + L3) = win y b L1 ++ win y (b + L1) L2 ++ win y (b + L1 + L2) L3 := by
  rw [win_add, win_add]
  simp only [Nat.add_assoc]

theorem win_infix {β : Type} (y : ℕ → β) (a L N : ℕ) (h : a + L ≤ N) :
    win y a L <:+: win y 0 N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = a + L + M := ⟨N - a - L, by omega⟩
  refine ⟨win y 0 a, win y (a + L) M, ?_⟩
  rw [win_add3]
  simp

theorem flatten_flatMap' {β γ : Type} (g : β → List (List γ)) :
    ∀ l : List β, (l.flatMap g).flatten = l.flatMap (fun a => (g a).flatten)
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.flatten_append, flatten_flatMap' g l]

theorem flatten_map_singleton {β : Type} : ∀ l : List β, (l.map (fun c => [c])).flatten = l
  | [] => rfl
  | a :: l => by simp [flatten_map_singleton l]

theorem pow_facts : 5 ^ 64 = 542101086242752217003726400434970855712890625 ∧
    nn = 1461501637330902918203684832716283019655932542976 := by
  unfold nn; norm_num

theorem block_partition (U : List (Fin 5)) (hg : Good U) (hlen : U.length ≤ 32 * nn + 62) :
    ∃ ps : List (List (Fin 5)), ps.flatten = U ∧ (∀ x ∈ ps, x ≠ [] ∧ Sep U x) ∧
      ps.length ≤ nn := by
  classical
  set u : ℕ → Fin 5 := fun i => U.getD i 0 with hu
  have hU : U = win u 0 U.length := list_eq_win U 0
  set q := U.length / 64 with hq
  have hq64 : 64 * q ≤ U.length := by omega
  -- blocks
  have hflat : ∀ q', (List.range q').flatMap (fun t => win u (64 * t) 64) = win u 0 (64 * q') := by
    intro q'
    induction q' with
    | zero => simp [win]
    | succ q' ih =>
      rw [List.range_succ, List.flatMap_append, ih, show 64 * (q' + 1) = 64 * q' + 64 by ring,
        win_add, Nat.zero_add]
      simp
  have hinf : ∀ a L, a + L ≤ U.length → win u a L <:+: U := by
    intro a L h
    have := win_infix u a L U.length h
    rwa [← hU] at this
  have hmem : ∀ a L c, a + L ≤ U.length → c ∈ win u a L → c ∈ U := by
    intro a L c h hc
    exact (hinf a L h).subset hc
  let f : ℕ → (Fin 64 → Fin 5) := fun t i => u (64 * t + i)
  have hblk : ∀ t t', f t = f t' → win u (64 * t) 64 = win u (64 * t') 64 := by
    intro t t' h
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [win_getElem, win_getElem]
    simp only [win_len] at h1
    exact congrFun h ⟨j, h1⟩
  have hsep : ∀ t t', t + 2 ≤ t' → t' < q → f t = f t' → Sep U (win u (64 * t) 64) := by
    intro t t' h1 h2 h3
    refine ⟨win u (64 * t + 64) (64 * (t' - t - 1)), ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · have e : win u (64 * t) 64 ++ win u (64 * t + 64) (64 * (t' - t - 1)) ++
          win u (64 * t) 64 = win u (64 * t) (64 + 64 * (t' - t - 1) + 64) := by
        rw [win_add, win_add, hblk t t' h3]
        congr 2
        omega
      rw [e]
      exact hinf _ _ (by omega)
  let rep : ℕ → Prop := fun t => ∃ t', t' < q ∧ (t + 2 ≤ t' ∨ t' + 2 ≤ t) ∧ f t' = f t
  let piece : ℕ → List (List (Fin 5)) := fun t =>
    if rep t then [win u (64 * t) 64] else (win u (64 * t) 64).map (fun c => [c])
  let tail := win u (64 * q) (U.length - 64 * q)
  refine ⟨(List.range q).flatMap piece ++ tail.map (fun c => [c]), ?_, ?_, ?_⟩
  · -- the pieces concatenate to `U`
    rw [List.flatten_append, flatten_flatMap', flatten_map_singleton]
    have : ∀ t, (piece t).flatten = win u (64 * t) 64 := by
      intro t
      by_cases hr : rep t
      · simp [piece, hr]
      · simp [piece, hr, flatten_map_singleton]
    simp only [this, hflat]
    have e := win_add u 0 (64 * q) (U.length - 64 * q)
    rw [Nat.zero_add] at e
    rw [← e, show 64 * q + (U.length - 64 * q) = U.length by omega, ← hU]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
      rw [List.mem_range] at ht
      by_cases hr : rep t
      · simp only [piece, hr, ↓reduceIte, List.mem_singleton] at hx
        subst hx
        refine ⟨by intro h; have := congrArg List.length h; simp at this, ?_⟩
        obtain ⟨t', ht', hfar, hft⟩ := hr
        rcases hfar with hfar | hfar
        · exact hsep t t' hfar ht' hft.symm
        · rw [hblk t t' hft.symm]
          exact hsep t' t hfar ht (hft)
      · simp only [piece, hr, ↓reduceIte, List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        exact ⟨by simp, hg c (hmem _ _ c (by omega) hc)⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact ⟨by simp, hg c (hmem _ _ c (by omega) hc)⟩
  · -- counting
    have hlenb : ∀ q', ((List.range q').flatMap piece).length ≤
        q' + 64 * ((Finset.range q').filter (fun t => ¬ rep t)).card := by
      intro q'
      induction q' with
      | zero => simp
      | succ q' ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, Finset.range_add_one,
          Finset.filter_insert]
        have hnot : q' ∉ (Finset.range q').filter (fun t => ¬ rep t) := by simp
        by_cases hr : rep q'
        · have hp : (piece q').length = 1 := by simp [piece, hr]
          simp only [hr, not_true_eq_false, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, hp]
          omega
        · have hp : (piece q').length = 64 := by simp [piece, hr]
          simp only [hr, not_false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hnot,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, hp]
          omega
    have hcount : ((Finset.range q).filter (fun t => ¬ rep t)).card ≤ 2 * 5 ^ 64 := by
      set s := (Finset.range q).filter (fun t => ¬ rep t) with hs
      have h1 := Finset.card_le_mul_card_image s 2 (f := f) (by
        intro b _
        by_contra hcon
        rw [Nat.not_le, Finset.two_lt_card_iff] at hcon
        obtain ⟨a1, a2, a3, m1, m2, m3, n12, n13, n23⟩ := hcon
        have bad : ∀ x y, x ∈ s.filter (fun a => f a = b) → y ∈ s.filter (fun a => f a = b) →
            x + 2 ≤ y → False := by
          intro x y hx hy hxy
          rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_range] at hx hy
          exact hx.1.2 ⟨y, hy.1.1, Or.inl hxy, by rw [hx.2, hy.2]⟩
        have : a1 + 2 ≤ a2 ∨ a2 + 2 ≤ a1 ∨ a1 + 2 ≤ a3 ∨ a3 + 2 ≤ a1 ∨ a2 + 2 ≤ a3 ∨
            a3 + 2 ≤ a2 := by omega
        rcases this with h | h | h | h | h | h
        · exact bad _ _ m1 m2 h
        · exact bad _ _ m2 m1 h
        · exact bad _ _ m1 m3 h
        · exact bad _ _ m3 m1 h
        · exact bad _ _ m2 m3 h
        · exact bad _ _ m3 m2 h)
      have h2 : (s.image f).card ≤ 5 ^ 64 := by
        have := Finset.card_le_univ (s.image f)
        simpa using this
      omega
    have := hlenb q
    have htail : tail.length = U.length - 64 * q := by simp [tail]
    rw [List.length_append, List.length_map, htail]
    obtain ⟨p5, pn⟩ := pow_facts
    rw [p5] at hcount
    rw [pn] at hlen ⊢
    omega

theorem partition_exact (U : List (Fin 5)) (hg : Good U) (hlen : U.length ≤ 32 * nn + 62)
    (hlen' : nn ≤ U.length) :
    ∃ ps : List (List (Fin 5)), ps.flatten = U ∧ (∀ x ∈ ps, x ≠ [] ∧ Sep U x) ∧
      ps.length = nn := by
  obtain ⟨ps, h1, h2, h3⟩ := block_partition U hg hlen
  obtain ⟨ps', e1, e2, e3⟩ := refine_to (fun x => Sep U x) (fun x y hx hy => sep_infix hx hy)
    (nn - ps.length) ps h2 (by rw [h1]; omega)
  exact ⟨ps', e1.trans h1, e3, by rw [e2]; omega⟩

/-! ### Part (b): every infinite word over five letters encounters `pat` -/

theorem flatMap_congr' {β γ : Type} {f g : β → List γ} :
    ∀ l : List β, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr' l (fun b hb => h b (by simp [hb]))]

theorem flatMap_getD {β : Type} (l : List (List β)) :
    (List.range l.length).flatMap (fun i => l.getD i []) = l.flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem mem_five {β : Type} {v : β} {F g h : List β} (hv : v ∈ five F g h) :
    v ∈ F ∨ v ∈ g ∨ v ∈ h := by
  simp only [five, List.mem_append] at hv
  tauto

theorem frag_cases {j v : ℕ} (hj : j < 2 * nn + 1) (hv : v ∈ frag j) :
    v = vG ∨ v = vH ∨ ∃ i < nn, v = vX i ∨ v = vT i ∨ v = vL i ∨ v = vR i := by
  by_cases h1 : j < nn
  · rw [frag_X h1] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    right; right
    refine ⟨j, h1, ?_⟩
    rcases hv with h | h | h <;> simp [h]
  · by_cases h2 : j = nn
    · subst h2
      rw [frag_B] at hv
      rcases mem_five hv with h | h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        exact Or.inr (Or.inr ⟨a, List.mem_range.1 ha, Or.inl rfl⟩)
      · simp at h; exact Or.inl h
      · simp at h; exact Or.inr (Or.inl h)
    · obtain ⟨i, rfl⟩ : ∃ i, j = nn + 1 + i := ⟨j - nn - 1, by omega⟩
      rw [frag_E] at hv
      rcases mem_five hv with h | h | h
      · right; right
        refine ⟨i, by omega, ?_⟩
        simp only [Ev, List.mem_cons, List.not_mem_nil, or_false] at h
        tauto
      · simp at h; exact Or.inl h
      · simp at h; exact Or.inr (Or.inl h)

/-- Decoding variables of the pattern into their images. -/
def decode {β : Type} (g hh : List β) (x t l r : ℕ → List β) (m : ℕ) : List β :=
  if m = 0 then g else if m = 1 then hh else if m % 7 = 2 then x (m / 7)
  else if m % 7 = 3 then t (m / 7) else if m % 7 = 4 then l (m / 7)
  else if m % 7 = 5 then r (m / 7) else []

section decode
variable {β : Type} (g hh : List β) (x t l r : ℕ → List β) (i : ℕ)
theorem decode_G : decode g hh x t l r vG = g := by simp [decode, vG]
theorem decode_H : decode g hh x t l r vH = hh := by simp [decode, vH]
theorem decode_X : decode g hh x t l r (vX i) = x i := by
  have h1 : (7 * i + 2) % 7 = 2 := by omega
  have h2 : (7 * i + 2) / 7 = i := by omega
  have h4 : 7 * i + 2 ≠ 1 := by omega
  simp [decode, vX, h1, h2, h4]
theorem decode_T : decode g hh x t l r (vT i) = t i := by
  have h1 : (7 * i + 3) % 7 = 3 := by omega
  have h2 : (7 * i + 3) / 7 = i := by omega
  have h4 : 7 * i + 3 ≠ 1 := by omega
  simp [decode, vT, h1, h2, h4]
theorem decode_L : decode g hh x t l r (vL i) = l i := by
  have h1 : (7 * i + 4) % 7 = 4 := by omega
  have h2 : (7 * i + 4) / 7 = i := by omega
  have h4 : 7 * i + 4 ≠ 1 := by omega
  simp [decode, vL, h1, h2, h4]
theorem decode_R : decode g hh x t l r (vR i) = r i := by
  have h1 : (7 * i + 5) % 7 = 5 := by omega
  have h2 : (7 * i + 5) / 7 = i := by omega
  have h4 : 7 * i + 5 ≠ 1 := by omega
  simp [decode, vR, h1, h2, h4]
end decode

theorem win5 {β : Type} (y : ℕ → β) (a L G H : ℕ) :
    win y a L ++ win y (a + L) G ++ win y (a + L + G) L ++ win y (a + L + G + L) H ++
      win y (a + L + G + L + H) L = win y a (L + G + L + H + L) := by
  rw [win_add, win_add, win_add, win_add]
  simp only [Nat.add_assoc]

theorem three_sorted (S : Finset ℕ) (h : 2 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3 <;>
    first
    | exact ⟨a, ha, b, hb, c, hc, by omega, by omega⟩
    | exact ⟨a, ha, c, hc, b, hb, by omega, by omega⟩
    | exact ⟨b, hb, a, ha, c, hc, by omega, by omega⟩
    | exact ⟨b, hb, c, hc, a, ha, by omega, by omega⟩
    | exact ⟨c, hc, a, ha, b, hb, by omega, by omega⟩
    | exact ⟨c, hc, b, hb, a, ha, by omega, by omega⟩

theorem Nj5 : Nj nn 5 = 32 * nn + 62 := by simp only [Nj]; omega

/-- Combinatorial core: a recurrent word `V = U G U H U` with `U` partitioned into `nn`
separated pieces. -/
theorem core (w : ℕ → Fin 5) : ∃ (U G H : List (Fin 5)), G ≠ [] ∧ H ≠ [] ∧
    Rec w (five U G H) ∧ ∃ ps : List (List (Fin 5)), ps.flatten = U ∧
      (∀ x ∈ ps, x ≠ [] ∧ Sep U x) ∧ ps.length = nn := by
  obtain ⟨N, hN⟩ : ∃ N, N = 32 * nn + 62 := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ P, P = 5 ^ N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * P5 + 1 := ⟨_, rfl⟩
  obtain ⟨Y, hYl, hYr⟩ := rec_len w (T * (N + 1))
  set y : ℕ → Fin 5 := fun i => Y.getD i 0 with hy
  have hY : Y = win y 0 Y.length := list_eq_win Y 0
  have recw : ∀ a L, a + L ≤ T * (N + 1) → Rec w (win y a L) := by
    intro a L h
    apply rec_infix hYr
    have := win_infix y a L Y.length (by omega)
    rwa [← hY] at this
  -- pigeonhole on the windows at positions t (N + 1)
  let gw : ℕ → (Fin N → Fin 5) := fun t i => y (t * (N + 1) + i)
  obtain ⟨b, -, hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range T) (t := Finset.univ) (f := gw) (n := 2)
    (fun a _ => Finset.mem_univ _) (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Finset.card_range, ← hP5]; omega)
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h23⟩ := three_sorted _ hb
  simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2 hx3
  have hwin : ∀ a c, gw a = gw c → win y (a * (N + 1)) N = win y (c * (N + 1)) N := by
    intro a c h
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [win_getElem, win_getElem]
    simp only [win_len] at h1
    exact congrFun h ⟨j, h1⟩
  have e2 := hwin x1 x2 (by rw [hx1.2, hx2.2])
  have e3 := hwin x1 x3 (by rw [hx1.2, hx3.2])
  -- a good factor of the window
  obtain ⟨U, hUW, hUg, hU1, hU2⟩ := good_factor nn (by have := nn_pos; omega) 5 Finset.univ
    (by simp) (win y (x1 * (N + 1)) N) (fun c _ => Finset.mem_univ c) (by rw [Nj5, win_len]; omega)
  rw [Nj5] at hU2
  obtain ⟨sa, sb, hs⟩ := hUW
  have hslen : sa.length + U.length + sb.length = N := by
    have := congrArg List.length hs
    simp only [List.length_append, win_len] at this
    omega
  have u1 := eq_win_of_append hs
  have u2 := eq_win_of_append (hs.trans e2)
  have u3 := eq_win_of_append (hs.trans e3)
  -- positions
  have m12 : (x1 + 1) * (N + 1) ≤ x2 * (N + 1) := Nat.mul_le_mul_right _ h12
  have m23 : (x2 + 1) * (N + 1) ≤ x3 * (N + 1) := Nat.mul_le_mul_right _ h23
  have m3 : (x3 + 1) * (N + 1) ≤ T * (N + 1) := Nat.mul_le_mul_right _ hx3.1
  have r1 : (x1 + 1) * (N + 1) = x1 * (N + 1) + (N + 1) := by ring
  have r2 : (x2 + 1) * (N + 1) = x2 * (N + 1) + (N + 1) := by ring
  have r3 : (x3 + 1) * (N + 1) = x3 * (N + 1) + (N + 1) := by ring
  set p1 := x1 * (N + 1) + sa.length
  set L := U.length
  set G := x2 * (N + 1) + sa.length - p1 - L
  set H := x3 * (N + 1) + sa.length - (p1 + L + G + L)
  have hp2 : x2 * (N + 1) + sa.length = p1 + L + G := by omega
  have hp3 : x3 * (N + 1) + sa.length = p1 + L + G + L + H := by omega
  rw [hp2] at u2
  rw [hp3] at u3
  refine ⟨U, win y (p1 + L) G, win y (p1 + L + G + L) H, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro h; have := congrArg List.length h; simp at this; omega
  · have : five U (win y (p1 + L) G) (win y (p1 + L + G + L) H) =
        win y p1 (L + G + L + H + L) := by
      rw [← win5]
      unfold five
      rw [← u1, ← u2, ← u3]
    rw [this]
    exact recw _ _ (by omega)
  · exact partition_exact U hUg hU2 hU1

theorem encounters (w : ℕ → Fin 5) : Encounters w pat := by
  obtain ⟨U, G, H, hG, hH, hV, ps, hps1, hps2, hps3⟩ := core w
  set x : ℕ → List (Fin 5) := fun i => ps.getD i [] with hx
  have hxmem : ∀ i < nn, x i ≠ [] ∧ Sep U (x i) := by
    intro i hi
    apply hps2
    simp only [hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ps.length by omega),
      Option.getD_some]
    exact List.getElem_mem _
  have hxU : (List.range nn).flatMap x = U := by
    rw [← hps3, ← hps1]; exact flatMap_getD ps
  have hch : ∀ i, ∃ t a b : List (Fin 5), i < nn → t ≠ [] ∧ a ++ (x i ++ t ++ x i) ++ b = U := by
    intro i
    by_cases hi : i < nn
    · obtain ⟨t, ht, a, b, h⟩ := (hxmem i hi).2
      exact ⟨t, a, b, fun _ => ⟨ht, h⟩⟩
    · exact ⟨[], [], [], fun h => absurd h hi⟩
  choose tt aa bb htt using hch
  set l : ℕ → List (Fin 5) := fun i => aa i ++ x i with hl
  set r : ℕ → List (Fin 5) := fun i => x i ++ bb i with hr
  set dec := decode G H x tt l r with hdec
  -- the fragment images
  set F : ℕ → List (Fin 5) := fun j => (frag j).flatMap dec with hF
  have hBimg : Bv.flatMap dec = U := by
    rw [Bv, List.flatMap_map, ← hxU]
    exact flatMap_congr' _ (fun i _ => decode_X _ _ _ _ _ _ i)
  have hEimg : ∀ i < nn, (Ev i).flatMap dec = U := by
    intro i hi
    simp only [Ev, List.flatMap_cons, List.flatMap_nil, List.append_nil, hdec, decode_L,
      decode_T, decode_R, hl, hr]
    rw [← (htt i hi).2]
    simp
  have hFrec : ∀ j < 2 * nn + 1, Rec w (F j) := by
    intro j hj
    apply rec_infix hV
    show (frag j).flatMap dec <:+: five U G H
    by_cases h1 : j < nn
    · rw [frag_X h1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hdec, decode_X, decode_T]
      refine List.IsInfix.trans ?_ (⟨[], G ++ U ++ H ++ U, by simp [five]⟩ : U <:+: five U G H)
      refine ⟨aa j, bb j, ?_⟩
      rw [← (htt j h1).2]
      simp
    · by_cases h2 : j = nn
      · rw [h2, frag_B, five_flatMap, hBimg, List.flatMap_singleton, List.flatMap_singleton,
          hdec, decode_G, decode_H]
      · obtain ⟨i, rfl⟩ : ∃ i, j = nn + 1 + i := ⟨j - nn - 1, by omega⟩
        rw [frag_E, five_flatMap, hEimg i (by omega), List.flatMap_singleton,
          List.flatMap_singleton, hdec, decode_G, decode_H]
  obtain ⟨s, -, ys, hys, hocc⟩ := place w (2 * nn + 1) F hFrec 0
  let hmap : ℕ → List (Fin 5) := fun m => if m % 7 = 6 then ys (m / 7) else dec m
  have hdecv : ∀ j < 2 * nn + 1, ∀ v ∈ frag j, hmap v = dec v := by
    intro j hj v hv
    have : v % 7 ≠ 6 := by
      rcases frag_cases hj hv with h | h | ⟨i, -, h | h | h | h⟩ <;>
        simp only [h, vG, vH, vX, vT, vL, vR] <;> omega
    simp only [hmap, this, ↓reduceIte]
  have hY : ∀ j, hmap (vY j) = ys j := by
    intro j
    have h1 : (7 * j + 6) % 7 = 6 := by omega
    have h2 : (7 * j + 6) / 7 = j := by omega
    simp only [hmap, vY, h1, h2, ↓reduceIte]
  refine ⟨hmap, ?_, s, ?_⟩
  · intro v hv
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
    rw [List.mem_range] at hj
    rcases List.mem_append.1 hv with hv | hv
    · rw [hdecv j hj v hv]
      rcases frag_cases hj hv with h | h | ⟨i, hi, h | h | h | h⟩ <;> subst h
      · rw [hdec, decode_G]; exact hG
      · rw [hdec, decode_H]; exact hH
      · rw [hdec, decode_X]; exact (hxmem i hi).1
      · rw [hdec, decode_T]; exact (htt i hi).1
      · rw [hdec, decode_L, hl]; simp [(hxmem i hi).1]
      · rw [hdec, decode_R, hr]; simp [(hxmem i hi).1]
    · rw [List.mem_singleton] at hv
      subst hv
      rw [hY]; exact hys j
  · have : pat.flatMap hmap = (List.range (2 * nn + 1)).flatMap (fun j => F j ++ ys j) := by
      rw [pat, List.flatMap_assoc]
      apply flatMap_congr'
      intro j hj
      rw [List.mem_range] at hj
      rw [List.flatMap_append, List.flatMap_singleton, hY, hF]
      simp only
      rw [flatMap_congr' _ (hdecv j hj)]
    rw [this]
    exact hocc

/-! ### The answer -/

theorem goal : Goal :=
  ⟨pat, ⟨2 * QQ, letter, avoid⟩, fun ⟨w, hw⟩ => hw (encounters w)⟩

end NLP0023

theorem BR.solution : Boundless.Problems.Curated.PatternAvoidabilityIndex.Goal := NLP0023.goal


import Boundless.Problems.Curated.IsHXCTheMinimalPositiveEntropyAndAnI

namespace BR.MCC0190
open DriveCurated.Batch228.SE977

inductive St | F | A | B | C
  deriving DecidableEq

def dl : St → Bool → Option St
  | .F, true => some .A
  | .F, false => some .B
  | .A, true => none
  | .A, false => some .B
  | .B, true => some .A
  | .B, false => some .C
  | .C, true => some .A
  | .C, false => none

def run : St → List Bool → Option St
  | s, [] => some s
  | s, a :: w => (dl s a).bind (fun t => run t w)

theorem run_append (s : St) (x y : List Bool) :
    run s (x ++ y) = (run s x).bind (fun t => run t y) := by
  induction x generalizing s with
  | nil => simp [run]
  | cons a x ih =>
    simp only [List.cons_append, run]
    cases dl s a <;> simp [ih]

def sim : St → St → Prop
  | s, t => s = t ∨ t = .F ∨ (s = .C ∧ t = .B)

theorem sim_run (w : List Bool) : ∀ s t : St, sim s t → run s w ≠ none → run t w ≠ none := by
  induction w with
  | nil => intro s t _ _; simp [run]
  | cons a w ih =>
    intro s t hst h
    cases s <;> cases t <;> cases a <;> simp [sim] at hst <;>
      simp only [run, dl, Option.bind_some, Option.bind_none] at h ⊢ <;>
      first
        | exact h
        | exact absurd rfl h
        | exact ih _ _ (by simp [sim]) h

def Lang (w : List Bool) : Prop := run .F w ≠ none

theorem ne_none_iff {o : Option St} : o ≠ none ↔ ∃ s, o = some s := by
  cases o <;> simp

def S : BinarySubshift where
  L := Lang
  empty_mem := by simp [Lang, run]
  factor_closed := by
    intro u v w h
    unfold Lang at h ⊢
    rw [run_append, run_append] at h
    obtain ⟨s, hs⟩ := ne_none_iff.mp (show run .F u ≠ none by
      intro h0; rw [h0] at h; exact h rfl)
    rw [hs] at h
    simp only [Option.bind_some] at h
    have hv : run s v ≠ none := by
      intro h0; rw [h0] at h; exact h rfl
    exact sim_run v s .F (by cases s <;> simp [sim]) hv
  left_extend := by
    intro u hu
    unfold Lang at hu
    cases u with
    | nil => exact ⟨true, by simp [Lang, run, dl]⟩
    | cons a u =>
      cases a
      · exact ⟨true, by simpa [Lang, run, dl] using hu⟩
      · exact ⟨false, by simpa [Lang, run, dl] using hu⟩
  right_extend := by
    intro u hu
    obtain ⟨s, hs⟩ := ne_none_iff.mp hu
    cases s
    · exact ⟨true, by simp [Lang, run_append, hs, run, dl]⟩
    · exact ⟨false, by simp [Lang, run_append, hs, run, dl]⟩
    · exact ⟨false, by simp [Lang, run_append, hs, run, dl]⟩
    · exact ⟨true, by simp [Lang, run_append, hs, run, dl]⟩

theorem reach (k : ℕ) (hk : 3 ≤ k) (s : St) :
    (∃ w : List Bool, w.length = k ∧ run s w = some .A) ∧
    (∃ w : List Bool, w.length = k ∧ (run s w = some .B ∨ run s w = some .C)) := by
  induction k, hk using Nat.le_induction generalizing s with
  | base =>
    cases s
    · exact ⟨⟨[false, false, true], rfl, rfl⟩, ⟨[false, true, false], rfl, Or.inl rfl⟩⟩
    · exact ⟨⟨[false, false, true], rfl, rfl⟩, ⟨[false, true, false], rfl, Or.inl rfl⟩⟩
    · exact ⟨⟨[true, false, true], rfl, rfl⟩, ⟨[false, true, false], rfl, Or.inl rfl⟩⟩
    · exact ⟨⟨[true, false, true], rfl, rfl⟩, ⟨[true, false, false], rfl, Or.inr rfl⟩⟩
  | succ k _ ih =>
    obtain ⟨⟨wa, hla, hra⟩, ⟨wb, hlb, hrb⟩⟩ := ih s
    refine ⟨⟨wb ++ [true], by simp [hlb], ?_⟩, ⟨wa ++ [false], by simp [hla], ?_⟩⟩
    · rcases hrb with h | h <;> simp [run_append, h, run, dl]
    · left; simp [run_append, hra, run, dl]

theorem gluing3 : IsBlockGluing S 3 := by
  intro u v hu hv k hk
  obtain ⟨s, hs⟩ := ne_none_iff.mp (show run .F u ≠ none from hu)
  obtain ⟨⟨wa, hla, hra⟩, ⟨wb, hlb, hrb⟩⟩ := reach k hk s
  cases v with
  | nil => exact ⟨wa, hla, show run .F (u ++ wa ++ []) ≠ none by simp [run_append, hs, hra]⟩
  | cons a v =>
    have hv' : run .F (a :: v) ≠ none := hv
    cases a
    · refine ⟨wa, hla, ?_⟩
      show run .F (u ++ wa ++ false :: v) ≠ none
      simp only [run_append, hs, Option.bind_some, hra]
      simpa [run, dl] using hv'
    · refine ⟨wb, hlb, ?_⟩
      show run .F (u ++ wb ++ true :: v) ≠ none
      simp only [run_append, hs, Option.bind_some]
      rcases hrb with h | h <;> rw [h] <;> simpa [run, dl] using hv'


theorem card_split (P : List Bool → Prop) [DecidablePred P] (n : ℕ) :
    (Finset.univ.filter (fun w : Fin (n + 1) → Bool => P (List.ofFn w))).card =
      (Finset.univ.filter (fun w : Fin n → Bool => P (true :: List.ofFn w))).card +
      (Finset.univ.filter (fun w : Fin n → Bool => P (false :: List.ofFn w))).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fin.consEquiv, List.ofFn_succ]

theorem X_cons_false (c : ℕ) (l : List Bool) (h : XcLang c l) : XcLang c (false :: l) := by
  intro i j hij hd ⟨h1, h2⟩
  cases i with
  | zero => simp at h1
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact h i j (by omega) (by omega) ⟨h1, h2⟩

theorem X_cons_1000 (l : List Bool) (h : XcLang 3 l) :
    XcLang 3 (true :: false :: false :: false :: l) := by
  intro i j hij hd ⟨h1, h2⟩
  match i, j with
  | 0, 0 => omega
  | 0, 1 => simp at h2
  | 0, 2 => simp at h2
  | 0, 3 => simp at h2
  | 0, j + 4 => omega
  | 1, _ => simp at h1
  | 2, _ => simp at h1
  | 3, _ => simp at h1
  | i + 4, j =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 4 := ⟨j - 4, by omega⟩
    simp only [List.getElem?_cons_succ] at h1 h2
    exact h i j' (by omega) (by omega) ⟨h1, h2⟩

theorem X_true_zeros (c n : ℕ) : XcLang c (true :: List.ofFn (fun _ : Fin n => false)) := by
  intro i j hij _ ⟨_, h2⟩
  cases j with
  | zero => omega
  | succ j =>
    simp only [List.getElem?_cons_succ, List.ofFn_const] at h2
    rw [List.getElem?_replicate] at h2
    split_ifs at h2
    simp at h2

noncomputable def bX (n : ℕ) : ℕ := wordCount (Xc 3) n

theorem bX_eq (n : ℕ) : bX n =
    (letI := Classical.decPred (XcLang 3)
     (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (List.ofFn w))).card) := rfl

theorem bX_succ (n : ℕ) : bX n + 1 ≤ bX (n + 1) := by
  classical
  rw [bX_eq, bX_eq, card_split]
  have h1 : 1 ≤ (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (true :: List.ofFn w))).card := by
    apply Finset.card_pos.mpr
    exact ⟨fun _ => false, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact X_true_zeros 3 n⟩
  have h2 : (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (List.ofFn w))).card ≤
      (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (false :: List.ofFn w))).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact X_cons_false 3 _ hw
  exact (Nat.add_le_add h2 h1).trans_eq (Nat.add_comm _ _)


theorem card_split_false (P : List Bool → Prop) [DecidablePred P] (n : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool => P (false :: List.ofFn w))).card ≤
      (Finset.univ.filter (fun w : Fin (n + 1) → Bool => P (List.ofFn w))).card := by
  rw [card_split]; omega

theorem bX_zero : 1 ≤ bX 0 := by
  classical
  rw [bX_eq]
  apply Finset.card_pos.mpr
  refine ⟨fun _ => false, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i j _ _ ⟨h1, _⟩
  simp at h1

theorem bX_rec (n : ℕ) : bX (n + 3) + bX n ≤ bX (n + 4) := by
  classical
  rw [bX_eq (n + 4), bX_eq (n + 3), bX_eq n, card_split (fun l => XcLang 3 l) (n + 3)]
  have hF : (Finset.univ.filter (fun w : Fin (n + 3) → Bool => XcLang 3 (List.ofFn w))).card ≤
      (Finset.univ.filter (fun w : Fin (n + 3) → Bool => XcLang 3 (false :: List.ofFn w))).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact X_cons_false 3 _ hw
  have hT : (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (List.ofFn w))).card ≤
      (Finset.univ.filter (fun w : Fin (n + 3) → Bool => XcLang 3 (true :: List.ofFn w))).card := by
    have e1 := card_split_false (fun l => XcLang 3 (true :: l)) (n + 2)
    have e2 := card_split_false (fun l => XcLang 3 (true :: false :: l)) (n + 1)
    have e3 := card_split_false (fun l => XcLang 3 (true :: false :: false :: l)) n
    have e4 : (Finset.univ.filter (fun w : Fin n → Bool => XcLang 3 (List.ofFn w))).card ≤
        (Finset.univ.filter (fun w : Fin n → Bool =>
          XcLang 3 (true :: false :: false :: false :: List.ofFn w))).card := by
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact X_cons_1000 _ hw
    exact e4.trans (e3.trans (e2.trans e1))
  have := Nat.add_le_add hF hT
  omega

theorem bX_lower (n : ℕ) : ((69 : ℝ) / 50) ^ n ≤ (bX n : ℝ) := by
  have b0 := bX_zero
  have b1 : bX 0 + 1 ≤ bX 1 := bX_succ 0
  have b2 : bX 1 + 1 ≤ bX 2 := bX_succ 1
  have b3 : bX 2 + 1 ≤ bX 3 := bX_succ 2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num; exact_mod_cast b0
    | 1 => norm_num; have : (2 : ℝ) ≤ bX 1 := by exact_mod_cast (by omega : 2 ≤ bX 1)
           linarith
    | 2 => norm_num; have : (3 : ℝ) ≤ bX 2 := by exact_mod_cast (by omega : 3 ≤ bX 2)
           linarith
    | 3 => norm_num; have : (4 : ℝ) ≤ bX 3 := by exact_mod_cast (by omega : 4 ≤ bX 3)
           linarith
    | m + 4 =>
      have h3 := ih (m + 3) (by omega)
      have h0 := ih m (by omega)
      have hr : (bX (m + 3) : ℝ) + bX m ≤ bX (m + 4) := by exact_mod_cast bX_rec m
      have hp : (0 : ℝ) ≤ ((69 : ℝ) / 50) ^ m := by positivity
      have key : ((69 : ℝ) / 50) ^ (m + 4) ≤ ((69 : ℝ) / 50) ^ (m + 3) + ((69 : ℝ) / 50) ^ m := by
        have h4 : ((69 : ℝ) / 50) ^ 4 ≤ ((69 : ℝ) / 50) ^ 3 + 1 := by norm_num
        calc ((69 : ℝ) / 50) ^ (m + 4) = ((69 : ℝ) / 50) ^ m * ((69 : ℝ) / 50) ^ 4 := by ring
          _ ≤ ((69 : ℝ) / 50) ^ m * (((69 : ℝ) / 50) ^ 3 + 1) := mul_le_mul_of_nonneg_left h4 hp
          _ = _ := by ring
      linarith

def cnt (s : St) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Bool => run s (List.ofFn w) ≠ none)).card

theorem cnt_zero (s : St) : cnt s 0 = 1 := by
  simp [cnt, run]

theorem cntF (n : ℕ) : cnt .F (n + 1) = cnt .A n + cnt .B n := by
  unfold cnt; rw [card_split (fun l => run .F l ≠ none)]; simp [run, dl]; rfl
theorem cntA (n : ℕ) : cnt .A (n + 1) = cnt .B n := by
  unfold cnt; rw [card_split (fun l => run .A l ≠ none)]; simp [run, dl]; rfl
theorem cntB (n : ℕ) : cnt .B (n + 1) = cnt .A n + cnt .C n := by
  unfold cnt; rw [card_split (fun l => run .B l ≠ none)]; simp [run, dl]; rfl
theorem cntC (n : ℕ) : cnt .C (n + 1) = cnt .A n := by
  unfold cnt; rw [card_split (fun l => run .C l ≠ none)]; simp [run, dl]; rfl

def g : St → ℕ → ℕ
  | _, 0 => 1
  | .F, n + 1 => g .A n + g .B n
  | .A, n + 1 => g .B n
  | .B, n + 1 => g .A n + g .C n
  | .C, n + 1 => g .A n

theorem cnt_eq_g (n : ℕ) : ∀ s, cnt s n = g s n := by
  induction n with
  | zero => intro s; cases s <;> simp [cnt_zero, g]
  | succ n ih => intro s; cases s <;> simp [cntF, cntA, cntB, cntC, ih, g]

theorem g20 : g .F 20 = 465 := by decide

theorem wc_S (n : ℕ) : wordCount S n = cnt .F n := by
  unfold wordCount cnt
  convert rfl

theorem topEntropy_le (T : BinarySubshift) (k : ℕ) :
    topEntropy T ≤ Real.log (wordCount T (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  · exact ⟨k, rfl⟩

theorem le_topEntropy (T : BinarySubshift) (r : ℝ) (hr : 0 < r)
    (h : ∀ n : ℕ, r ^ (n + 1) ≤ (wordCount T (n + 1) : ℝ)) : Real.log r ≤ topEntropy T := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  rw [le_div_iff₀ (by positivity)]
  calc Real.log r * ((k + 1 : ℕ) : ℝ) = Real.log (r ^ (k + 1)) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log (wordCount T (k + 1) : ℝ) := Real.log_le_log (by positivity) (h k)

theorem X3_lower : Real.log ((69 : ℝ) / 50) ≤ topEntropy (Xc 3) :=
  le_topEntropy _ _ (by norm_num) (fun n => bX_lower (n + 1))

theorem S_upper : topEntropy S < Real.log ((69 : ℝ) / 50) := by
  have h := topEntropy_le S 19
  rw [wc_S, cnt_eq_g, g20] at h
  refine lt_of_le_of_lt h ?_
  rw [div_lt_iff₀ (by norm_num)]
  have : Real.log ((465 : ℕ) : ℝ) < Real.log (((69 : ℝ) / 50) ^ 20) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at this
  push_cast at this ⊢
  linarith

theorem gA3 (n : ℕ) : g .A (n + 3) = g .A (n + 1) + g .A n := by
  simp [g]

theorem gA_lower (n : ℕ) : ((33 : ℝ) / 25) ^ n ≤ (33 / 25) * (g .A n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [g]
    | 1 => norm_num [g]
    | 2 => norm_num [g]
    | m + 3 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      rw [gA3]; push_cast
      have hp : (0 : ℝ) ≤ ((33 : ℝ) / 25) ^ m := by positivity
      have key : ((33 : ℝ) / 25) ^ (m + 3) ≤ ((33 : ℝ) / 25) ^ (m + 1) + ((33 : ℝ) / 25) ^ m := by
        have h3 : ((33 : ℝ) / 25) ^ 3 ≤ (33 : ℝ) / 25 + 1 := by norm_num
        calc ((33 : ℝ) / 25) ^ (m + 3) = ((33 : ℝ) / 25) ^ m * ((33 : ℝ) / 25) ^ 3 := by ring
          _ ≤ ((33 : ℝ) / 25) ^ m * ((33 : ℝ) / 25 + 1) := mul_le_mul_of_nonneg_left h3 hp
          _ = _ := by ring
      linarith

theorem S_lower : Real.log ((33 : ℝ) / 25) ≤ topEntropy S := by
  apply le_topEntropy _ _ (by norm_num)
  intro n
  rw [wc_S, cnt_eq_g]
  have e : g .F (n + 1) = g .A n + g .A (n + 1) := by simp [g]
  rw [e]; push_cast
  have h0 := gA_lower n
  have h1 := gA_lower (n + 1)
  have hp : (0 : ℝ) ≤ ((33 : ℝ) / 25) ^ n := by positivity
  have key : ((33 : ℝ) / 25) ^ (n + 2) ≤ ((33 : ℝ) / 25) ^ n + ((33 : ℝ) / 25) ^ (n + 1) := by
    have h2 : ((33 : ℝ) / 25) ^ 2 ≤ 1 + (33 : ℝ) / 25 := by norm_num
    calc ((33 : ℝ) / 25) ^ (n + 2) = ((33 : ℝ) / 25) ^ n * ((33 : ℝ) / 25) ^ 2 := by ring
      _ ≤ ((33 : ℝ) / 25) ^ n * (1 + (33 : ℝ) / 25) := mul_le_mul_of_nonneg_left h2 hp
      _ = _ := by ring
  have e2 : ((33 : ℝ) / 25) ^ (n + 2) = (33 / 25) * ((33 : ℝ) / 25) ^ (n + 1) := by ring
  nlinarith

end BR.MCC0190

open DriveCurated.Batch228.SE977 in
theorem BR.solution : ¬ BlockGluingMinimalEntropyConjecture := by
  intro h
  have hpos : 0 < topEntropy BR.MCC0190.S :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) BR.MCC0190.S_lower
  have h1 := (h 3 (by norm_num)).1 BR.MCC0190.S BR.MCC0190.gluing3 hpos
  have h2 := BR.MCC0190.S_upper
  have h3 := BR.MCC0190.X3_lower
  linarith

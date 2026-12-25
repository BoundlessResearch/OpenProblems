import Boundless.Problems.Curated.UniversalTspBertsimasGrigni
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace UniversalTspBertsimasGrigniUpper

open Finset
open Boundless.Problems.Curated.UniversalTspBertsimasGrigni

private noncomputable def cellCoord (k : ℕ) (x : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ k * (x / 2)⌋

private noncomputable def cell (k : ℕ) (p : P) : ℤ × ℤ :=
  (cellCoord k (p 0), cellCoord k (p 1))

private noncomputable def bit (k : ℕ) (x : ℝ) : ℕ :=
  (cellCoord (k + 1) x % 2).toNat

private noncomputable def dig (p : P) (k : ℕ) : ℕ :=
  2 * bit k (p 0) + bit k (p 1)

private lemma cellCoord_succ_eq (k : ℕ) (x : ℝ) :
    cellCoord (k + 1) x = 2 * cellCoord k x + cellCoord (k + 1) x % 2 := by
  set a : ℤ := cellCoord k x
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ k * (x / 2) := Int.floor_le _
  have hlt : (2 : ℝ) ^ k * (x / 2) < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hle2 : ((2 * a : ℤ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (x / 2) := by
    push_cast
    rw [pow_succ']
    linarith
  have hlt2 : (2 : ℝ) ^ (k + 1) * (x / 2) < ((2 * a + 2 : ℤ) : ℝ) := by
    push_cast
    rw [pow_succ']
    linarith
  have hfl_ge : 2 * a ≤ cellCoord (k + 1) x := Int.le_floor.mpr hle2
  have hfl_lt : cellCoord (k + 1) x < 2 * a + 2 := Int.floor_lt.mpr hlt2
  omega

private lemma bit_lt_two (k : ℕ) (x : ℝ) : bit k x < 2 := by
  have h1 : 0 ≤ cellCoord (k + 1) x % 2 := Int.emod_nonneg _ (by norm_num)
  have h2 : cellCoord (k + 1) x % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  simp only [bit]
  omega

private lemma dig_eq_iff (p q : P) (k : ℕ) :
    dig p k = dig q k ↔
      cellCoord (k + 1) (p 0) % 2 = cellCoord (k + 1) (q 0) % 2 ∧
      cellCoord (k + 1) (p 1) % 2 = cellCoord (k + 1) (q 1) % 2 := by
  have hp0 := bit_lt_two k (p 0)
  have hp1 := bit_lt_two k (p 1)
  have hq0 := bit_lt_two k (q 0)
  have hq1 := bit_lt_two k (q 1)
  have hrp0 : 0 ≤ cellCoord (k + 1) (p 0) % 2 := Int.emod_nonneg _ (by norm_num)
  have hrp1 : 0 ≤ cellCoord (k + 1) (p 1) % 2 := Int.emod_nonneg _ (by norm_num)
  have hrq0 : 0 ≤ cellCoord (k + 1) (q 0) % 2 := Int.emod_nonneg _ (by norm_num)
  have hrq1 : 0 ≤ cellCoord (k + 1) (q 1) % 2 := Int.emod_nonneg _ (by norm_num)
  simp only [dig, bit] at *
  omega

private lemma cell_eq_iff_prefix (k : ℕ) (p q : P) :
    cell k p = cell k q ↔ cell 0 p = cell 0 q ∧ ∀ j < k, dig p j = dig q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h
      have h0 : cellCoord (k + 1) (p 0) = cellCoord (k + 1) (q 0) := congrArg Prod.fst h
      have h1 : cellCoord (k + 1) (p 1) = cellCoord (k + 1) (q 1) := congrArg Prod.snd h
      have hp0 := cellCoord_succ_eq k (p 0)
      have hq0 := cellCoord_succ_eq k (q 0)
      have hp1 := cellCoord_succ_eq k (p 1)
      have hq1 := cellCoord_succ_eq k (q 1)
      have hmod0 : cellCoord (k + 1) (p 0) % 2 = cellCoord (k + 1) (q 0) % 2 := by rw [h0]
      have hmod1 : cellCoord (k + 1) (p 1) % 2 = cellCoord (k + 1) (q 1) % 2 := by rw [h1]
      have hk0 : cellCoord k (p 0) = cellCoord k (q 0) := by omega
      have hk1 : cellCoord k (p 1) = cellCoord k (q 1) := by omega
      have hprev := ih.mp (Prod.ext hk0 hk1)
      refine ⟨hprev.1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev.2 j hlt
      · exact (dig_eq_iff p q j).mpr ⟨hmod0, hmod1⟩
    · rintro ⟨h0, hdig⟩
      have hprev : cell k p = cell k q :=
        ih.mpr ⟨h0, fun j hj => hdig j (Nat.lt_succ_of_lt hj)⟩
      have hmod := (dig_eq_iff p q k).mp (hdig k (Nat.lt_succ_self k))
      have hk0 : cellCoord k (p 0) = cellCoord k (q 0) := congrArg Prod.fst hprev
      have hk1 : cellCoord k (p 1) = cellCoord k (q 1) := congrArg Prod.snd hprev
      refine Prod.ext ?_ ?_
      · change cellCoord (k + 1) (p 0) = cellCoord (k + 1) (q 0)
        rw [cellCoord_succ_eq k (p 0), hk0, hmod.1, ← cellCoord_succ_eq k (q 0)]
      · change cellCoord (k + 1) (p 1) = cellCoord (k + 1) (q 1)
        rw [cellCoord_succ_eq k (p 1), hk1, hmod.2, ← cellCoord_succ_eq k (q 1)]

private lemma abs_sub_lt_of_cellCoord_eq {k : ℕ} {x y : ℝ}
    (h : cellCoord k x = cellCoord k y) :
    |x - y| < 2 / (2 : ℝ) ^ k := by
  have hx1 : (cellCoord k x : ℝ) ≤ (2 : ℝ) ^ k * (x / 2) := Int.floor_le _
  have hx2 : (2 : ℝ) ^ k * (x / 2) < (cellCoord k x : ℝ) + 1 := Int.lt_floor_add_one _
  have hy1 : (cellCoord k x : ℝ) ≤ (2 : ℝ) ^ k * (y / 2) := h ▸ Int.floor_le _
  have hy2 : (2 : ℝ) ^ k * (y / 2) < (cellCoord k x : ℝ) + 1 := h ▸ Int.lt_floor_add_one _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_lt]
  have h1 : (2 : ℝ) ^ k * ((x - y) / 2) < 1 := by linarith
  have h2 : -1 < (2 : ℝ) ^ k * ((x - y) / 2) := by linarith
  constructor
  · rw [← neg_div, div_lt_iff₀ hpow]
    linarith
  · rw [lt_div_iff₀ hpow]
    linarith

private lemma key_injective {p q : P} (h0 : cell 0 p = cell 0 q)
    (hdig : ∀ k : ℕ, dig p k = dig q k) : p = q := by
  have hcoord : ∀ i : Fin 2, p i = q i := by
    intro i
    by_contra hne
    have hpos : 0 < |p i - q i| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / |p i - q i|)
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hcell : cell k p = cell k q := (cell_eq_iff_prefix k p q).mpr ⟨h0, fun j _ => hdig j⟩
    have hci : cellCoord k (p i) = cellCoord k (q i) := by
      fin_cases i
      · exact congrArg Prod.fst hcell
      · exact congrArg Prod.snd hcell
    have hlt := abs_sub_lt_of_cellCoord_eq hci
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul : |p i - q i| * (2 : ℝ) ^ k < 2 := (lt_div_iff₀ hpow).mp hlt
    have hgt : 2 < |p i - q i| * (2 : ℝ) ^ k := by
      have h2 : 2 / |p i - q i| < (2 : ℝ) ^ k := hk.trans hk_pow
      have h3 := (div_lt_iff₀ hpos).mp h2
      linarith
    linarith
  ext i
  exact hcoord i

private def mortonLt (p q : P) : Prop :=
  (cell 0 p).1 < (cell 0 q).1 ∨
  ((cell 0 p).1 = (cell 0 q).1 ∧ (cell 0 p).2 < (cell 0 q).2) ∨
  (cell 0 p = cell 0 q ∧ ∃ k : ℕ, (∀ j < k, dig p j = dig q j) ∧ dig p k < dig q k)

private lemma mortonLt_irrefl (p : P) : ¬ mortonLt p p := by
  rintro (h1 | ⟨_, h2⟩ | ⟨_, k, _, hk⟩)
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact lt_irrefl _ hk

private lemma mortonLt_trans {a b c : P} (hab : mortonLt a b) (hbc : mortonLt b c) :
    mortonLt a c := by
  rcases hab with ha1 | ⟨ha1, ha2⟩ | ⟨ha0, k₁, hpre₁, hk₁⟩
  · rcases hbc with hb1 | ⟨hb1, _⟩ | ⟨hb0, _⟩
    · exact Or.inl (ha1.trans hb1)
    · exact Or.inl (hb1 ▸ ha1)
    · exact Or.inl (congrArg Prod.fst hb0 ▸ ha1)
  · rcases hbc with hb1 | ⟨hb1, hb2⟩ | ⟨hb0, _⟩
    · exact Or.inl (ha1.trans_lt hb1)
    · exact Or.inr (Or.inl ⟨ha1.trans hb1, ha2.trans hb2⟩)
    · exact Or.inr (Or.inl ⟨ha1.trans (congrArg Prod.fst hb0),
        (congrArg Prod.snd hb0) ▸ ha2⟩)
  · rcases hbc with hb1 | ⟨hb1, hb2⟩ | ⟨hb0, k₂, hpre₂, hk₂⟩
    · exact Or.inl ((congrArg Prod.fst ha0).trans_lt hb1)
    · exact Or.inr (Or.inl ⟨(congrArg Prod.fst ha0).trans hb1,
        (congrArg Prod.snd ha0).trans_lt hb2⟩)
    · refine Or.inr (Or.inr ⟨ha0.trans hb0, ?_⟩)
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · refine ⟨k₁, fun j hj => (hpre₁ j hj).trans (hpre₂ j (hj.trans hlt)), ?_⟩
        rw [← hpre₂ k₁ hlt]
        exact hk₁
      · exact ⟨k₁, fun j hj => (hpre₁ j hj).trans (hpre₂ j hj), hk₁.trans hk₂⟩
      · refine ⟨k₂, fun j hj => (hpre₁ j (hj.trans hgt)).trans (hpre₂ j hj), ?_⟩
        rw [hpre₁ k₂ hgt]
        exact hk₂

private lemma mortonLt_trichotomous (p q : P) : mortonLt p q ∨ p = q ∨ mortonLt q p := by
  rcases lt_trichotomy (cell 0 p).1 (cell 0 q).1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy (cell 0 p).2 (cell 0 q).2 with h2 | h2 | h2
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · have h0 : cell 0 p = cell 0 q := Prod.ext h1 h2
      by_cases hpq : p = q
      · exact Or.inr (Or.inl hpq)
      · classical
        have hex : ∃ k : ℕ, dig p k ≠ dig q k := by
          by_contra hall
          push Not at hall
          exact hpq (key_injective h0 hall)
        let k := Nat.find hex
        have hk_ne : dig p k ≠ dig q k := Nat.find_spec hex
        have hpre : ∀ j < k, dig p j = dig q j := fun j hj =>
          not_not.mp (Nat.find_min hex hj)
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · exact Or.inl (Or.inr (Or.inr ⟨h0, k, hpre, hlt⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0.symm, k, fun j hj => (hpre j hj).symm, hgt⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
  · exact Or.inr (Or.inr (Or.inl h1))

private lemma isStrictTotalOrder_mortonLt : IsStrictTotalOrder P mortonLt :=
  { irrefl := mortonLt_irrefl
    trans := fun _ _ _ => mortonLt_trans
    trichotomous := fun a b h1 h2 => by
      rcases mortonLt_trichotomous a b with h | h | h
      · exact (h1 h).elim
      · exact h
      · exact (h2 h).elim }

private lemma cell0_le_of_mortonLt {p q : P} (h : mortonLt p q) :
    (cell 0 p).1 < (cell 0 q).1 ∨
    ((cell 0 p).1 = (cell 0 q).1 ∧ (cell 0 p).2 ≤ (cell 0 q).2) := by
  rcases h with h1 | ⟨h1, h2⟩ | ⟨h0, _⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.le⟩
  · exact Or.inr ⟨congrArg Prod.fst h0, (congrArg Prod.snd h0).le⟩

private lemma cell_eq_between {k : ℕ} {p₁ p₂ p₃ : P}
    (h12 : mortonLt p₁ p₂) (h23 : mortonLt p₂ p₃) (h13 : cell k p₁ = cell k p₃) :
    cell k p₂ = cell k p₁ := by
  have hpre13 := (cell_eq_iff_prefix k p₁ p₃).mp h13
  have h12_0 := cell0_le_of_mortonLt h12
  have h23_0 := cell0_le_of_mortonLt h23
  have h013_1 : (cell 0 p₁).1 = (cell 0 p₃).1 := congrArg Prod.fst hpre13.1
  have h013_2 : (cell 0 p₁).2 = (cell 0 p₃).2 := congrArg Prod.snd hpre13.1
  have h0_eq : cell 0 p₂ = cell 0 p₁ := by
    apply Prod.ext <;> omega
  rw [cell_eq_iff_prefix]
  refine ⟨h0_eq, fun j hj => ?_⟩
  by_contra hne
  classical
  have hex : ∃ m : ℕ, m < k ∧ dig p₂ m ≠ dig p₁ m := ⟨j, hj, hne⟩
  let m := Nat.find hex
  have hm_lt : m < k := (Nat.find_spec hex).1
  have hm_ne : dig p₂ m ≠ dig p₁ m := (Nat.find_spec hex).2
  have hm_pre : ∀ r < m, dig p₂ r = dig p₁ r := fun r hr => by
    by_contra h
    exact Nat.find_min hex hr ⟨hr.trans hm_lt, h⟩
  have hdig12 : dig p₁ m < dig p₂ m := by
    rcases h12 with h1 | ⟨_, h2⟩ | ⟨_, k₁, hk₁_pre, hk₁_lt⟩
    · have := congrArg Prod.fst h0_eq; omega
    · have := congrArg Prod.snd h0_eq; omega
    · rcases lt_trichotomy k₁ m with hlt | rfl | hgt
      · exact absurd (hm_pre k₁ hlt).symm (ne_of_lt hk₁_lt)
      · exact hk₁_lt
      · exact absurd (hk₁_pre m hgt).symm hm_ne
  have hdig23 : dig p₂ m < dig p₃ m := by
    rcases h23 with h1 | ⟨_, h2⟩ | ⟨_, k₂, hk₂_pre, hk₂_lt⟩
    · have := congrArg Prod.fst h0_eq; omega
    · have := congrArg Prod.snd h0_eq; omega
    · rcases lt_trichotomy k₂ m with hlt | rfl | hgt
      · have heq := (hm_pre k₂ hlt).trans (hpre13.2 k₂ (hlt.trans hm_lt))
        exact absurd heq (ne_of_lt hk₂_lt)
      · exact hk₂_lt
      · have heq := (hk₂_pre m hgt).trans (hpre13.2 m hm_lt).symm
        exact absurd heq hm_ne
  rw [← hpre13.2 m hm_lt] at hdig23
  omega

private lemma cell_injOn_jumps {m k : ℕ} {s : Fin (m + 1) → P} (hs : SortedBy mortonLt s)
    {i₁ i₂ : Fin m}
    (hj₁ : cell k (s i₁.castSucc) ≠ cell k (s i₁.succ))
    (hj₂ : cell k (s i₂.castSucc) ≠ cell k (s i₂.succ))
    (heq : cell k (s i₁.castSucc) = cell k (s i₂.castSucc)) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc_le : i₁.succ ≤ i₂.castSucc := by
      change i₁.val + 1 ≤ i₂.val
      exact hlt
    rcases eq_or_lt_of_le hsucc_le with h_eq | h_lt
    · exact hj₁ (heq.trans (congrArg (fun idx => cell k (s idx)) h_eq.symm))
    · have h1 := hs i₁.castSucc i₁.succ Fin.castSucc_lt_succ
      have h2 := hs i₁.succ i₂.castSucc h_lt
      exact hj₁ (cell_eq_between h1 h2 heq).symm
  · have hsucc_le : i₂.succ ≤ i₁.castSucc := by
      change i₂.val + 1 ≤ i₁.val
      exact hgt
    rcases eq_or_lt_of_le hsucc_le with h_eq | h_lt
    · exact hj₂ (heq.symm.trans (congrArg (fun idx => cell k (s idx)) h_eq.symm))
    · have h1 := hs i₂.castSucc i₂.succ Fin.castSucc_lt_succ
      have h2 := hs i₂.succ i₁.castSucc h_lt
      exact hj₂ (cell_eq_between h1 h2 heq.symm).symm

private lemma dist_sq_eq (p q : P) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_lt_of_cell_eq {k : ℕ} {p q : P} (h : cell k p = cell k q) :
    dist p q < 3 / (2 : ℝ) ^ k := by
  have h0 := abs_sub_lt_of_cellCoord_eq (congrArg Prod.fst h)
  have h1 := abs_sub_lt_of_cellCoord_eq (congrArg Prod.snd h)
  have hsq0 : (p 0 - q 0) ^ 2 < (2 / (2 : ℝ) ^ k) ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (p 0 - q 0)]) h0
  have hsq1 : (p 1 - q 1) ^ 2 < (2 / (2 : ℝ) ^ k) ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (p 1 - q 1)]) h1
  have hdsq : dist p q ^ 2 < (3 / (2 : ℝ) ^ k) ^ 2 := by
    rw [dist_sq_eq]
    have hpow : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
    have h89 : 2 * (2 / (2 : ℝ) ^ k) ^ 2 < (3 / (2 : ℝ) ^ k) ^ 2 := by
      have hlt : 8 / ((2 : ℝ) ^ k) ^ 2 < 9 / ((2 : ℝ) ^ k) ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) hpow
      have hL : 2 * (2 / (2 : ℝ) ^ k) ^ 2 = 8 / ((2 : ℝ) ^ k) ^ 2 := by ring
      have hR : (3 / (2 : ℝ) ^ k) ^ 2 = 9 / ((2 : ℝ) ^ k) ^ 2 := by ring
      linarith
    linarith
  nlinarith [dist_nonneg (x := p) (y := q), show (0 : ℝ) ≤ 3 / (2 : ℝ) ^ k by positivity]

private lemma dist_lt_three_of_inSquare {p q : P} (hp : InSquare p) (hq : InSquare q) :
    dist p q < 3 := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hq0 := hq 0
  have hq1 := hq 1
  have h0 : (p 0 - q 0) ^ 2 ≤ 1 := by nlinarith
  have h1 : (p 1 - q 1) ^ 2 ≤ 1 := by nlinarith
  have hdsq : dist p q ^ 2 < 9 := by
    rw [dist_sq_eq]
    linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma abs_sub_ge_of_cellCoord_diff_ge_three {k : ℕ} {x y : ℝ}
    (h : 3 ≤ |cellCoord k x - cellCoord k y|) :
    4 / (2 : ℝ) ^ k ≤ |x - y| := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hx1 : (cellCoord k x : ℝ) ≤ (2 : ℝ) ^ k * (x / 2) := Int.floor_le _
  have hx2 : (2 : ℝ) ^ k * (x / 2) < (cellCoord k x : ℝ) + 1 := Int.lt_floor_add_one _
  have hy1 : (cellCoord k y : ℝ) ≤ (2 : ℝ) ^ k * (y / 2) := Int.floor_le _
  have hy2 : (2 : ℝ) ^ k * (y / 2) < (cellCoord k y : ℝ) + 1 := Int.lt_floor_add_one _
  have hcase : 3 ≤ cellCoord k x - cellCoord k y ∨ 3 ≤ cellCoord k y - cellCoord k x := by
    rcases le_or_gt 0 (cellCoord k x - cellCoord k y) with hnn | hneg
    · left; rwa [abs_of_nonneg hnn] at h
    · right; rw [abs_of_neg hneg] at h; omega
  rw [div_le_iff₀ hpow]
  rcases hcase with h1 | h2
  · have h1r : (3 : ℝ) ≤ (cellCoord k x : ℝ) - (cellCoord k y : ℝ) := by exact_mod_cast h1
    have hdiff : 2 < (2 : ℝ) ^ k * ((x - y) / 2) := by linarith
    have habs : x - y ≤ |x - y| := le_abs_self _
    have hmul : (x - y) * (2 : ℝ) ^ k ≤ |x - y| * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right habs hpow.le
    linarith
  · have h2r : (3 : ℝ) ≤ (cellCoord k y : ℝ) - (cellCoord k x : ℝ) := by exact_mod_cast h2
    have hdiff : 2 < (2 : ℝ) ^ k * ((y - x) / 2) := by linarith
    have habs : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
    have hmul : (y - x) * (2 : ℝ) ^ k ≤ |x - y| * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right habs hpow.le
    linarith

private lemma dist_ge_of_same_mod3 {k : ℕ} {p q : P}
    (hne : cell k p ≠ cell k q)
    (hm0 : (cell k p).1 % 3 = (cell k q).1 % 3)
    (hm1 : (cell k p).2 % 3 = (cell k q).2 % 3) :
    4 / (2 : ℝ) ^ k ≤ dist p q := by
  have hne_or : (cell k p).1 ≠ (cell k q).1 ∨ (cell k p).2 ≠ (cell k q).2 := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext hall.1 hall.2)
  rcases hne_or with h0 | h1
  · have hdiff : 3 ≤ |cellCoord k (p 0) - cellCoord k (q 0)| := by
      simp only [cell] at h0 hm0
      rcases le_or_gt (cellCoord k (p 0)) (cellCoord k (q 0)) with hle | hgt
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        omega
    have habs := abs_sub_ge_of_cellCoord_diff_ge_three hdiff
    have hle : |p 0 - q 0| ≤ dist p q := by
      have hsq : |p 0 - q 0| ^ 2 ≤ dist p q ^ 2 := by
        rw [sq_abs, dist_sq_eq]
        linarith [sq_nonneg (p 1 - q 1)]
      nlinarith [abs_nonneg (p 0 - q 0), dist_nonneg (x := p) (y := q)]
    exact habs.trans hle
  · have hdiff : 3 ≤ |cellCoord k (p 1) - cellCoord k (q 1)| := by
      simp only [cell] at h1 hm1
      rcases le_or_gt (cellCoord k (p 1)) (cellCoord k (q 1)) with hle | hgt
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        omega
    have habs := abs_sub_ge_of_cellCoord_diff_ge_three hdiff
    have hle : |p 1 - q 1| ≤ dist p q := by
      have hsq : |p 1 - q 1| ^ 2 ≤ dist p q ^ 2 := by
        rw [sq_abs, dist_sq_eq]
        linarith [sq_nonneg (p 0 - q 0)]
      nlinarith [abs_nonneg (p 1 - q 1), dist_nonneg (x := p) (y := q)]
    exact habs.trans hle

private lemma dist_le_subpath {m : ℕ} (u : Fin (m + 1) → P) (a b : Fin (m + 1)) (hab : a ≤ b) :
    dist (u a) (u b) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val),
        dist (u i.castSucc) (u i.succ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : a = b := Fin.ext (by omega)
    subst hba
    rw [dist_self]
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  | succ d ih =>
    let b' : Fin (m + 1) := ⟨a.val + d, by omega⟩
    let idx : Fin m := ⟨a.val + d, by omega⟩
    have hb'_le : a ≤ b' := by change a.val ≤ a.val + d; omega
    have hih := ih b' hb'_le rfl
    have htri : dist (u a) (u b) ≤ dist (u a) (u b') + dist (u b') (u b) := dist_triangle _ _ _
    have hstep : dist (u b') (u b) = dist (u idx.castSucc) (u idx.succ) := by
      congr 2
      exact Fin.ext (by simp [idx, hd]; omega)
    have hfilt :
        Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val) =
          insert idx (Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b'.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        idx, b', hd]
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b'.val) := by
      simp [idx, b']
    rw [hfilt, Finset.sum_insert hnotmem]
    linarith

private lemma dist_le_pathLength {m : ℕ} (u : Fin (m + 1) → P) (a b : Fin (m + 1)) :
    dist (u a) (u b) ≤ pathLength u := by
  rcases le_total a b with hab | hba
  · exact (dist_le_subpath u a b hab).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => dist_nonneg))
  · rw [dist_comm]
    exact (dist_le_subpath u b a hba).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => dist_nonneg))

private lemma subset_sep_le_pathLength {m : ℕ} (u : Fin (m + 1) → P)
    (B : Finset (Fin (m + 1))) {L : ℝ} (hB : 1 ≤ B.card)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → L ≤ dist (u x) (u y)) :
    ((B.card - 1 : ℕ) : ℝ) * L ≤ pathLength u := by
  let q := B.card
  let emb : Fin q ↪o Fin (m + 1) := B.orderEmbOfFin rfl
  let seg : Fin (q - 1) → Finset (Fin m) := fun r =>
    Finset.univ.filter (fun i : Fin m =>
      (emb ⟨r.val, by omega⟩).val ≤ i.val ∧ i.val < (emb ⟨r.val + 1, by omega⟩).val)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (q - 1))) seg := by
    intro r₁ _ r₂ _ hne
    change Disjoint (seg r₁) (seg r₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : emb ⟨r₁.val + 1, by omega⟩ ≤ emb ⟨r₂.val, by omega⟩ :=
        emb.monotone (by change r₁.val + 1 ≤ r₂.val; omega)
      have : (emb ⟨r₁.val + 1, by omega⟩).val ≤ (emb ⟨r₂.val, by omega⟩).val := hle
      omega
    · have hle : emb ⟨r₂.val + 1, by omega⟩ ≤ emb ⟨r₁.val, by omega⟩ :=
        emb.monotone (by change r₂.val + 1 ≤ r₁.val; omega)
      have : (emb ⟨r₂.val + 1, by omega⟩).val ≤ (emb ⟨r₁.val, by omega⟩).val := hle
      omega
  have hstep : ∀ r : Fin (q - 1), L ≤ ∑ i ∈ seg r, dist (u i.castSucc) (u i.succ) := by
    intro r
    let a := emb ⟨r.val, by omega⟩
    let b := emb ⟨r.val + 1, by omega⟩
    have haB : a ∈ B := Finset.orderEmbOfFin_mem B rfl ⟨r.val, by omega⟩
    have hbB : b ∈ B := Finset.orderEmbOfFin_mem B rfl ⟨r.val + 1, by omega⟩
    have hab_lt : a < b := emb.strictMono (by change r.val < r.val + 1; omega)
    exact (hsep a haB b hbB hab_lt.ne).trans (dist_le_subpath u a b hab_lt.le)
  have hsum : ((q - 1 : ℕ) : ℝ) * L ≤
      ∑ r : Fin (q - 1), ∑ i ∈ seg r, dist (u i.castSucc) (u i.succ) := by
    calc ((q - 1 : ℕ) : ℝ) * L
        = ∑ _r : Fin (q - 1), L := by simp
      _ ≤ ∑ r : Fin (q - 1), ∑ i ∈ seg r, dist (u i.castSucc) (u i.succ) :=
          Finset.sum_le_sum (fun r _ => hstep r)
  have hbi : ∑ r : Fin (q - 1), ∑ i ∈ seg r, dist (u i.castSucc) (u i.succ) =
      ∑ i ∈ (Finset.univ : Finset (Fin (q - 1))).biUnion seg, dist (u i.castSucc) (u i.succ) :=
    (Finset.sum_biUnion hdisj).symm
  have hle_tot :
      ∑ i ∈ (Finset.univ : Finset (Fin (q - 1))).biUnion seg, dist (u i.castSucc) (u i.succ) ≤
        pathLength u :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => dist_nonneg)
  exact hsum.trans (hbi.le.trans hle_tot)

private lemma exists_scale_of_pos_lt_three {d : ℝ} (hd0 : 0 < d) (hd3 : d < 3) :
    ∃ k : ℕ, 3 / (2 : ℝ) ^ k ≤ d ∧ d < 6 / (2 : ℝ) ^ k := by
  classical
  have hex : ∃ k : ℕ, 3 / (2 : ℝ) ^ k ≤ d := by
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / d)
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine ⟨k, (div_le_iff₀ hpow).mpr ?_⟩
    have h1 : 3 / d < (2 : ℝ) ^ k := hk.trans hk_pow
    have h2 := (div_lt_iff₀ hd0).mp h1
    linarith
  let k := Nat.find hex
  have hk_le : 3 / (2 : ℝ) ^ k ≤ d := Nat.find_spec hex
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk_le
    norm_num at hk_le
    linarith
  have hprev : d < 3 / (2 : ℝ) ^ (k - 1) := by
    have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne0) Nat.one_pos)
    push Not at hmin
    exact hmin
  refine ⟨k, hk_le, ?_⟩
  have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne0), pow_succ']
  have h6 : 6 / (2 : ℝ) ^ k = 3 / (2 : ℝ) ^ (k - 1) := by
    rw [hpow_eq]
    ring
  rwa [h6]

private lemma sorted_edge_bound {m : ℕ} {s : Fin (m + 1) → P}
    (hsq : ∀ i, InSquare (s i)) (hs : SortedBy mortonLt s)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    let e : Fin m → ℝ := fun i => dist (s i.castSucc) (s i.succ)
    let τ := Tuple.sortDesc e
    e (τ j) ≤ 27 * pathLength (s ∘ σ) / ((j.val : ℝ) + 1) := by
  intro e τ
  set opt : ℝ := pathLength (s ∘ σ)
  have hopt_nn : 0 ≤ opt := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hdj_le_opt : e (τ j) ≤ opt := by
    have h := dist_le_pathLength (s ∘ σ) (σ.symm (τ j).castSucc) (σ.symm (τ j).succ)
    simpa [e, opt] using h
  by_cases hj9 : j.val + 1 ≤ 9
  · have hj9r : (j.val : ℝ) + 1 ≤ 9 := by exact_mod_cast hj9
    have hj_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hj_pos]
    nlinarith
  · push Not at hj9
    by_cases hdj0 : e (τ j) = 0
    · rw [hdj0]
      positivity
    · have hdj_pos : 0 < e (τ j) := lt_of_le_of_ne dist_nonneg (Ne.symm hdj0)
      have hdj_lt3 : e (τ j) < 3 := dist_lt_three_of_inSquare (hsq _) (hsq _)
      obtain ⟨k, hk_le, hk_lt⟩ := exists_scale_of_pos_lt_three hdj_pos hdj_lt3
      let I : Finset (Fin m) := (Finset.univ.filter (fun r : Fin m => r ≤ j)).image τ
      have hI_card : I.card = j.val + 1 := by
        rw [Finset.card_image_of_injective _ τ.injective]
        have hfilt : Finset.univ.filter (fun r : Fin m => r ≤ j) = Finset.Iic j := by
          ext r; simp
        rw [hfilt, Fin.card_Iic]
      have hI_jump : ∀ i ∈ I, cell k (s i.castSucc) ≠ cell k (s i.succ) := by
        intro i hi
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
        have hrle : r ≤ j := (Finset.mem_filter.mp hr).2
        have hge : e (τ j) ≤ e (τ r) := Tuple.antitone_sortDesc e hrle
        intro hceq
        have hlt := dist_lt_of_cell_eq hceq
        linarith
      let color : Fin m → Fin 3 × Fin 3 := fun i =>
        (⟨((cell k (s i.castSucc)).1 % 3).toNat, by
          have h1 := Int.emod_nonneg (cell k (s i.castSucc)).1 (by norm_num : (3 : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos (cell k (s i.castSucc)).1 (by norm_num : (0 : ℤ) < 3)
          omega⟩,
         ⟨((cell k (s i.castSucc)).2 % 3).toNat, by
          have h1 := Int.emod_nonneg (cell k (s i.castSucc)).2 (by norm_num : (3 : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos (cell k (s i.castSucc)).2 (by norm_num : (0 : ℤ) < 3)
          omega⟩)
      have hex_col : ∃ c : Fin 3 × Fin 3, I.card ≤ 9 * (I.filter (fun i => color i = c)).card := by
        by_contra hall
        push Not at hall
        have hsum : I.card = ∑ c : Fin 3 × Fin 3, (I.filter (fun i => color i = c)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext i
            simp
          · intro c₁ _ c₂ _ hne
            exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
        have hmul : 9 * I.card < 9 * I.card := by
          calc 9 * I.card
              = ∑ c : Fin 3 × Fin 3, 9 * (I.filter (fun i => color i = c)).card := by
                  rw [hsum, Finset.mul_sum]
            _ < ∑ _c : Fin 3 × Fin 3, I.card :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hall c)
            _ = 9 * I.card := by simp [Fintype.card_prod]
        exact lt_irrefl _ hmul
      obtain ⟨c, hc_card⟩ := hex_col
      let B : Finset (Fin m) := I.filter (fun i => color i = c)
      have hB_card_ge : I.card ≤ 9 * B.card := hc_card
      have hB_ge2 : 2 ≤ B.card := by omega
      let B' : Finset (Fin (m + 1)) := B.image (fun i => σ.symm i.castSucc)
      have hB'_card : B'.card = B.card := by
        refine Finset.card_image_of_injective B ?_
        intro i₁ i₂ h
        exact Fin.castSucc_injective m (σ.symm.injective h)
      have hB'_sep : ∀ x ∈ B', ∀ y ∈ B', x ≠ y →
          4 / (2 : ℝ) ^ k ≤ dist ((s ∘ σ) x) ((s ∘ σ) y) := by
        intro x hx y hy hxy
        obtain ⟨i₁, hi₁B, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i₂, hi₂B, rfl⟩ := Finset.mem_image.mp hy
        have hi_ne : i₁ ≠ i₂ := fun heq => hxy (by rw [heq])
        have hi₁I : i₁ ∈ I := (Finset.mem_filter.mp hi₁B).1
        have hi₂I : i₂ ∈ I := (Finset.mem_filter.mp hi₂B).1
        have hcell_ne : cell k (s i₁.castSucc) ≠ cell k (s i₂.castSucc) := fun hceq =>
          hi_ne (cell_injOn_jumps hs (hI_jump i₁ hi₁I) (hI_jump i₂ hi₂I) hceq)
        have hcol_eq : color i₁ = color i₂ :=
          (Finset.mem_filter.mp hi₁B).2.trans (Finset.mem_filter.mp hi₂B).2.symm
        have hm0 : (cell k (s i₁.castSucc)).1 % 3 = (cell k (s i₂.castSucc)).1 % 3 := by
          have hv := congrArg (fun t : Fin 3 × Fin 3 => t.1.val) hcol_eq
          dsimp only [color] at hv
          have ha := Int.emod_nonneg (cell k (s i₁.castSucc)).1 (by norm_num : (3 : ℤ) ≠ 0)
          have hb := Int.emod_nonneg (cell k (s i₂.castSucc)).1 (by norm_num : (3 : ℤ) ≠ 0)
          omega
        have hm1 : (cell k (s i₁.castSucc)).2 % 3 = (cell k (s i₂.castSucc)).2 % 3 := by
          have hv := congrArg (fun t : Fin 3 × Fin 3 => t.2.val) hcol_eq
          dsimp only [color] at hv
          have ha := Int.emod_nonneg (cell k (s i₁.castSucc)).2 (by norm_num : (3 : ℤ) ≠ 0)
          have hb := Int.emod_nonneg (cell k (s i₂.castSucc)).2 (by norm_num : (3 : ℤ) ≠ 0)
          omega
        simpa [Function.comp] using dist_ge_of_same_mod3 hcell_ne hm0 hm1
      have hsub_le := subset_sep_le_pathLength (s ∘ σ) B' (by omega) hB'_sep
      rw [hB'_card] at hsub_le
      have h18 : j.val + 1 ≤ 18 * (B.card - 1) := by omega
      have h18r : (j.val : ℝ) + 1 ≤ 18 * ((B.card - 1 : ℕ) : ℝ) := by exact_mod_cast h18
      have hj_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hj_pos]
      have h27 : ((j.val : ℝ) + 1) * (6 / (2 : ℝ) ^ k) ≤
          27 * (((B.card - 1 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ k)) := by
        have : 27 * (((B.card - 1 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ k)) =
            (18 * ((B.card - 1 : ℕ) : ℝ)) * (6 / (2 : ℝ) ^ k) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h18r (by positivity)
      have hedg : e (τ j) * ((j.val : ℝ) + 1) ≤ ((j.val : ℝ) + 1) * (6 / (2 : ℝ) ^ k) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hk_lt.le hj_pos.le
      linarith

end UniversalTspBertsimasGrigniUpper

theorem BR.solution : Boundless.Problems.Curated.UniversalTspBertsimasGrigni.Upper := by
  refine ⟨UniversalTspBertsimasGrigniUpper.mortonLt,
    UniversalTspBertsimasGrigniUpper.isStrictTotalOrder_mortonLt,
    81, by norm_num, fun n hn m hm s hsq hs σ => ?_⟩
  rcases m with _ | m'
  · simp [Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength]
  · let e : Fin (m' + 1) → ℝ := fun i => dist (s i.castSucc) (s i.succ)
    let τ := Tuple.sortDesc e
    have hsum_eq :
        Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength s =
          ∑ j : Fin (m' + 1), e (τ j) :=
      (Fintype.sum_equiv τ (fun j => e (τ j)) e (fun _ => rfl)).symm
    have hopt_nn : 0 ≤ Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength (s ∘ σ) :=
      Finset.sum_nonneg (fun _ _ => dist_nonneg)
    have hterm : ∀ j : Fin (m' + 1),
        e (τ j) ≤
          27 * Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength (s ∘ σ) *
            ((1 : ℝ) / ((j.val : ℝ) + 1)) := fun j => by
      have h := UniversalTspBertsimasGrigniUpper.sorted_edge_bound hsq hs σ j
      simpa [e, τ, div_eq_mul_inv, mul_assoc] using h
    have hsum_le :
        Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength s ≤
          27 * Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength (s ∘ σ) *
            ∑ j : Fin (m' + 1), (1 : ℝ) / ((j.val : ℝ) + 1) := by
      rw [hsum_eq, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hterm j)
    have hharm : ∑ j : Fin (m' + 1), (1 : ℝ) / ((j.val : ℝ) + 1) ≤
        1 + Real.log ((m' + 1 : ℕ) : ℝ) := by
      have hfin : ∑ j : Fin (m' + 1), (1 : ℝ) / ((j.val : ℝ) + 1) =
          ((harmonic (m' + 1) : ℚ) : ℝ) := by
        rw [harmonic, Rat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (1 : ℝ) / ((j : ℝ) + 1))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [one_div]
      rw [hfin]
      exact harmonic_le_one_add_log (m' + 1)
    have hlog_le : Real.log ((m' + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m' + 1 ≤ n))
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_ge : (1 : ℝ) / 2 < Real.log (n : ℝ) :=
      (lt_trans (by norm_num : (1 : ℝ) / 2 < 0.6931471803) Real.log_two_gt_d9).trans_le hlog2_le
    have h1_add : 1 + Real.log ((m' + 1 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
    have h27 :
        27 * Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength (s ∘ σ) *
          ∑ j : Fin (m' + 1), (1 : ℝ) / ((j.val : ℝ) + 1) ≤
        27 * Boundless.Problems.Curated.UniversalTspBertsimasGrigni.pathLength (s ∘ σ) *
          (3 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hharm.trans h1_add) (by positivity)
    linarith

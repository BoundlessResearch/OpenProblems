import Boundless.Problems.Curated.HanusaNathMonotonicityConjecturesIsScS2

namespace SelfConjugateCoreCounterexample

open Classical
open Boundless.Problems.Curated.SelfConjugateCoreMonotonicity

/-! ## Part 1: Computable Enumeration of Self-Conjugate Partitions via Diagonal Hooks -/

/-- All strictly decreasing lists of odd integers `< 2 * k` summing to `rem`. -/
def oddStrictAux : ℕ → ℕ → List (List ℕ)
  | 0, rem => if rem = 0 then [[]] else []
  | k + 1, rem =>
    let h := 2 * k + 1
    let withH := if h ≤ rem then (oddStrictAux k (rem - h)).map (h :: ·) else []
    withH ++ oddStrictAux k rem

/-- Completeness of `oddStrictAux`. -/
lemma oddStrictAux_complete : ∀ (k rem : ℕ) (L : List ℕ),
    L.sum = rem → L.Pairwise (· > ·) → (∀ x ∈ L, x % 2 = 1 ∧ x < 2 * k) →
    L ∈ oddStrictAux k rem
  | 0, rem, L, hsum, _, hmem => by
    cases L with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      simp [oddStrictAux]
    | cons a tl =>
      have := (hmem a (List.mem_cons_self ..)).2
      omega
  | k + 1, rem, L, hsum, hpair, hmem => by
    simp only [oddStrictAux, List.mem_append]
    cases L with
    | nil =>
      right
      exact oddStrictAux_complete k rem [] hsum hpair (by simp)
    | cons a tl =>
      have ⟨ha_odd, ha_lt⟩ := hmem a (List.mem_cons_self ..)
      by_cases ha_eq : a = 2 * k + 1
      · subst ha_eq
        left
        have hle : 2 * k + 1 ≤ rem := by
          simp only [List.sum_cons] at hsum; omega
        simp only [hle, ↓reduceIte, List.mem_map]
        refine ⟨tl, oddStrictAux_complete k (rem - (2 * k + 1)) tl ?_ ?_ ?_, rfl⟩
        · simp only [List.sum_cons] at hsum; omega
        · exact (List.pairwise_cons.mp hpair).2
        · intro x hx
          have hlt := (List.pairwise_cons.mp hpair).1 x hx
          have hxodd := (hmem x (List.mem_cons_of_mem _ hx)).1
          exact ⟨hxodd, by omega⟩
      · right
        refine oddStrictAux_complete k rem (a :: tl) hsum hpair ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact ⟨ha_odd, by omega⟩
        · have hlt := (List.pairwise_cons.mp hpair).1 x hxtl
          have hxodd := (hmem x (List.mem_cons_of_mem _ hxtl)).1
          exact ⟨hxodd, by omega⟩

/-- Reconstructed column lengths (equals row lengths) from the list `L` of diagonal hooks. -/
def colFromDiag (L : List ℕ) (i : ℕ) : ℕ :=
  if i < L.length then
    i + (L.getD i 0 + 1) / 2
  else
    ((List.range L.length).filter (fun j => i < j + (L.getD j 0 + 1) / 2)).length

/-- List of column lengths for `0 ≤ i < n`. -/
def colsTable (n : ℕ) (L : List ℕ) : List ℕ :=
  (List.range n).map (colFromDiag L)

/-- Positive parts reconstructed from `L`. -/
def rowsFromDiag (n : ℕ) (L : List ℕ) : List ℕ :=
  (colsTable n L).filter (fun r => decide (0 < r))

/-- Computable `s`-core predicate on a precomputed column-length table `c`. -/
def isCoreTable (c : List ℕ) (s : ℕ) : Bool :=
  (List.range c.length).all fun i =>
    let ci := c.getD i 0
    (List.range ci).all fun j =>
      decide ((ci - j + c.getD j 0 - i - 1) % s ≠ 0)

/-- Computable check that `L` reconstructs a valid self-conjugate partition of `n` with diagonal `L`. -/
def validDiag (n : ℕ) (L : List ℕ) : Bool :=
  let c := colsTable n L
  let rows := c.filter (fun r => decide (0 < r))
  let k := ((List.range n).filter (fun i => decide (i < c.getD i 0))).length
  decide (rows.sum = n) &&
  (List.range n).all (fun i => decide ((rows.filter (fun r => decide (i < r))).length = c.getD i 0)) &&
  (List.range n).all (fun i => decide (((List.range n).filter (fun j => decide (i < c.getD j 0))).length = c.getD i 0)) &&
  decide ((List.range k).map (fun i => 2 * (c.getD i 0 - i) - 1) = L)

lemma oddStrict40_nodup : (oddStrictAux 20 40).Nodup := by decide
lemma oddStrict40_valid : (oddStrictAux 20 40).all (validDiag 40) = true := by decide
lemma oddStrict40_core10 :
    ((oddStrictAux 20 40).filter (fun L => isCoreTable (colsTable 40 L) 10)).length = 16 := by
  decide
lemma oddStrict40_core12 :
    ((oddStrictAux 20 40).filter (fun L => isCoreTable (colsTable 40 L) 12)).length = 16 := by
  decide

/-! ## Part 2: Structural Bridge between `Nat.Partition n` and Diagonal Hook Lists -/

lemma colLen_anti {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hij : i ≤ j) :
    colLen p j ≤ colLen p i := by
  unfold colLen
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro a
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma colLen_eq_zero {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : n ≤ j) :
    colLen p j = 0 := by
  unfold colLen
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro r hr
  have hle : r ≤ n := by
    have := Multiset.le_sum_of_mem hr
    rw [p.parts_sum] at this
    exact this
  omega

lemma rowLen_eq_zero {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : n ≤ i) :
    rowLen p i = 0 := by
  unfold rowLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hle : colLen p j ≤ n := by
    calc colLen p j ≤ p.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ p.parts.sum := by
        have h1 : ∀ m : Multiset ℕ, (∀ r ∈ m, 0 < r) → m.card ≤ m.sum := by
          intro m hm
          induction m using Multiset.induction with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.card_cons, Multiset.sum_cons]
            have ha := hm a (Multiset.mem_cons_self a s)
            have hs := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
            omega
        exact h1 p.parts fun r hr => p.parts_pos hr
      _ = n := p.parts_sum
  omega

lemma colLen_pred_eq_count_add {n : ℕ} (p : Nat.Partition n) (r : ℕ) (hr : 1 ≤ r) :
    colLen p (r - 1) = p.parts.count r + colLen p r := by
  unfold colLen
  have hgen : ∀ m : Multiset ℕ,
      (m.filter (fun x => r - 1 < x)).card = m.count r + (m.filter (fun x => r < x)).card := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.filter_cons, Multiset.count_cons]
      by_cases ha : a = r
      · rw [ha]
        have h1 : r - 1 < r := by omega
        simp [h1]
        omega
      · by_cases hgt : r < a
        · have h1 : r - 1 < a := by omega
          have hne : r ≠ a := Ne.symm ha
          simp [h1, hgt, hne]
          omega
        · have h1 : ¬ r - 1 < a := by omega
          have hne : r ≠ a := Ne.symm ha
          simp [h1, hgt, hne]
          exact ih
  exact hgen p.parts

lemma partition_eq_of_colLen_eq {n : ℕ} {p q : Nat.Partition n}
    (h : ∀ j, colLen p j = colLen q j) : p = q := by
  ext1
  rw [Multiset.ext]
  intro r
  cases r with
  | zero =>
    have hp : p.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun h0 => by
      have := p.parts_pos h0; omega
    have hq : q.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun h0 => by
      have := q.parts_pos h0; omega
    rw [hp, hq]
  | succ k =>
    have hp := colLen_pred_eq_count_add p (k + 1) (by omega)
    have hq := colLen_pred_eq_count_add q (k + 1) (by omega)
    have h1 := h k
    have h2 := h (k + 1)
    simp only [Nat.add_sub_cancel] at hp hq
    omega

lemma sum_colLen {n : ℕ} (p : Nat.Partition n) :
    ∑ j ∈ Finset.range n, colLen p j = n := by
  unfold colLen
  have hcard : ∀ m : Multiset ℕ, (∀ r ∈ m, r ≤ n) →
      ∑ j ∈ Finset.range n, (m.filter (fun r => j < r)).card = m.sum := by
    intro m hm
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have ha : a ≤ n := hm a (Multiset.mem_cons_self a s)
      have hs := ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
      have hstep : ∀ j, ((a ::ₘ s).filter (fun r => j < r)).card =
          (if j < a then 1 else 0) + (s.filter (fun r => j < r)).card := by
        intro j
        rw [Multiset.filter_cons]
        split_ifs <;> simp [Nat.add_comm]
      simp_rw [hstep, Finset.sum_add_distrib, hs, Multiset.sum_cons]
      have ha_sum : ∑ j ∈ Finset.range n, (if j < a then 1 else 0) = a := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hflt : (Finset.range n).filter (fun j => j < a) = Finset.range a := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt, Finset.card_range]
      rw [ha_sum]
  rw [hcard p.parts]
  · exact p.parts_sum
  · intro r hr
    have := Multiset.le_sum_of_mem hr
    rw [p.parts_sum] at this
    exact this

/-- Durfee square side length of a partition `p`. -/
def durfee {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.range n).filter (fun i => i < colLen p i)).card

lemma durfee_filter_eq_range {n : ℕ} (p : Nat.Partition n) :
    (Finset.range n).filter (fun i => i < colLen p i) = Finset.range (durfee p) := by
  have hdown : ∀ a b, a < b → b ∈ (Finset.range n).filter (fun i => i < colLen p i) →
      a ∈ (Finset.range n).filter (fun i => i < colLen p i) := by
    intro a b hab hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, lt_of_lt_of_le (lt_trans hab hb.2) (colLen_anti p hab.le)⟩
  have hgen : ∀ (S : Finset ℕ), (∀ a b, a < b → b ∈ S → a ∈ S) → S = Finset.range S.card := by
    intro S hS
    by_contra hne
    have hnot : ∃ x, x ∈ S ∧ S.card ≤ x := by
      by_contra hall
      push Not at hall
      have hsub : S ⊆ Finset.range S.card := fun x hx => Finset.mem_range.mpr (hall x hx)
      exact hne (Finset.eq_of_subset_of_card_le hsub (by simp))
    obtain ⟨x, hxS, hxge⟩ := hnot
    have hsub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      by_cases hyx : y = x
      · exact hyx ▸ hxS
      · exact hS y x (by omega) hxS
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  exact hgen _ hdown

lemma lt_colLen_iff_lt_durfee {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    i < colLen p i ↔ i < durfee p := by
  constructor
  · intro hi
    have hin : i < n := by
      by_contra hge
      have := colLen_eq_zero p (Nat.le_of_not_lt hge)
      omega
    have hmem : i ∈ (Finset.range n).filter (fun j => j < colLen p j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hi⟩
    rw [durfee_filter_eq_range] at hmem
    exact Finset.mem_range.mp hmem
  · intro hi
    have hmem : i ∈ Finset.range (durfee p) := Finset.mem_range.mpr hi
    rw [← durfee_filter_eq_range] at hmem
    exact (Finset.mem_filter.mp hmem).2

lemma durfee_le {n : ℕ} (p : Nat.Partition n) : durfee p ≤ n := by
  unfold durfee
  calc ((Finset.range n).filter _).card ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

/-- The list of principal diagonal hook lengths of `p`. -/
def diagList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  (List.range (durfee p)).map (fun i => 2 * (colLen p i - i) - 1)

lemma colLen_eq_colFromDiag_of_sc {n : ℕ} {p : Nat.Partition n} (hsc : IsSelfConjugate p) (i : ℕ) :
    colLen p i = colFromDiag (diagList p) i := by
  unfold colFromDiag diagList
  simp only [List.length_map, List.length_range]
  by_cases hi : i < durfee p
  · simp only [hi, ↓reduceIte]
    have hget : ((List.range (durfee p)).map (fun j => 2 * (colLen p j - j) - 1)).getD i 0 =
        2 * (colLen p i - i) - 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [hget]
    have hlt : i < colLen p i := (lt_colLen_iff_lt_durfee p i).mpr hi
    omega
  · simp only [hi, ↓reduceIte]
    rw [← hsc i]
    unfold rowLen
    have hflt_eq : (Finset.range n).filter (fun j => i < colLen p j) =
        (Finset.range (durfee p)).filter (fun j => i < colLen p j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hj⟩
        refine ⟨?_, hj⟩
        by_contra hge
        have h1 : colLen p (durfee p) ≤ durfee p := by
          have := (lt_colLen_iff_lt_durfee p (durfee p)).not.mpr (lt_irrefl _)
          omega
        have h2 : colLen p j ≤ colLen p (durfee p) := colLen_anti p (Nat.le_of_not_lt hge)
        omega
      · rintro ⟨hj, hjlt⟩
        exact ⟨lt_of_lt_of_le hj (durfee_le p), hjlt⟩
    rw [hflt_eq]
    have hpred : ∀ j ∈ List.range (durfee p),
        (i < j + (((List.range (durfee p)).map (fun k => 2 * (colLen p k - k) - 1)).getD j 0 + 1) / 2) ↔
        (i < colLen p j) := by
      intro j hj
      have hjlt : j < durfee p := List.mem_range.mp hj
      have hget : ((List.range (durfee p)).map (fun k => 2 * (colLen p k - k) - 1)).getD j 0 =
          2 * (colLen p j - j) - 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjlt]
        rfl
      rw [hget]
      have hcj : j < colLen p j := (lt_colLen_iff_lt_durfee p j).mpr hjlt
      have heq : j + (2 * (colLen p j - j) - 1 + 1) / 2 = colLen p j := by omega
      rw [heq]
    have hlist_eq :
        ((List.range (durfee p)).filter
          (fun j => decide (i < j + (((List.range (durfee p)).map (fun k => 2 * (colLen p k - k) - 1)).getD j 0 + 1) / 2))) =
        (List.range (durfee p)).filter (fun j => decide (i < colLen p j)) := by
      refine List.filter_congr fun j hj => ?_
      exact decide_eq_decide.mpr (hpred j hj)
    rw [hlist_eq]
    have hcard_list : ((Finset.range (durfee p)).filter (fun j => i < colLen p j)).card =
        ((List.range (durfee p)).filter (fun j => decide (i < colLen p j))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1
      ext j
      simp
    exact hcard_list

lemma diagList_sum_of_sc {n : ℕ} {p : Nat.Partition n} (hsc : IsSelfConjugate p) :
    (diagList p).sum = n := by
  set k := durfee p
  have hk_le : k ≤ n := durfee_le p
  have hsum_split : ∑ i ∈ Finset.range n, colLen p i =
      (∑ i ∈ Finset.range k, colLen p i) + (∑ i ∈ Finset.Ico k n, colLen p i) := by
    rw [← Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb => by
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega)]
    congr 1; ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have htail : ∑ i ∈ Finset.Ico k n, colLen p i = ∑ j ∈ Finset.range k, (colLen p j - k) := by
    have hrew : ∀ i ∈ Finset.Ico k n,
        colLen p i = ∑ j ∈ Finset.range k, (if i < colLen p j then 1 else 0) := by
      intro i hi
      have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
      rw [← hsc i]
      unfold rowLen
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hjlt⟩
        refine ⟨?_, hjlt⟩
        by_contra hge
        have h1 : colLen p k ≤ k := by
          have := (lt_colLen_iff_lt_durfee p k).not.mpr (lt_irrefl _)
          omega
        have h2 : colLen p j ≤ colLen p k := colLen_anti p (Nat.le_of_not_lt hge)
        omega
      · rintro ⟨hj, hjlt⟩
        exact ⟨lt_of_lt_of_le hj hk_le, hjlt⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hcj_ge : k ≤ colLen p j := by
      have hkpos : 0 < k := by omega
      have hkm1 : k - 1 < colLen p (k - 1) := (lt_colLen_iff_lt_durfee p (k - 1)).mpr (by omega)
      have hanti : colLen p (k - 1) ≤ colLen p j := colLen_anti p (by omega)
      omega
    have hcj_le : colLen p j ≤ n := by
      by_contra hgt
      have := colLen_eq_zero p (show n ≤ n from le_rfl)
      have h1 := colLen_anti p (show j ≤ n by omega)
      -- actually colLen p j ≤ p.parts.card ≤ n
      have hbound : colLen p j ≤ n := by
        have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (colLen p x))
          (Finset.mem_range.mpr (lt_of_lt_of_le hjk hk_le))
        rw [sum_colLen p] at hle
        exact hle
      omega
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hflt : (Finset.Ico k n).filter (fun i => i < colLen p j) = Finset.Ico k (colLen p j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hflt, Nat.card_Ico]
  have hsum_odd : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 * j + 1) = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_add, Nat.add_mul]
      omega
  have hlist_range_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  have hdiag_sum : (diagList p).sum = ∑ j ∈ Finset.range k, (2 * (colLen p j - j) - 1) := by
    unfold diagList
    exact hlist_range_sum k (fun i => 2 * (colLen p i - i) - 1)
  have hfin_eq : ∑ j ∈ Finset.range k, (2 * (colLen p j - j) - 1) + ∑ j ∈ Finset.range k, (2 * j + 1) =
      ∑ j ∈ Finset.range k, (2 * colLen p j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcj : j < colLen p j := (lt_colLen_iff_lt_durfee p j).mpr (Finset.mem_range.mp hj)
    omega
  have hcol_eq : (∑ j ∈ Finset.range k, colLen p j) + (∑ j ∈ Finset.range k, (colLen p j - k)) +
      k * k = ∑ j ∈ Finset.range k, (2 * colLen p j) := by
    have hkk : k * k = ∑ _ ∈ Finset.range k, k := by simp
    rw [hkk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hkm1 : k - 1 < colLen p (k - 1) := (lt_colLen_iff_lt_durfee p (k - 1)).mpr (by omega)
    have hanti : colLen p (k - 1) ≤ colLen p j := colLen_anti p (by omega)
    omega
  have htotal := sum_colLen p
  rw [hdiag_sum]
  have hodd := hsum_odd k
  omega

lemma diagList_mem_oddStrict40 {p : Nat.Partition 40} (hsc : IsSelfConjugate p) :
    diagList p ∈ oddStrictAux 20 40 := by
  apply oddStrictAux_complete 20 40 (diagList p) (diagList_sum_of_sc hsc)
  · unfold diagList
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_range] at ha hb
    simp only [List.getElem_map, List.getElem_range]
    have ha_lt : a < colLen p a := (lt_colLen_iff_lt_durfee p a).mpr ha
    have hb_lt : b < colLen p b := (lt_colLen_iff_lt_durfee p b).mpr hb
    have hanti : colLen p b ≤ colLen p a := colLen_anti p hab.le
    omega
  · intro x hx
    have hle_sum : x ≤ (diagList p).sum := List.le_sum_of_mem hx
    rw [diagList_sum_of_sc hsc] at hle_sum
    unfold diagList at hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hilt : i < colLen p i := (lt_colLen_iff_lt_durfee p i).mpr (List.mem_range.mp hi)
    omega

lemma isCore_iff_isCoreTable {p : Nat.Partition 40} (hsc : IsSelfConjugate p) (s : ℕ) :
    IsCore s p ↔ isCoreTable (colsTable 40 (diagList p)) s = true := by
  have hcol : ∀ i < 40, (colsTable 40 (diagList p)).getD i 0 = colLen p i := by
    intro i hi
    unfold colsTable
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact (colLen_eq_colFromDiag_of_sc hsc i).symm
  have hlen : (colsTable 40 (diagList p)).length = 40 := by simp [colsTable]
  unfold IsCore isCoreTable
  rw [hlen, List.all_eq_true]
  constructor
  · intro hcore i hi
    have hi40 : i < 40 := List.mem_range.mp hi
    rw [hcol i hi40, List.all_eq_true]
    intro j hj
    have hjlt : j < colLen p i := List.mem_range.mp hj
    have hj40 : j < 40 := by
      by_contra hge
      have h0 := colLen_eq_zero p (Nat.le_of_not_lt hge)
      have hsc_j : rowLen p j = colLen p j := hsc j
      have : colLen p i ≤ 40 := by
        have := Finset.single_le_sum (fun x _ => Nat.zero_le (colLen p x)) (Finset.mem_range.mpr hi40)
        rw [sum_colLen p] at this; exact this
      omega
    rw [hcol j hj40]
    have hndiv := hcore i j (by rw [hsc i]; exact hjlt)
    unfold hookLength at hndiv
    rw [hsc i] at hndiv
    simp only [decide_eq_true_eq]
    intro hmod
    exact hndiv (Nat.dvd_of_mod_eq_zero hmod)
  · intro hall i j hj
    have hi40 : i < 40 := by
      by_contra hge
      have := rowLen_eq_zero p (Nat.le_of_not_lt hge)
      omega
    have hjlt : j < colLen p i := by rwa [hsc i] at hj
    have hj40 : j < 40 := by
      have : colLen p i ≤ 40 := by
        have := Finset.single_le_sum (fun x _ => Nat.zero_le (colLen p x)) (Finset.mem_range.mpr hi40)
        rw [sum_colLen p] at this; exact this
      omega
    have h1 := hall i (List.mem_range.mpr hi40)
    rw [hcol i hi40, List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.mpr hjlt)
    rw [hcol j hj40] at h2
    simp only [decide_eq_true_eq] at h2
    unfold hookLength
    rw [hsc i]
    intro hdvd
    exact h2 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Construct the self-conjugate partition of `40` from any validated diagonal hook list `L`. -/
lemma exists_part_of_validDiag {L : List ℕ} (hv : validDiag 40 L = true) :
    ∃ p : Nat.Partition 40, IsSelfConjugate p ∧ diagList p = L := by
  unfold validDiag at hv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hsum, hcol_check⟩, hrow_check⟩, hdiag_check⟩ := hv
  set c := colsTable 40 L
  set rows := c.filter (fun r => decide (0 < r))
  have hpos : ∀ r ∈ (rows : Multiset ℕ), 0 < r := by
    intro r hr
    rw [Multiset.mem_coe, List.mem_filter] at hr
    exact of_decide_eq_true hr.2
  have hpart_sum : (rows : Multiset ℕ).sum = 40 := by
    rw [Multiset.sum_coe]; exact hsum
  let p : Nat.Partition 40 := ⟨(rows : Multiset ℕ), fun hr => hpos _ hr, hpart_sum⟩
  have hcol_p : ∀ i < 40, colLen p i = c.getD i 0 := by
    intro i hi
    have hc := hcol_check i (List.mem_range.mpr hi)
    rw [← hc]
    unfold colLen
    change ((rows : Multiset ℕ).filter (fun r => i < r)).card =
      (rows.filter (fun r => decide (i < r))).length
    rw [Multiset.filter_coe, Multiset.coe_card]
  have hsc_p : IsSelfConjugate p := by
    intro i
    by_cases hi : i < 40
    · rw [hcol_p i hi]
      have hr := hrow_check i (List.mem_range.mpr hi)
      rw [← hr]
      unfold rowLen
      have hcard : ((Finset.range 40).filter (fun j => i < colLen p j)).card =
          ((List.range 40).filter (fun j => decide (i < c.getD j 0))).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨hj, hjlt⟩; exact ⟨hj, hcol_p j hj ▸ hjlt⟩
        · rintro ⟨hj, hjlt⟩; exact ⟨hj, (hcol_p j hj).symm ▸ hjlt⟩
      exact hcard
    · rw [rowLen_eq_zero p (Nat.le_of_not_lt hi), colLen_eq_zero p (Nat.le_of_not_lt hi)]
  have hdurfee_p : durfee p = ((List.range 40).filter (fun i => decide (i < c.getD i 0))).length := by
    unfold durfee
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hilt⟩; exact ⟨hi, hcol_p i hi ▸ hilt⟩
    · rintro ⟨hi, hilt⟩; exact ⟨hi, (hcol_p i hi).symm ▸ hilt⟩
  have hdiag_p : diagList p = L := by
    unfold diagList
    rw [hdurfee_p, ← hdiag_check]
    refine List.map_congr_left fun i hi => ?_
    have hilt : i < ((List.range 40).filter (fun j => decide (j < c.getD j 0))).length :=
      List.mem_range.mp hi
    have hi40 : i < 40 := by
      have hle : ((List.range 40).filter (fun j => decide (j < c.getD j 0))).length ≤ 40 := by
        calc _ ≤ (List.range 40).length := List.length_filter_le ..
          _ = 40 := List.length_range
      omega
    rw [hcol_p i hi40]
  exact ⟨p, hsc_p, hdiag_p⟩

/-- Exact cardinality bridge: `sc s 40` equals the number of `s`-core lists in `oddStrictAux 20 40`. -/
lemma sc_40_eq (s : ℕ) :
    sc s 40 = ((oddStrictAux 20 40).filter (fun L => isCoreTable (colsTable 40 L) s)).length := by
  unfold sc
  have hnd : ((oddStrictAux 20 40).filter (fun L => isCoreTable (colsTable 40 L) s)).Nodup :=
    oddStrict40_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun p _ => diagList p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨diagList_mem_oddStrict40 hp.1, (isCore_iff_isCoreTable hp.1 s).mp hp.2⟩
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    apply partition_eq_of_colLen_eq
    intro j
    rw [colLen_eq_colFromDiag_of_sc hp.1 j, colLen_eq_colFromDiag_of_sc hq.1 j, heq]
  · intro L hL
    rw [List.mem_toFinset, List.mem_filter] at hL
    have hv : validDiag 40 L = true := List.all_eq_true.mp oddStrict40_valid L hL.1
    obtain ⟨p, hsc_p, hdiag_p⟩ := exists_part_of_validDiag hv
    refine ⟨p, ?_, hdiag_p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hsc_p, (isCore_iff_isCoreTable hsc_p s).mpr ?_⟩
    rw [hdiag_p]
    exact hL.2

theorem sc_10_40 : sc 10 40 = 16 := by
  rw [sc_40_eq 10, oddStrict40_core10]

theorem sc_12_40 : sc 12 40 = 16 := by
  rw [sc_40_eq 12, oddStrict40_core12]

theorem hanusa_nath_refutation : ¬ Goal := by
  intro hGoal
  have hlt := hGoal.1 40 5 (by omega) (by omega) (by omega)
  change sc 10 40 < sc 12 40 at hlt
  rw [sc_10_40, sc_12_40] at hlt
  omega

end SelfConjugateCoreCounterexample

theorem BR.disproof :
    ¬ Boundless.Problems.Curated.SelfConjugateCoreMonotonicity.Goal :=
  SelfConjugateCoreCounterexample.hanusa_nath_refutation

theorem BR.solution :
    ¬ Boundless.Problems.Curated.SelfConjugateCoreMonotonicity.Goal :=
  SelfConjugateCoreCounterexample.hanusa_nath_refutation

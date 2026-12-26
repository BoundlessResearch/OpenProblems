import Boundless.Problems.Curated.CombinatorialContractsMonotoneRewards
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
An exponential family with common costs. Number the sets by their bit masks i.
Baseline reward R i = 16^i - 1, cost R i - i. Thus the agent compares the
lines i - (1 - a) * R i. A small bump in just one reward produces a large
profit improvement in a narrow window. Disjoint windows make the baseline
transcript useful for an adaptive lower bound, even with exact real queries.
-/

open Boundless.Problems.Curated.CombinatorialContractsMonotoneRewards Finset

namespace ContractWindows
noncomputable section
variable {n : ℕ}

private def bits (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ i.val

private lemma bits_onto (n i : ℕ) (hi : i < 2 ^ n) : ∃ S : Finset (Fin n), bits S = i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨∅, by simp [bits, show i = 0 by omega]⟩
  | succ n ih =>
    have lift (S : Finset (Fin n)) : bits (S.map Fin.castSuccEmb) = bits S := by
      unfold bits
      rw [sum_map]
      rfl
    by_cases hi' : i < 2 ^ n
    · obtain ⟨S, hS⟩ := ih _ hi'
      exact ⟨_, (lift S).trans hS⟩
    rw [pow_succ] at hi
    obtain ⟨S, hS⟩ := ih (i - 2 ^ n) (by omega)
    have hn : Fin.last n ∉ S.map Fin.castSuccEmb := by
      intro h
      obtain ⟨j, _, h⟩ := mem_map.mp h
      have he : j.val = n := congrArg Fin.val h
      exact j.isLt.ne he
    refine ⟨insert (Fin.last n) (S.map Fin.castSuccEmb), ?_⟩
    unfold bits
    rw [sum_insert hn]
    change 2 ^ n + bits (S.map Fin.castSuccEmb) = i
    rw [lift, hS]
    omega

private def idx (S : Finset (Fin n)) := min (bits S) (2 ^ n - 1)

private lemma realize {i : ℕ} (hi : i < 2 ^ n) : ∃ S : Finset (Fin n), idx S = i := by
  obtain ⟨S, hS⟩ := bits_onto n i hi
  exact ⟨S, by rw [idx, hS, min_eq_left (by omega)]⟩

private def R (i : ℕ) : ℝ := 16 ^ i - 1

private lemma R_zero : R 0 = 0 := by simp [R]

private lemma step (i : ℕ) : R (i + 1) = 16 * R i + 15 := by
  unfold R
  rw [pow_succ]
  ring

private lemma enough (i : ℕ) : (i : ℝ) ≤ R i := by
  induction i with
  | zero => simp [R_zero]
  | succ i ih =>
    rw [step, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma R_pos (i : ℕ) : 0 ≤ R i := (Nat.cast_nonneg _).trans (enough i)

private lemma growth {i j : ℕ} (h : i ≤ j) : R i ≤ R j := by
  exact sub_le_sub (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) h) le_rfl

private lemma gap {i j : ℕ} (h : i < j) : 16 * R i + 15 ≤ R j := by
  rw [← step]
  exact growth h

-- Zero is reserved for the unmodified instance. Every instance has exactly the same costs.
private def bonus (h i : ℕ) : ℝ := if i = h ∧ h ≠ 0 then 6 else 0

private def model (n h : ℕ) : Instance n where
  r S := R (idx S) + bonus h (idx S)
  c S := R (idx S) - idx S
  r_empty := by simp [idx, bits, R_zero, bonus]; exact Eq.symm
  c_empty := by simp [idx, bits, R_zero]
  r_nonneg S := add_nonneg (R_pos _) (by unfold bonus; split <;> norm_num)
  c_nonneg S := sub_nonneg.mpr (enough _)
  r_mono S T sub := by
    have le : idx S ≤ idx T := min_le_min (sum_le_sum_of_subset sub) le_rfl
    rcases le.eq_or_lt with he | hl
    · rw [he]
    · have a := gap hl
      have b := R_pos (idx S)
      unfold bonus
      split <;> split <;> linarith

private lemma base_r (S : Finset (Fin n)) : (model n 0).r S = R (idx S) := by
  simp [model, bonus]

private lemma same_r {h : ℕ} {S : Finset (Fin n)} (hs : idx S ≠ h) :
    (model n h).r S = (model n 0).r S := by simp [model, bonus, hs]

private lemma line (h : ℕ) (a : ℝ) (S : Finset (Fin n)) :
    a * (model n h).r S - (model n h).c S =
    (idx S : ℝ) - (1 - a) * R (idx S) + a * bonus h (idx S) := by
  change a * (R (idx S) + bonus h (idx S)) - (R (idx S) - ↑(idx S)) = _
  ring

private lemma base_line (a : ℝ) (S : Finset (Fin n)) :
    a * (model n 0).r S - (model n 0).c S = (idx S : ℝ) - (1 - a) * R (idx S) := by
  simp [line, bonus]

private lemma best_exists (I : Instance n) (a : ℝ) : ∃ S, IsBestResponse I a S := by
  classical
  let f := fun S => a * I.r S - I.c S
  obtain ⟨U, _, hm⟩ := univ.exists_max_image f univ_nonempty
  let L := univ.filter (fun S => f S = f U)
  obtain ⟨V, hv, ht⟩ := L.exists_max_image I.r ⟨U, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have e : f V = f U := (mem_filter.mp hv).2
  exact ⟨V, fun T => (hm T (mem_univ _)).trans_eq e.symm,
    fun T h => ht T (mem_filter.mpr ⟨mem_univ _, h.trans e⟩)⟩

private def best (I : Instance n) (a : ℝ) := (best_exists I a).choose
private lemma best_ok (I : Instance n) (a : ℝ) : IsBestResponse I a (best I a) :=
  (best_exists I a).choose_spec

private lemma baseline {a : ℝ} (ha : a ≤ 1) (S : Finset (Fin n))
    (hb : IsBestResponse (model n 0) a S) : profit (model n 0) a S < 2 := by
  rw [profit, base_r]
  cases hi : idx S with
  | zero => simp [R_zero]
  | succ i =>
    have hlt : i < 2 ^ n := by have := min_le_right (bits S) (2 ^ n - 1); unfold idx at hi; omega
    obtain ⟨T, ht⟩ := realize hlt
    have e := hb.1 T
    rw [base_line, base_line, ht, hi, Nat.cast_succ] at e
    linarith [mul_le_mul_of_nonneg_left (gap (Nat.lt_succ_self i)) (sub_nonneg.mpr ha)]

-- Locations of the hidden bonuses are separated by eight ranks.
private def loc (j : ℕ) := 8 * (j + 1)
private def Window (j : ℕ) (a : ℝ) : Prop :=
  a ≤ 1 ∧ (1 - a) * R (loc j) ≤ 9 ∧ 1 ≤ (1 - a) * R (loc j + 7)

private lemma separated {i j : ℕ} {a : ℝ} (hi : Window i a) (hj : Window j a) : j ≤ i := by
  by_contra! h
  have lt : loc i + 7 < loc j := by unfold loc; omega
  have cmp := mul_le_mul_of_nonneg_left (gap lt) (sub_nonneg.mpr hi.1)
  linarith [hi.2.2, hj.2.1, hi.1]

-- Even matching the baseline's best utility with a bumped line forces the window.
private lemma visible {a : ℝ} (ha : a ≤ 1) {S : Finset (Fin n)}
    (hb : IsBestResponse (model n 0) a S) {j : ℕ} (hj : loc j + 7 < 2 ^ n)
    (e : (idx S : ℝ) - (1 - a) * R (idx S) ≤
      (loc j : ℝ) - (1 - a) * R (loc j) + a * 6) : Window j a := by
  have hpos : 0 < loc j := by unfold loc; omega
  obtain ⟨U, hu⟩ := realize (n := n) (i := loc j - 1) (by omega)
  obtain ⟨V, hv⟩ := realize hj
  have u := hb.1 U
  have v := hb.1 V
  rw [base_line, base_line, hu, Nat.cast_sub (by omega), Nat.cast_one] at u
  rw [base_line, base_line, hv, Nat.cast_add, Nat.cast_ofNat] at v
  have ht := sub_nonneg.mpr ha
  have c := mul_le_mul_of_nonneg_left (gap (show loc j - 1 < loc j by omega)) ht
  exact ⟨ha, by linarith, by linarith [mul_nonneg ht (R_pos (loc j))]⟩

private def usual (n : ℕ) (a : ℝ) : Finset (Fin n) :=
  if 0 ≤ a ∧ a ≤ 1 then best (model n 0) a else ∅

private lemma usual_ok {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    IsBestResponse (model n 0) a (usual n a) := by
  rw [usual, ite_eq_left ⟨ha, ha'⟩]
  exact best_ok _ _

open Classical in
private def oracle (n j : ℕ) (a : ℝ) : Finset (Fin n) :=
  if Window j a then best (model n (loc j)) a else usual n a

private lemma usual_safe {j : ℕ} (hj : loc j + 7 < 2 ^ n) {a : ℝ} (hw : ¬ Window j a) :
    idx (usual n a) ≠ loc j := by
  intro h
  by_cases ha : 0 ≤ a ∧ a ≤ 1
  · apply hw
    apply visible ha.2 (usual_ok ha.1 ha.2) hj
    rw [h]
    linarith [ha.1]
  · rw [usual, ite_eq_right ha] at h
    simp [idx, bits, loc] at h

private lemma oracle_ok {j : ℕ} (hj : loc j + 7 < 2 ^ n) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    IsBestResponse (model n (loc j)) a (oracle n j a) := by
  classical
  by_cases hw : Window j a
  · rw [oracle, ite_eq_left hw]
    exact best_ok _ _
  rw [oracle, ite_eq_right hw]
  have bh := usual_ok (n := n) ha ha'
  have rs := same_r (usual_safe hj hw)
  have strict (T : Finset (Fin n)) (h : idx T = loc j) :
      a * (model n (loc j)).r T - (model n (loc j)).c T <
      a * (model n (loc j)).r (usual n a) - (model n (loc j)).c (usual n a) := by
    rw [rs, show (model n (loc j)).c = (model n 0).c from rfl, base_line]
    have useT := line (loc j) a T
    rw [show (model n (loc j)).c = (model n 0).c from rfl, h,
      show bonus (loc j) (loc j) = 6 by simp [bonus, loc]] at useT
    rw [useT]
    exact lt_of_not_ge fun he => hw (visible ha' bh hj he)
  constructor
  · intro T
    by_cases h : idx T = loc j
    · exact (strict T h).le
    rw [rs, same_r h]
    exact bh.1 T
  · intro T ht
    have h : idx T ≠ loc j := fun h => (strict T h).ne ht
    rw [rs, same_r h] at ht ⊢
    exact bh.2 T ht

-- At the test contract, every unmodified line is at most the hidden rank.
private lemma ordinary_bound {h : ℕ} {t : ℝ} (ht : 0 ≤ t) (he : t * R h = 4) (i : ℕ) :
    (i : ℝ) - t * R i ≤ h := by
  rcases le_total i h with hi | hi
  · linarith [Nat.cast_le (α := ℝ) |>.mpr hi, mul_nonneg ht (R_pos i)]
  have b : 4 ≤ t * R i := he ▸ mul_le_mul_of_nonneg_left (growth hi) ht
  induction i, hi using Nat.le_induction with
  | base => linarith
  | succ i hi ih =>
    have ha := mul_le_mul_of_nonneg_left (gap (Nat.lt_succ_self i)) ht
    have hb := mul_le_mul_of_nonneg_left (growth hi) ht
    rw [Nat.cast_succ]
    linarith [ih (by linarith)]

private lemma peak {j : ℕ} (hj : loc j + 7 < 2 ^ n) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 4 < profit (model n (loc j)) a (oracle n j a) := by
  let h := loc j
  have hp : 0 < h := by unfold h loc; omega
  have hm : 15 ≤ R h := by simpa [R_zero] using gap hp
  have hr : 0 < R h := by linarith
  let t := 4 / R h
  have ht : 0 < t := div_pos (by norm_num) hr
  have he : t * R h = 4 := div_mul_cancel₀ _ hr.ne'
  have hu : t < 1 / 3 := (div_lt_iff₀ hr).mpr (by linarith)
  let a := 1 - t
  have ha : 0 ≤ a := by unfold a; linarith
  have ha' : a ≤ 1 := by unfold a; linarith
  have e : 1 - a = t := sub_sub_cancel _ _
  let S := oracle n j a
  obtain ⟨U, hu'⟩ := realize (n := n) (i := h) (by unfold h; omega)
  have hh : bonus h h = 6 := by simp [bonus, hp.ne']
  have hS : idx S = h := by
    by_contra hs
    have f := (oracle_ok hj a ha ha').1 U
    change a * (model n h).r U - (model n h).c U ≤ a * (model n h).r S - (model n h).c S at f
    rw [line, line, hu', hh, e, he, show bonus h (idx S) = 0 by simp [bonus, hs]] at f
    have ha2 : 2 / 3 < a := by unfold a; linarith
    linarith [ordinary_bound ht.le he (idx S)]
  refine ⟨a, ha, ha', ?_⟩
  change 4 < (1 - a) * (R (idx S) + bonus h (idx S))
  rw [e, hS, hh, mul_add, he]
  linarith

private lemma exception (a : ℝ) : ∃ k : ℕ, ∀ j, j ≠ k → ¬ Window j a := by
  by_cases h : ∃ i, Window i a
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hji hj => hji (le_antisymm (separated hi hj) (separated hj hi))⟩
  exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩

-- One exceptional index per node on the baseline branch, including the output.
private lemma transcript {d : ℕ} (A : QueryTree n d) :
    ∃ B : Finset ℕ, B.card ≤ d + 1 ∧ ∀ j, j ∉ B → loc j + 7 < 2 ^ n →
      A.run (model n (loc j)) (oracle n j) = A.run (model n 0) (usual n) ∧
      ¬ Window j (A.run (model n 0) (usual n)) := by
  classical
  induction A with
  | output a =>
    obtain ⟨k, hk⟩ := exception a
    refine ⟨{k}, by simp, fun j hj _ => ?_⟩
    rw [QueryTree.run, QueryTree.run]
    exact ⟨rfl, hk j (by simpa using hj)⟩
  | @queryVal d S next ih =>
    obtain ⟨B, hb, good⟩ := ih ((model n 0).r S)
    let k := idx S / 8 - 1
    refine ⟨insert k B, (card_insert_le _ _).trans (Nat.succ_le_succ hb), ?_⟩
    intro j hj hsize
    have ne : j ≠ k := fun h => hj (mem_insert.mpr (.inl h))
    have h : idx S ≠ loc j := by unfold k at ne; unfold loc; omega
    rw [QueryTree.run, QueryTree.run, same_r h]
    exact good j (fun hj' => hj (mem_insert_of_mem hj')) hsize
  | @queryBR d a next ih =>
    obtain ⟨B, hb, good⟩ := ih (usual n a) ((model n 0).r (usual n a))
    obtain ⟨k, hk⟩ := exception a
    refine ⟨insert k B, (card_insert_le _ _).trans (Nat.succ_le_succ hb), ?_⟩
    intro j hj hsize
    have hw := hk j (fun h => hj (mem_insert.mpr (.inl h)))
    have eq : oracle n j a = usual n a := by rw [oracle, ite_eq_right hw]
    rw [QueryTree.run, QueryTree.run, eq, same_r (usual_safe hsize hw)]
    exact good j (fun hj' => hj (mem_insert_of_mem hj')) hsize

-- An elementary exponential-versus-polynomial estimate, with room for two extra windows.
private lemma room (c k l : ℕ) : ∃ n : ℕ, 1 ≤ n ∧
    8 * (c * (n + 1) ^ k * (2 + 1) ^ l + 2) + 7 < 2 ^ n := by
  let p := 8 * (c * 3 ^ l + 2) + 7
  let t := 2 * k + p + 2
  let n := 2 ^ (t + t) - 1
  have ht : 0 < t := by unfold t; omega
  have hsq : p + (t + t) * k < 2 ^ (t + t) := by
    have he : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    rw [pow_add]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul he he)
    have : 2 * k + p + 2 = t := rfl
    nlinarith
  have hn : n + 1 = 2 ^ (t + t) := Nat.sub_add_cancel (by omega)
  have h2 : p + (t + t) * k ≤ n := by omega
  have hu : 1 ≤ (2 ^ (t + t)) ^ k := Nat.one_le_pow k _ (by omega)
  refine ⟨n, by omega, ?_⟩
  rw [hn]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
  rw [Nat.pow_add 2 p, Nat.pow_mul 2 (t + t) k]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right (show p < 2 ^ p from Nat.lt_two_pow_self) hu)
  unfold p
  change 8 * (c * (2 ^ (t + t)) ^ k * 3 ^ l + 2) + 7 ≤ _
  nlinarith

end
end ContractWindows

open ContractWindows

theorem BR.solution : ¬ (Boundless.Problems.Curated.CombinatorialContractsMonotoneRewards.Goal) := by
  classical
  rintro ⟨c, k, l, hyp⟩
  obtain ⟨n, hn, size⟩ := room c k l
  obtain ⟨A, guarantee⟩ := hyp n 2 hn (by decide)
  obtain ⟨B, hb, good⟩ := transcript A
  let d := c * (n + 1) ^ k * (2 + 1) ^ l
  have hc : B.card < (range (d + 2)).card := by rw [card_range]; unfold d; omega
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card hc
  have hsize : loc j + 7 < 2 ^ n := by
    have hjd := mem_range.mp hj
    unfold d at hjd
    unfold loc
    omega
  obtain ⟨same, hw⟩ := good j hj' hsize
  obtain ⟨z, o, approx⟩ := guarantee (model n (loc j)) (oracle n j) (oracle_ok hsize)
  rw [same] at z o approx
  obtain ⟨a, ha, ha', hi⟩ := peak hsize
  have h := approx a ha ha'
  have low := baseline (n := n) o _ (usual_ok z o)
  have eq : oracle n j (A.run (model n 0) (usual n)) = usual n (A.run (model n 0) (usual n)) := by
    rw [oracle, ite_eq_right hw]
  rw [eq] at h
  unfold profit at low h hi
  rw [same_r (usual_safe hsize hw)] at h
  norm_num at h
  linarith only [h, hi, low]

import Boundless.Problems.Curated.DNARetrievalHyperbolicBound
import Mathlib

/-!
Counterexample to Bar-Lev's universal hyperbolic bound (CS-F-INFO-0067).

Field `ZMod 11`, `k = 3`, `s₁ = 1`, `s₂ = 2`, `n = 18`.  Columns `0, …, 7` are `e₁`, and
columns `8, …, 17` are `(1, x, x²)` for `x = 1, …, 10`.  Any three distinct Vandermonde columns
span `F³`, and `e₁` together with any two of them spans `F³`.  Hence file 1 is recovered by every
set of columns except the subsets of the Vandermonde block of size at most two, and file 2 is
recovered by every set of size at least three containing two Vandermonde columns.  Counting these
sets gives `E₁ ≤ 261/136` and `E₂ ≤ 2809/680` (both are in fact equalities), so
`1/E₁ + 2/E₂ ≥ 736984/733149 > 1`.
-/

open Boundless.Problems.Curated.DNARetrievalHyperbolicBound

namespace CSFINFO0067


/-- Vandermonde column `(1, x, x²)`. -/
def vv {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, x, x ^ 2]

theorem span3 {K : Type} [Field K] (x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (m : Fin 3) : Pi.single m (1 : K) ∈ Submodule.span K ({vv x, vv y, vv z} : Set (Fin 3 → K)) := by
  have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h2 : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have h3 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have mem : ∀ a b c : K, a • vv x + b • vv y + c • vv z ∈
      Submodule.span K ({vv x, vv y, vv z} : Set (Fin 3 → K)) := by
    intro a b c
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  fin_cases m
  · convert mem (y * z / ((x - y) * (x - z))) (x * z / ((y - x) * (y - z)))
      (x * y / ((z - x) * (z - y))) using 1
    have h1' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have h2' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
    have h3' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
    funext i; fin_cases i <;> simp [vv] <;> field_simp <;> ring
  · convert mem (-(y + z) / ((x - y) * (x - z))) (-(x + z) / ((y - x) * (y - z)))
      (-(x + y) / ((z - x) * (z - y))) using 1
    have h1' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have h2' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
    have h3' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
    funext i; fin_cases i <;> simp [vv] <;> field_simp <;> ring
  · convert mem (1 / ((x - y) * (x - z))) (1 / ((y - x) * (y - z)))
      (1 / ((z - x) * (z - y))) using 1
    have h1' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have h2' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
    have h3' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
    funext i; fin_cases i <;> simp [vv] <;> field_simp <;> ring

theorem span_e0 {K : Type} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (m : Fin 3) : Pi.single m (1 : K) ∈
      Submodule.span K ({Pi.single 0 1, vv x, vv y} : Set (Fin 3 → K)) := by
  have d : x * y * (y - x) ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) (sub_ne_zero.mpr hxy.symm)
  have he : (Pi.single 0 1 : Fin 3 → K) = vv 0 := by
    funext i; fin_cases i <;> simp [vv]
  rw [he]
  have mem : ∀ a b c : K, a • vv (0 : K) + b • vv x + c • vv y ∈
      Submodule.span K ({vv 0, vv x, vv y} : Set (Fin 3 → K)) := by
    intro a b c
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  fin_cases m
  · convert mem 1 0 0 using 1
    funext i; fin_cases i <;> simp [vv]
  · convert mem ((x ^ 2 - y ^ 2) / (x * y * (y - x))) (y ^ 2 / (x * y * (y - x)))
      (-(x ^ 2) / (x * y * (y - x))) using 1
    funext i; fin_cases i <;> simp [vv] <;> field_simp <;> ring
  · convert mem ((y - x) / (x * y * (y - x))) (-y / (x * y * (y - x)))
      (x / (x * y * (y - x))) using 1
    funext i; fin_cases i <;> simp [vv] <;> field_simp <;> ring

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Evaluation point of a `B` column. -/
def xv (j : Fin 18) : ZMod 11 := (j.val : ZMod 11) - 7

/-- The counterexample generator matrix: columns `0..7` are `e₁`, columns `8..17` are
`(1, x, x²)` for `x = 1, …, 10`. -/
def G0 : Fin 3 → Fin 18 → ZMod 11 := fun i j =>
  if j.val < 8 then (if i.val = 0 then 1 else 0) else (xv j) ^ i.val

theorem xv_ne : ∀ j j' : Fin 18, 8 ≤ j.val → 8 ≤ j'.val → j ≠ j' → xv j ≠ xv j' := by
  decide

theorem xv_ne_zero : ∀ j : Fin 18, 8 ≤ j.val → xv j ≠ 0 := by
  decide

theorem colA (j : Fin 18) (h : j.val < 8) : col G0 j = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [col, G0, h]

/-- Bad sets for file 2 are few. -/
theorem bad2_card (s : ℕ) :
    ((Finset.univ : Finset (Finset (Fin 18))).filter
      (fun S => S.card = s ∧ (S.filter (fun j => 8 ≤ j.val)).card ≤ 1)).card ≤
      Nat.choose 8 s + 10 * Nat.choose 8 (s - 1) := by
  classical
  set A : Finset (Fin 18) := Finset.univ.filter (fun j => j.val < 8) with hA
  set B : Finset (Fin 18) := Finset.univ.filter (fun j => 8 ≤ j.val) with hB
  have hAc : A.card = 8 := by rw [hA]; decide
  have hBc : B.card = 10 := by rw [hB]; decide
  have hsub : (Finset.univ.filter
      (fun S : Finset (Fin 18) => S.card = s ∧ (S.filter (fun j => 8 ≤ j.val)).card ≤ 1)) ⊆
      A.powersetCard s ∪ B.biUnion (fun b => (A.powersetCard (s - 1)).image (insert b)) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hcard, hle⟩ := hS
    rw [Finset.mem_union]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · left
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hcard⟩
      intro j hj
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have := h0 hj
      simp [hA]
      omega
    · right
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hbS : b ∈ S.filter (fun j => 8 ≤ j.val) := by rw [hb]; simp
      simp only [Finset.mem_filter] at hbS
      rw [Finset.mem_biUnion]
      refine ⟨b, by simp [hB, hbS.2], ?_⟩
      rw [Finset.mem_image]
      refine ⟨S.erase b, ?_, Finset.insert_erase hbS.1⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_erase_of_mem hbS.1, hcard]⟩
      intro j hj
      have hjS := Finset.mem_of_mem_erase hj
      have hjb := Finset.ne_of_mem_erase hj
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hcon
      have : j ∈ S.filter (fun j => 8 ≤ j.val) := by
        simp only [Finset.mem_filter]; exact ⟨hjS, by omega⟩
      rw [hb] at this
      exact hjb (Finset.mem_singleton.mp this)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (A.powersetCard s).card + (B.biUnion (fun b => (A.powersetCard (s - 1)).image (insert b))).card :=
        Finset.card_union_le _ _
    _ ≤ Nat.choose 8 s + 10 * Nat.choose 8 (s - 1) := by
        gcongr
        · rw [Finset.card_powersetCard, hAc]
        · calc _ ≤ ∑ b ∈ B, ((A.powersetCard (s - 1)).image (insert b)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ b ∈ B, Nat.choose 8 (s - 1) := by
                gcongr with b hb
                calc _ ≤ (A.powersetCard (s - 1)).card := Finset.card_image_le
                  _ = _ := by rw [Finset.card_powersetCard, hAc]
            _ = 10 * Nat.choose 8 (s - 1) := by rw [Finset.sum_const, hBc, smul_eq_mul]

theorem bad1_card (s : ℕ) :
    ((Finset.univ : Finset (Finset (Fin 18))).filter
      (fun S => S.card = s ∧ ∀ j ∈ S, 8 ≤ j.val)).card ≤ Nat.choose 10 s := by
  classical
  set B : Finset (Fin 18) := Finset.univ.filter (fun j => 8 ≤ j.val) with hB
  have hBc : B.card = 10 := by rw [hB]; decide
  calc _ ≤ (B.powersetCard s).card := by
        apply Finset.card_le_card
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.mem_powersetCard]
        exact ⟨fun j hj => by simp [hB, hS.2 j hj], hS.1⟩
    _ = _ := by rw [Finset.card_powersetCard, hBc]


theorem colB (j : Fin 18) (h : 8 ≤ j.val) : col G0 j = vv (xv j) := by
  have h' : ¬ j.val < 8 := by omega
  funext i
  fin_cases i <;> simp [col, G0, vv, h']

theorem rec_of_sub {S T : Finset (Fin 18)} (hT : T ⊆ S)
    (h : ∀ m : Fin 3, Pi.single m (1 : ZMod 11) ∈ Submodule.span (ZMod 11) (col G0 '' (T : Set (Fin 18))))
    (I : Finset (Fin 3)) : Recovers G0 S I := by
  intro i _
  exact Submodule.span_mono (Set.image_mono (by exact_mod_cast hT)) (h i)

theorem rec3 {S : Finset (Fin 18)} {a b c : Fin 18} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha8 : 8 ≤ a.val) (hb8 : 8 ≤ b.val) (hc8 : 8 ≤ c.val)
    (I : Finset (Fin 3)) : Recovers G0 S I := by
  classical
  refine rec_of_sub (T := {a, b, c}) ?_ ?_ I
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  · intro m
    have e : col G0 '' ((({a, b, c} : Finset (Fin 18))) : Set (Fin 18)) = {vv (xv a), vv (xv b), vv (xv c)} := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        colB a ha8, colB b hb8, colB c hc8]
    rw [e]
    exact span3 _ _ _ (xv_ne a b ha8 hb8 hab) (xv_ne a c ha8 hc8 hac) (xv_ne b c hb8 hc8 hbc) m

theorem rec2A {S : Finset (Fin 18)} {j a b : Fin 18} (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hj8 : j.val < 8) (hab : a ≠ b) (ha8 : 8 ≤ a.val) (hb8 : 8 ≤ b.val)
    (I : Finset (Fin 3)) : Recovers G0 S I := by
  classical
  refine rec_of_sub (T := {j, a, b}) ?_ ?_ I
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro m
    have e : col G0 '' ((({j, a, b} : Finset (Fin 18))) : Set (Fin 18)) =
        {Pi.single 0 1, vv (xv a), vv (xv b)} := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        colA j hj8, colB a ha8, colB b hb8]
    rw [e]
    exact span_e0 _ _ (xv_ne_zero a ha8) (xv_ne_zero b hb8) (xv_ne a b ha8 hb8 hab) m

/-- File 1 (`e₁`) is recovered by every set except small subsets of the `B` columns. -/
theorem rec1 (S : Finset (Fin 18)) (h : ¬ (S.card ≤ 2 ∧ ∀ j ∈ S, 8 ≤ j.val)) :
    Recovers G0 S (Finset.univ.filter fun i : Fin 3 => i.val < 1) := by
  classical
  by_cases hA : ∃ j ∈ S, j.val < 8
  · obtain ⟨j, hj, hj8⟩ := hA
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : i = 0 := Fin.ext (by simp; omega)
    subst this
    rw [← colA j hj8]
    exact Submodule.subset_span ⟨j, by simpa using hj, rfl⟩
  · have hA : ∀ j ∈ S, 8 ≤ j.val := fun j hj => by
      by_contra hc
      exact hA ⟨j, hj, by omega⟩
    have h3 : 2 < S.card := by
      by_contra hc
      exact h ⟨by omega, hA⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
    exact rec3 ha hb hc hab hac hbc (hA a ha) (hA b hb) (hA c hc) _

/-- File 2 is recovered by every set of size at least 3 with at least two `B` columns. -/
theorem rec2 (S : Finset (Fin 18)) (h3 : 3 ≤ S.card)
    (hB : 2 ≤ (S.filter (fun j => 8 ≤ j.val)).card) (I : Finset (Fin 3)) : Recovers G0 S I := by
  classical
  by_cases hB3 : 2 < (S.filter (fun j => 8 ≤ j.val)).card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hB3
    simp only [Finset.mem_filter] at ha hb hc
    exact rec3 ha.1 hb.1 hc.1 hab hac hbc ha.2 hb.2 hc.2 I
  · have hlt : (S.filter (fun j => 8 ≤ j.val)).card < S.card := by omega
    obtain ⟨j, hjS, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hj8 : j.val < 8 := by
      by_contra hc
      exact hjn (Finset.mem_filter.mpr ⟨hjS, by omega⟩)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun j => 8 ≤ j.val)).card)
    simp only [Finset.mem_filter] at ha hb
    exact rec2A hjS ha.1 hb.1 hj8 hab ha.2 hb.2 I

theorem card_sets (s : ℕ) :
    ((Finset.univ : Finset (Finset (Fin 18))).filter (fun S => S.card = s)).card = Nat.choose 18 s := by
  have e : (Finset.univ : Finset (Finset (Fin 18))).filter (fun S => S.card = s) =
      Finset.powersetCard s Finset.univ := by
    ext S
    simp
  rw [e, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem alpha_add (I : Finset (Fin 3)) (s : ℕ) (Q : Finset (Fin 18) → Prop) [DecidablePred Q]
    (hQ : ∀ S : Finset (Fin 18), S.card = s → ¬ Q S → Recovers G0 S I) :
    Nat.choose 18 s ≤ alpha G0 I s +
      ((Finset.univ : Finset (Finset (Fin 18))).filter (fun S => S.card = s ∧ Q S)).card := by
  classical
  rw [← card_sets s]
  unfold alpha
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hq : Q S
  · exact Or.inr ⟨hS, hq⟩
  · exact Or.inl ⟨hS, hQ S hS hq⟩

theorem alpha_le (I : Finset (Fin 3)) (s : ℕ) : alpha G0 I s ≤ Nat.choose 18 s := by
  classical
  rw [← card_sets s]
  unfold alpha
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact hS.1

/-- Lower bound for `α₁`. -/
def L1 (s : ℕ) : ℕ := Nat.choose 18 s - (if s ≤ 2 then Nat.choose 10 s else 0)

/-- Lower bound for `α₂`. -/
def L2 (s : ℕ) : ℕ := if s ≤ 2 then 0 else Nat.choose 18 s - Nat.choose 8 s - 10 * Nat.choose 8 (s - 1)

theorem alpha1_ge (s : ℕ) : L1 s ≤ alpha G0 (Finset.univ.filter fun i : Fin 3 => i.val < 1) s := by
  classical
  have key := alpha_add (Finset.univ.filter fun i : Fin 3 => i.val < 1) s
    (fun S => S.card ≤ 2 ∧ ∀ j ∈ S, 8 ≤ j.val) (fun S _ hq => rec1 S hq)
  have hb : ((Finset.univ : Finset (Finset (Fin 18))).filter
      (fun S => S.card = s ∧ (S.card ≤ 2 ∧ ∀ j ∈ S, 8 ≤ j.val))).card ≤
      (if s ≤ 2 then Nat.choose 10 s else 0) := by
    split_ifs with hs
    · refine le_trans (Finset.card_le_card ?_) (bad1_card s)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨hS.1, hS.2.2⟩
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hS
      omega
  unfold L1
  omega

theorem alpha2_ge (I : Finset (Fin 3)) (s : ℕ) : L2 s ≤ alpha G0 I s := by
  classical
  unfold L2
  split_ifs with hs
  · exact Nat.zero_le _
  · have key := alpha_add I s
      (fun S => (S.filter (fun j => 8 ≤ j.val)).card ≤ 1)
      (fun S hS hq => rec2 S (by omega) (by omega) I)
    have hb := bad2_card s
    omega

theorem E_le (I : Finset (Fin 3)) (L : ℕ → ℕ) (hL : ∀ s, L s ≤ alpha G0 I s) :
    expectedTime G0 I ≤ ((18 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 18, (1 : ℝ) / (j : ℝ)) -
      ∑ s ∈ Finset.Icc 1 (18 - 1), (L s : ℝ) / (Nat.choose (18 - 1) s : ℝ) := by
  unfold expectedTime
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro s _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hL s

theorem E_ge (I : Finset (Fin 3)) :
    ((18 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 18, (1 : ℝ) / (j : ℝ)) -
      ∑ s ∈ Finset.Icc 1 (18 - 1), (Nat.choose 18 s : ℝ) / (Nat.choose (18 - 1) s : ℝ) ≤
      expectedTime G0 I := by
  unfold expectedTime
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro s _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast alpha_le I s

theorem icc18 : Finset.Icc 1 18 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ) := by decide

theorem icc17 : Finset.Icc 1 (18 - 1) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide

theorem L1_1 : L1 1 = 8 := by decide

theorem L1_2 : L1 2 = 108 := by decide

theorem L1_3 : L1 3 = 816 := by decide

theorem L1_4 : L1 4 = 3060 := by decide

theorem L1_5 : L1 5 = 8568 := by decide

theorem L1_6 : L1 6 = 18564 := by decide

theorem L1_7 : L1 7 = 31824 := by decide

theorem L1_8 : L1 8 = 43758 := by decide

theorem L1_9 : L1 9 = 48620 := by decide

theorem L1_10 : L1 10 = 43758 := by decide

theorem L1_11 : L1 11 = 31824 := by decide

theorem L1_12 : L1 12 = 18564 := by decide

theorem L1_13 : L1 13 = 8568 := by decide

theorem L1_14 : L1 14 = 3060 := by decide

theorem L1_15 : L1 15 = 816 := by decide

theorem L1_16 : L1 16 = 153 := by decide

theorem L1_17 : L1 17 = 18 := by decide

theorem L2_1 : L2 1 = 0 := by decide

theorem L2_2 : L2 2 = 0 := by decide

theorem L2_3 : L2 3 = 480 := by decide

theorem L2_4 : L2 4 = 2430 := by decide

theorem L2_5 : L2 5 = 7812 := by decide

theorem L2_6 : L2 6 = 17976 := by decide

theorem L2_7 : L2 7 = 31536 := by decide

theorem L2_8 : L2 8 = 43677 := by decide

theorem L2_9 : L2 9 = 48610 := by decide

theorem L2_10 : L2 10 = 43758 := by decide

theorem L2_11 : L2 11 = 31824 := by decide

theorem L2_12 : L2 12 = 18564 := by decide

theorem L2_13 : L2 13 = 8568 := by decide

theorem L2_14 : L2 14 = 3060 := by decide

theorem L2_15 : L2 15 = 816 := by decide

theorem L2_16 : L2 16 = 153 := by decide

theorem L2_17 : L2 17 = 18 := by decide

theorem c17_1 : Nat.choose 17 1 = 17 := by decide

theorem c18_1 : Nat.choose 18 1 = 18 := by decide

theorem c17_2 : Nat.choose 17 2 = 136 := by decide

theorem c18_2 : Nat.choose 18 2 = 153 := by decide

theorem c17_3 : Nat.choose 17 3 = 680 := by decide

theorem c18_3 : Nat.choose 18 3 = 816 := by decide

theorem c17_4 : Nat.choose 17 4 = 2380 := by decide

theorem c18_4 : Nat.choose 18 4 = 3060 := by decide

theorem c17_5 : Nat.choose 17 5 = 6188 := by decide

theorem c18_5 : Nat.choose 18 5 = 8568 := by decide

theorem c17_6 : Nat.choose 17 6 = 12376 := by decide

theorem c18_6 : Nat.choose 18 6 = 18564 := by decide

theorem c17_7 : Nat.choose 17 7 = 19448 := by decide

theorem c18_7 : Nat.choose 18 7 = 31824 := by decide

theorem c17_8 : Nat.choose 17 8 = 24310 := by decide

theorem c18_8 : Nat.choose 18 8 = 43758 := by decide

theorem c17_9 : Nat.choose 17 9 = 24310 := by decide

theorem c18_9 : Nat.choose 18 9 = 48620 := by decide

theorem c17_10 : Nat.choose 17 10 = 19448 := by decide

theorem c18_10 : Nat.choose 18 10 = 43758 := by decide

theorem c17_11 : Nat.choose 17 11 = 12376 := by decide

theorem c18_11 : Nat.choose 18 11 = 31824 := by decide

theorem c17_12 : Nat.choose 17 12 = 6188 := by decide

theorem c18_12 : Nat.choose 18 12 = 18564 := by decide

theorem c17_13 : Nat.choose 17 13 = 2380 := by decide

theorem c18_13 : Nat.choose 18 13 = 8568 := by decide

theorem c17_14 : Nat.choose 17 14 = 680 := by decide

theorem c18_14 : Nat.choose 18 14 = 3060 := by decide

theorem c17_15 : Nat.choose 17 15 = 136 := by decide

theorem c18_15 : Nat.choose 18 15 = 816 := by decide

theorem c17_16 : Nat.choose 17 16 = 17 := by decide

theorem c18_16 : Nat.choose 18 16 = 153 := by decide

theorem c17_17 : Nat.choose 17 17 = 1 := by decide

theorem c18_17 : Nat.choose 18 17 = 18 := by decide

theorem num1 : ((18 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 18, (1 : ℝ) / (j : ℝ)) -
    ∑ s ∈ Finset.Icc 1 (18 - 1), (L1 s : ℝ) / (Nat.choose (18 - 1) s : ℝ) = 261 / 136 := by
  rw [icc18, icc17]
  norm_num [c17_1, c17_2, c17_3, c17_4, c17_5, c17_6, c17_7, c17_8, c17_9, c17_10, c17_11, c17_12, c17_13, c17_14, c17_15, c17_16, c17_17, L1_1, L1_2, L1_3, L1_4, L1_5, L1_6, L1_7, L1_8, L1_9, L1_10, L1_11, L1_12, L1_13, L1_14, L1_15, L1_16, L1_17]

theorem num2 : ((18 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 18, (1 : ℝ) / (j : ℝ)) -
    ∑ s ∈ Finset.Icc 1 (18 - 1), (L2 s : ℝ) / (Nat.choose (18 - 1) s : ℝ) = 2809 / 680 := by
  rw [icc18, icc17]
  norm_num [c17_1, c17_2, c17_3, c17_4, c17_5, c17_6, c17_7, c17_8, c17_9, c17_10, c17_11, c17_12, c17_13, c17_14, c17_15, c17_16, c17_17, L2_1, L2_2, L2_3, L2_4, L2_5, L2_6, L2_7, L2_8, L2_9, L2_10, L2_11, L2_12, L2_13, L2_14, L2_15, L2_16, L2_17]

theorem num0 : ((18 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 18, (1 : ℝ) / (j : ℝ)) -
    ∑ s ∈ Finset.Icc 1 (18 - 1), (Nat.choose 18 s : ℝ) / (Nat.choose (18 - 1) s : ℝ) = 1 := by
  rw [icc18, icc17]
  norm_num [c17_1, c17_2, c17_3, c17_4, c17_5, c17_6, c17_7, c17_8, c17_9, c17_10, c17_11, c17_12, c17_13, c17_14, c17_15, c17_16, c17_17, c18_1, c18_2, c18_3, c18_4, c18_5, c18_6, c18_7, c18_8, c18_9, c18_10, c18_11, c18_12, c18_13, c18_14, c18_15, c18_16, c18_17]

theorem span_top : Submodule.span (ZMod 11) (Set.range (col G0)) = ⊤ := by
  have hm : ∀ m : Fin 3, Pi.single m (1 : ZMod 11) ∈ Submodule.span (ZMod 11) (Set.range (col G0)) := by
    intro m
    have h := rec3 (S := Finset.univ) (a := 8) (b := 9) (c := 10) (Finset.mem_univ _)
      (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) Finset.univ m (Finset.mem_univ _)
    simpa [Set.image_univ] using h
  rw [eq_top_iff, ← (Pi.basisFun (ZMod 11) (Fin 3)).span_eq, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  simpa [Pi.basisFun_apply] using hm m

theorem refute : ¬ Goal := by
  intro h
  have H := h (ZMod 11) 18 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) G0 span_top
  have e1 : expectedTime G0 (Finset.univ.filter fun i : Fin 3 => i.val < 1) ≤ 261 / 136 :=
    num1 ▸ E_le _ L1 alpha1_ge
  have e2 : expectedTime G0 (Finset.univ.filter fun i : Fin 3 => 1 ≤ i.val) ≤ 2809 / 680 :=
    num2 ▸ E_le _ L2 (alpha2_ge _)
  have p1 : 1 ≤ expectedTime G0 (Finset.univ.filter fun i : Fin 3 => i.val < 1) := num0 ▸ E_ge _
  have p2 : 1 ≤ expectedTime G0 (Finset.univ.filter fun i : Fin 3 => 1 ≤ i.val) := num0 ▸ E_ge _
  set E1 := expectedTime G0 (Finset.univ.filter fun i : Fin 3 => i.val < 1)
  set E2 := expectedTime G0 (Finset.univ.filter fun i : Fin 3 => 1 ≤ i.val)
  have H' : (1 : ℝ) / E1 + 2 / E2 ≤ 1 := by simpa using H
  have q1 : (136 : ℝ) / 261 ≤ 1 / E1 := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have q2 : (2 * 680 : ℝ) / 2809 ≤ 2 / E2 := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have : (1 : ℝ) < 136 / 261 + 2 * 680 / 2809 := by norm_num
  linarith

end CSFINFO0067

theorem BR.solution : ¬ Boundless.Problems.Curated.DNARetrievalHyperbolicBound.Goal :=
  CSFINFO0067.refute

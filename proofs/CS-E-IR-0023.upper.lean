import Boundless.Problems.Curated.UlamL1Distortion
import Mathlib.Tactic

/-!
Proof of `Boundless.Problems.Curated.UlamL1Distortion.Upper`:
Charikar-Krauthgamer (2006) `O(log n)` `l1` embedding of the Ulam metric.
-/

namespace CsEIr0023Upper

open Boundless.Problems.Curated.UlamL1Distortion

private noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)

private lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma harmonic_mono {m n : ℕ} (hmn : m ≤ n) : harmonic m ≤ harmonic n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) ?_
  intro k _ _
  positivity

private lemma one_div_succ_le_log_diff {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
  rw [Real.log_div hm0.ne' hm1.ne'] at hlog
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hid : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [hcast]
  linarith

private lemma harmonic_le_one_add_log :
    ∀ {n : ℕ}, 1 ≤ n → harmonic n ≤ 1 + Real.log (n : ℝ)
  | 0, hn => by omega
  | 1, _ => by
      simp only [harmonic, Finset.range_one, Finset.sum_singleton, Nat.zero_add,
        Nat.cast_one, div_one, Real.log_one, add_zero, le_refl]
  | k + 2, _ => by
      have hk1 : 1 ≤ k + 1 := by omega
      have ih := harmonic_le_one_add_log hk1
      have hstep := one_div_succ_le_log_diff hk1
      have hsum : harmonic (k + 2) = harmonic (k + 1) + (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        simp only [harmonic, Finset.sum_range_succ]
      rw [hsum]
      linarith

private noncomputable def embed (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin (n * n)) : ℝ :=
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have hp := p.isLt
    simp only [h, Nat.zero_mul] at hp
    exact Nat.not_lt_zero _ hp
  let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
  let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
  if (a : ℕ) < b then
    12 / (((σ.symm b : ℕ) : ℝ) - ((σ.symm a : ℕ) : ℝ))
  else 0

private noncomputable def embedList (n : ℕ) (L : List (Fin n)) (p : Fin (n * n)) : ℝ :=
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have hp := p.isLt
    simp only [h, Nat.zero_mul] at hp
    exact Nat.not_lt_zero _ hp
  let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
  let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
  if (a : ℕ) < b ∧ a ∈ L ∧ b ∈ L then
    12 / (((L.idxOf b : ℕ) : ℝ) - ((L.idxOf a : ℕ) : ℝ))
  else 0

private lemma embedList_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedList n ((List.finRange n).map σ) = embed n σ := by
  funext p
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have hp := p.isLt
    simp only [h, Nat.zero_mul] at hp
    exact Nat.not_lt_zero _ hp
  let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
  let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
  let L := (List.finRange n).map σ
  have hL_nodup : L.Nodup := (List.nodup_finRange n).map σ.injective
  have hmem : ∀ x : Fin n, x ∈ L := fun x =>
    List.mem_map.mpr ⟨σ.symm x, List.mem_finRange _, σ.apply_symm_apply x⟩
  have hidx : ∀ x : Fin n, L.idxOf x = (σ.symm x).val := by
    intro x
    have hlen : (σ.symm x).val < L.length := by
      simp only [L, List.length_map, List.length_finRange]
      exact (σ.symm x).isLt
    have hget : L[(σ.symm x).val]'hlen = x := by
      simp only [L, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
        σ.apply_symm_apply]
    conv_lhs => rw [← hget]
    exact hL_nodup.idxOf_getElem (σ.symm x).val hlen
  change (if (a : ℕ) < b ∧ a ∈ L ∧ b ∈ L then
      12 / (((L.idxOf b : ℕ) : ℝ) - ((L.idxOf a : ℕ) : ℝ)) else 0) =
    if (a : ℕ) < b then
      12 / (((σ.symm b : ℕ) : ℝ) - ((σ.symm a : ℕ) : ℝ)) else 0
  simp only [hmem a, hmem b, and_self, and_true, hidx a, hidx b]

private lemma getElem_not_mem_eraseIdx {α : Type*} :
    ∀ (L : List α) (k : ℕ) (hk : k < L.length), L.Nodup → L[k] ∉ L.eraseIdx k
  | [], _, hk, _ => by simp only [List.length_nil] at hk; omega
  | x :: xs, 0, _, hL => by
      rw [List.nodup_cons] at hL
      simpa only [List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons] using hL.1
  | x :: xs, k + 1, hk, hL => by
      rw [List.nodup_cons] at hL
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.mem_cons]
      rintro (heq | hmem)
      · exact hL.1 (heq ▸ List.getElem_mem _)
      · exact getElem_not_mem_eraseIdx xs k (by simp only [List.length_cons] at hk; omega) hL.2 hmem

private lemma idxOf_eraseIdx_lt {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {k i : ℕ} (hk : k < L.length) (hi : i < k) :
    L[i] ∈ L.eraseIdx k ∧ (L.eraseIdx k).idxOf L[i] = i := by
  have hi' : i < (L.eraseIdx k).length := by rw [List.length_eraseIdx_of_lt hk]; omega
  have heq := List.getElem_eraseIdx_of_lt hi' hi
  refine ⟨heq ▸ List.getElem_mem _, ?_⟩
  rw [← heq]
  exact (hL.eraseIdx k).idxOf_getElem i hi'

private lemma idxOf_eraseIdx_gt {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {k i : ℕ} (hk : k < L.length) (hi : k < i) (hiN : i < L.length) :
    L[i] ∈ L.eraseIdx k ∧ (L.eraseIdx k).idxOf L[i] = i - 1 := by
  have hi' : i - 1 < (L.eraseIdx k).length := by
    rw [List.length_eraseIdx_of_lt hk]; omega
  have heq : (L.eraseIdx k)[i - 1] = L[i] := by
    rw [List.getElem_eraseIdx_of_ge hi' (by omega)]
    congr 1
    omega
  refine ⟨heq ▸ List.getElem_mem _, ?_⟩
  rw [← heq]
  exact (hL.eraseIdx k).idxOf_getElem (i - 1) hi'

private lemma abs_inv_sub_inv_eq {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    |12 / x - 12 / y| = 12 * (1 / y - 1 / x) := by
  have hdiff : 12 / x - 12 / y = -(12 * (1 / y - 1 / x)) := by ring
  have hpos : 0 < 12 * (1 / y - 1 / x) := by
    have : 1 / x < 1 / y := one_div_lt_one_div_of_lt hy hxy
    linarith
  rw [hdiff, abs_neg, abs_of_pos hpos]

private lemma sum_diff_inv_le {k m : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ Finset.range m,
      ((1 : ℝ) / ((k + d : ℕ) : ℝ) - (1 : ℝ) / ((k + d + 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / (k : ℝ) := by
  have htele :
      ∑ d ∈ Finset.range m,
        ((1 : ℝ) / ((k + d : ℕ) : ℝ) - (1 : ℝ) / ((k + (d + 1) : ℕ) : ℝ)) =
        (1 : ℝ) / ((k + 0 : ℕ) : ℝ) - (1 : ℝ) / ((k + m : ℕ) : ℝ) :=
    Finset.sum_range_sub' (fun d => (1 : ℝ) / ((k + d : ℕ) : ℝ)) m
  have hrew : (fun d : ℕ =>
      (1 : ℝ) / ((k + d : ℕ) : ℝ) - (1 : ℝ) / ((k + d + 1 : ℕ) : ℝ)) =
      fun d : ℕ => (1 : ℝ) / ((k + d : ℕ) : ℝ) - (1 : ℝ) / ((k + (d + 1) : ℕ) : ℝ) := rfl
  rw [hrew, htele, Nat.add_zero]
  have hnonneg : (0 : ℝ) ≤ 1 / ((k + m : ℕ) : ℝ) := by positivity
  linarith

private lemma sum_rev_harmonic_le {k n : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / ((k - i : ℕ) : ℝ) ≤ harmonic n := by
  have hbij :
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((k - i : ℕ) : ℝ) =
        ∑ t ∈ Finset.range k, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun i _ => k - 1 - i) (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun t ht => ?_) (fun i hi => ?_)
    · rw [Finset.mem_range] at hi ⊢; omega
    · rw [Finset.mem_range] at hi₁ hi₂; omega
    · rw [Finset.mem_range] at ht
      exact ⟨k - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hi
      have : k - i = (k - 1 - i) + 1 := by omega
      rw [this]
  rw [hbij]
  exact harmonic_mono hkn

private lemma embedList_eraseIdx {n : ℕ} (hn : 1 ≤ n) {L : List (Fin n)} (hL : L.Nodup)
    (hLn : L.length ≤ n) {k : ℕ} (hk : k < L.length) :
    l1 (embedList n L) (embedList n (L.eraseIdx k)) ≤ 36 * harmonic n := by
  classical
  let L' := L.eraseIdx k
  let S_p : Finset (Fin (n * n)) := Finset.univ.filter fun p =>
    let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
    let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
    (a : ℕ) < b ∧ a ∈ L ∧ b ∈ L
  have hl1_eq : l1 (embedList n L) (embedList n L') =
      ∑ p ∈ S_p, |embedList n L p - embedList n L' p| := by
    dsimp only [l1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    rw [Finset.mem_filter] at hp
    have hnotL : ¬ ((p.val / n) < (p.val % n) ∧
        (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) ∈ L ∧
        (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ L) := fun h => hp ⟨Finset.mem_univ _, h⟩
    have hnotL' : ¬ ((p.val / n) < (p.val % n) ∧
        (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) ∈ L' ∧
        (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ L') := fun h =>
      hnotL ⟨h.1, List.mem_of_mem_eraseIdx h.2.1, List.mem_of_mem_eraseIdx h.2.2⟩
    dsimp only [embedList]
    simp only [hnotL, hnotL', ↓reduceIte, sub_self, abs_zero]
  let idxPairs : Finset (ℕ × ℕ) :=
    (Finset.range L.length ×ˢ Finset.range L.length).filter (fun q => q.1 < q.2)
  let toIdx (p : Fin (n * n)) : ℕ × ℕ :=
    let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
    let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
    (min (L.idxOf a) (L.idxOf b), max (L.idxOf a) (L.idxOf b))
  let pairTerm (i j : ℕ) : ℝ :=
    if i = k ∨ j = k then 12 / ((j : ℝ) - (i : ℝ))
    else if i < k ∧ k < j then 12 * (1 / ((j : ℝ) - (i : ℝ) - 1) - 1 / ((j : ℝ) - (i : ℝ)))
    else 0
  have hsum_bij :
      ∑ p ∈ S_p, |embedList n L p - embedList n L' p| =
        ∑ q ∈ idxPairs, pairTerm q.1 q.2 := by
    refine Finset.sum_bij (fun p _ => toIdx p) (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun q hq => ?_) (fun p hp => ?_)
    · rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hab, haL, hbL⟩
      have hne : L.idxOf ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ ≠
          L.idxOf ⟨p.val % n, Nat.mod_lt _ hn⟩ := by
        intro heq
        have := congrArg (fun idx => L[idx]?) heq
        rw [List.getElem?_idxOf haL, List.getElem?_idxOf hbL] at this
        have hval := congrArg Fin.val (Option.some.inj this)
        simp only at hab hval
        omega
      have ha_lt := List.idxOf_lt_length_of_mem haL
      have hb_lt := List.idxOf_lt_length_of_mem hbL
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only [toIdx]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_filter] at hp₁ hp₂
      rcases hp₁.2 with ⟨hab₁, haL₁, hbL₁⟩
      rcases hp₂.2 with ⟨hab₂, haL₂, hbL₂⟩
      let a₁ : Fin n := ⟨p₁.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p₁.isLt⟩
      let b₁ : Fin n := ⟨p₁.val % n, Nat.mod_lt _ hn⟩
      let a₂ : Fin n := ⟨p₂.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p₂.isLt⟩
      let b₂ : Fin n := ⟨p₂.val % n, Nat.mod_lt _ hn⟩
      have hmin : min (L.idxOf a₁) (L.idxOf b₁) = min (L.idxOf a₂) (L.idxOf b₂) :=
        congrArg Prod.fst heq
      have hmax : max (L.idxOf a₁) (L.idxOf b₁) = max (L.idxOf a₂) (L.idxOf b₂) :=
        congrArg Prod.snd heq
      have hset : ({L.idxOf a₁, L.idxOf b₁} : Finset ℕ) = {L.idxOf a₂, L.idxOf b₂} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hmem1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
        have hzi : L.idxOf a₁ ∈ ({L.idxOf a₂, L.idxOf b₂} : Finset ℕ) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzi ⊢
        rcases hzi with hz | hz
        · left; have := congrArg (fun idx => L[idx]?) hz
          rw [List.getElem?_idxOf haL₁, List.getElem?_idxOf haL₂] at this
          exact Option.some.inj this
        · right; have := congrArg (fun idx => L[idx]?) hz
          rw [List.getElem?_idxOf haL₁, List.getElem?_idxOf hbL₂] at this
          exact Option.some.inj this
      have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
        have hzi : L.idxOf b₁ ∈ ({L.idxOf a₂, L.idxOf b₂} : Finset ℕ) := by
          rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzi ⊢
        rcases hzi with hz | hz
        · left; have := congrArg (fun idx => L[idx]?) hz
          rw [List.getElem?_idxOf hbL₁, List.getElem?_idxOf haL₂] at this
          exact Option.some.inj this
        · right; have := congrArg (fun idx => L[idx]?) hz
          rw [List.getElem?_idxOf hbL₁, List.getElem?_idxOf hbL₂] at this
          exact Option.some.inj this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      simp only at hab₁ hab₂
      have haeq : p₁.val / n = p₂.val / n ∧ p₁.val % n = p₂.val % n := by
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only [a₁, b₁, a₂, b₂] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only [a₁, b₁, a₂, b₂] at hv1 hv2; exact ⟨hv1, hv2⟩
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only [a₁, b₁, a₂, b₂] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only [a₁, b₁, a₂, b₂] at hv1 hv2; omega
      ext
      have hd1 := Nat.div_add_mod p₁.val n
      have hd2 := Nat.div_add_mod p₂.val n
      rw [haeq.1, haeq.2] at hd1
      omega
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      rcases hq with ⟨⟨hq1, hq2⟩, hq12⟩
      let u := L[q.1]'hq1
      let v := L[q.2]'hq2
      have huv_ne : u ≠ v := fun heq => by
        have h1 := hL.idxOf_getElem q.1 hq1
        have h2 := hL.idxOf_getElem q.2 hq2
        have heq' : L[q.1]'hq1 = L[q.2]'hq2 := heq
        rw [heq'] at h1
        omega
      let lo : ℕ := min u.val v.val
      let hi : ℕ := max u.val v.val
      have hlo_hi : lo < hi := by
        have hne_val : u.val ≠ v.val := fun hv => huv_ne (Fin.ext hv)
        dsimp only [lo, hi]; omega
      have hhi_n : hi < n := by dsimp only [hi]; omega
      have hp_lt : lo * n + hi < n * n := by
        nlinarith
      let p : Fin (n * n) := ⟨lo * n + hi, hp_lt⟩
      have hp_div : p.val / n = lo := by
        dsimp only [p]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hhi_n, Nat.zero_add]
      have hp_mod : p.val % n = hi := by
        dsimp only [p]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhi_n]
      refine ⟨p, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        refine ⟨by rw [hp_div, hp_mod]; exact hlo_hi, ?_, ?_⟩
        · by_cases huv : u.val < v.val
          · have : (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) = u :=
              Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_div]; dsimp only [lo]; omega)
            rw [this]; exact List.getElem_mem _
          · have : (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) = v :=
              Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_div]; dsimp only [lo]; omega)
            rw [this]; exact List.getElem_mem _
        · by_cases huv : u.val < v.val
          · have : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = v :=
              Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_mod]; dsimp only [hi]; omega)
            rw [this]; exact List.getElem_mem _
          · have : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = u :=
              Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_mod]; dsimp only [hi]; omega)
            rw [this]; exact List.getElem_mem _
      · dsimp only [toIdx]
        have idx_u : L.idxOf u = q.1 := hL.idxOf_getElem q.1 hq1
        have idx_v : L.idxOf v = q.2 := hL.idxOf_getElem q.2 hq2
        by_cases huv : u.val < v.val
        · have ha_u : (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) = u :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_div]; dsimp only [lo]; omega)
          have hb_v : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = v :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_mod]; dsimp only [hi]; omega)
          rw [ha_u, hb_v, idx_u, idx_v]
          ext <;> dsimp only <;> omega
        · have ha_v : (⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩ : Fin n) = v :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_div]; dsimp only [lo]; omega)
          have hb_u : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = u :=
            Fin.ext (by dsimp only [Fin.val_mk]; rw [hp_mod]; dsimp only [hi]; omega)
          rw [ha_v, hb_u, idx_v, idx_u]
          ext <;> dsimp only <;> omega
    · rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hab, haL, hbL⟩
      let a : Fin n := ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩
      let b : Fin n := ⟨p.val % n, Nat.mod_lt _ hn⟩
      let ia := L.idxOf a
      let ib := L.idxOf b
      have hia : ia < L.length := List.idxOf_lt_length_of_mem haL
      have hib : ib < L.length := List.idxOf_lt_length_of_mem hbL
      have hia_get : L[ia]'hia = a := by
        have := List.getElem?_idxOf haL
        rw [List.getElem?_eq_getElem hia] at this
        exact Option.some.inj this
      have hib_get : L[ib]'hib = b := by
        have := List.getElem?_idxOf hbL
        rw [List.getElem?_eq_getElem hib] at this
        exact Option.some.inj this
      have hne_idx : ia ≠ ib := by
        intro heq
        have heq' : L[ia]'hia = L[ib]'hib := by simp only [heq]
        rw [hia_get, hib_get] at heq'
        have := congrArg Fin.val heq'
        simp only [a, b] at hab this
        omega
      dsimp only [embedList, toIdx, L']
      change |(if (a : ℕ) < b ∧ a ∈ L ∧ b ∈ L then
          12 / ((L.idxOf b : ℝ) - (L.idxOf a : ℝ)) else 0) - _| = _
      have hite : (if (a : ℕ) < b ∧ a ∈ L ∧ b ∈ L then
          (12 : ℝ) / ((L.idxOf b : ℝ) - (L.idxOf a : ℝ)) else 0) =
          12 / ((ib : ℝ) - (ia : ℝ)) := by
        split_ifs with hif
        · rfl
        · exact False.elim (hif ⟨hab, haL, hbL⟩)
      rw [hite]
      have ha_lt_b : (a : ℕ) < b := hab
      change |12 / ((ib : ℝ) - (ia : ℝ)) -
          (if (a : ℕ) < b ∧ a ∈ L.eraseIdx k ∧ b ∈ L.eraseIdx k then
            12 / (((L.eraseIdx k).idxOf b : ℝ) - ((L.eraseIdx k).idxOf a : ℝ)) else 0)| = _
      rcases lt_or_gt_of_ne hne_idx with hlt_i | hlt_i
      · have hmin : min ia ib = ia := Nat.min_eq_left (le_of_lt hlt_i)
        have hmax : max ia ib = ib := Nat.max_eq_right (le_of_lt hlt_i)
        rw [hmin, hmax]
        by_cases hik : ia = k
        · have hk_eq : L[k]'hk = a := by
            rw [← hia_get]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hia, hik])
          have ha_notin : a ∉ L.eraseIdx k := hk_eq ▸ getElem_not_mem_eraseIdx L k hk hL
          have hfalse : ¬ ((a : ℕ) < b ∧ a ∈ L.eraseIdx k ∧ b ∈ L.eraseIdx k) :=
            fun h => ha_notin h.2.1
          simp only [hfalse, ↓reduceIte, sub_zero, pairTerm]
          have hpos : (0 : ℝ) < (ib : ℝ) - (ia : ℝ) := by
            have : (ia : ℝ) < (ib : ℝ) := by exact_mod_cast hlt_i
            linarith
          rw [abs_of_pos (div_pos (by norm_num) hpos)]
          simp only [hik, true_or, ↓reduceIte]
        · by_cases hjk : ib = k
          · have hk_eq : L[k]'hk = b := by
              rw [← hib_get]
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hib, hjk])
            have hb_notin : b ∉ L.eraseIdx k := hk_eq ▸ getElem_not_mem_eraseIdx L k hk hL
            have hfalse : ¬ ((a : ℕ) < b ∧ a ∈ L.eraseIdx k ∧ b ∈ L.eraseIdx k) :=
              fun h => hb_notin h.2.2
            simp only [hfalse, ↓reduceIte, sub_zero, pairTerm]
            have hpos : (0 : ℝ) < (ib : ℝ) - (ia : ℝ) := by
              have : (ia : ℝ) < (ib : ℝ) := by exact_mod_cast hlt_i
              linarith
            rw [abs_of_pos (div_pos (by norm_num) hpos)]
            simp only [hjk, or_true, ↓reduceIte]
          · by_cases h1 : ia < k <;> by_cases h2 : ib < k
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_lt hL hk h1
              have hb_idx := hib_get ▸ idxOf_eraseIdx_lt hL hk h2
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2,
                sub_self, abs_zero]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, not_lt.mpr (le_of_lt h2), and_false]
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_lt hL hk h1
              have hb_idx := hib_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hib
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2]
              have hklt : k < ib := by omega
              have hib1 : ((ib - 1 : ℕ) : ℝ) = (ib : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [hib1]
              have hy : (0 : ℝ) < (ib : ℝ) - (ia : ℝ) - 1 := by
                have : ia + 1 < ib := by omega
                have hltR : ((ia : ℝ) + 1) < (ib : ℝ) := by exact_mod_cast this
                linarith
              have hrew : ((ib : ℝ) - 1) - (ia : ℝ) = (ib : ℝ) - (ia : ℝ) - 1 := by ring
              rw [hrew, abs_inv_sub_inv_eq hy (by linarith)]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, h1, hklt, and_self]
            · exfalso; omega
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hia
              have hb_idx := hib_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hib
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2]
              have hia1 : ((ia - 1 : ℕ) : ℝ) = (ia : ℝ) - 1 := Nat.cast_sub (by omega)
              have hib1 : ((ib - 1 : ℕ) : ℝ) = (ib : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [hia1, hib1, show ((ib : ℝ) - 1) - ((ia : ℝ) - 1) = (ib : ℝ) - (ia : ℝ) by ring,
                sub_self, abs_zero]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, h1, false_and]
      · have hmin : min ia ib = ib := Nat.min_eq_right (le_of_lt hlt_i)
        have hmax : max ia ib = ia := Nat.max_eq_left (le_of_lt hlt_i)
        rw [hmin, hmax]
        by_cases hjk : ib = k
        · have hk_eq : L[k]'hk = b := by
            rw [← hib_get]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hib, hjk])
          have hb_notin : b ∉ L.eraseIdx k := hk_eq ▸ getElem_not_mem_eraseIdx L k hk hL
          have hfalse : ¬ ((a : ℕ) < b ∧ a ∈ L.eraseIdx k ∧ b ∈ L.eraseIdx k) :=
            fun h => hb_notin h.2.2
          simp only [hfalse, ↓reduceIte, sub_zero, pairTerm]
          have hpos : (0 : ℝ) < (ia : ℝ) - (ib : ℝ) := by
            have : (ib : ℝ) < (ia : ℝ) := by exact_mod_cast hlt_i
            linarith
          have hneg : 12 / ((ib : ℝ) - (ia : ℝ)) = -(12 / ((ia : ℝ) - (ib : ℝ))) := by
            rw [show (ib : ℝ) - (ia : ℝ) = -((ia : ℝ) - (ib : ℝ)) by ring, div_neg]
          rw [hneg, abs_neg, abs_of_pos (div_pos (by norm_num) hpos)]
          simp only [hjk, true_or, ↓reduceIte]
        · by_cases hik : ia = k
          · have hk_eq : L[k]'hk = a := by
              rw [← hia_get]
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hia, hik])
            have ha_notin : a ∉ L.eraseIdx k := hk_eq ▸ getElem_not_mem_eraseIdx L k hk hL
            have hfalse : ¬ ((a : ℕ) < b ∧ a ∈ L.eraseIdx k ∧ b ∈ L.eraseIdx k) :=
              fun h => ha_notin h.2.1
            simp only [hfalse, ↓reduceIte, sub_zero, pairTerm]
            have hpos : (0 : ℝ) < (ia : ℝ) - (ib : ℝ) := by
              have : (ib : ℝ) < (ia : ℝ) := by exact_mod_cast hlt_i
              linarith
            have hneg : 12 / ((ib : ℝ) - (ia : ℝ)) = -(12 / ((ia : ℝ) - (ib : ℝ))) := by
              rw [show (ib : ℝ) - (ia : ℝ) = -((ia : ℝ) - (ib : ℝ)) by ring, div_neg]
            rw [hneg, abs_neg, abs_of_pos (div_pos (by norm_num) hpos)]
            simp only [hik, or_true, ↓reduceIte]
          · by_cases h2 : ib < k <;> by_cases h1 : ia < k
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_lt hL hk h1
              have hb_idx := hib_get ▸ idxOf_eraseIdx_lt hL hk h2
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2,
                sub_self, abs_zero]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, not_lt.mpr (le_of_lt h1), and_false]
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hia
              have hb_idx := hib_get ▸ idxOf_eraseIdx_lt hL hk h2
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2]
              have hklt : k < ia := by omega
              have hia1 : ((ia - 1 : ℕ) : ℝ) = (ia : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [hia1]
              have hy : (0 : ℝ) < (ia : ℝ) - (ib : ℝ) - 1 := by
                have : ib + 1 < ia := by omega
                have hltR : ((ib : ℝ) + 1) < (ia : ℝ) := by exact_mod_cast this
                linarith
              have hrew1 : 12 / ((ib : ℝ) - (ia : ℝ)) -
                  12 / ((ib : ℝ) - ((ia : ℝ) - 1)) =
                  -(12 / ((ia : ℝ) - (ib : ℝ)) - 12 / ((ia : ℝ) - (ib : ℝ) - 1)) := by
                rw [show (ib : ℝ) - (ia : ℝ) = -((ia : ℝ) - (ib : ℝ)) by ring,
                  show (ib : ℝ) - ((ia : ℝ) - 1) = -((ia : ℝ) - (ib : ℝ) - 1) by ring,
                  div_neg, div_neg]
                ring
              rw [hrew1, abs_neg, abs_inv_sub_inv_eq hy (by linarith)]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, h2, hklt, and_self]
            · exfalso; omega
            · have ha_idx := hia_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hia
              have hb_idx := hib_get ▸ idxOf_eraseIdx_gt hL hk (by omega) hib
              simp only [ha_lt_b, ha_idx.1, hb_idx.1, and_self, ↓reduceIte, ha_idx.2, hb_idx.2]
              have hia1 : ((ia - 1 : ℕ) : ℝ) = (ia : ℝ) - 1 := Nat.cast_sub (by omega)
              have hib1 : ((ib - 1 : ℕ) : ℝ) = (ib : ℝ) - 1 := Nat.cast_sub (by omega)
              rw [hia1, hib1, show ((ib : ℝ) - 1) - ((ia : ℝ) - 1) = (ib : ℝ) - (ia : ℝ) by ring,
                sub_self, abs_zero]
              dsimp only [pairTerm]
              simp only [hik, hjk, or_self, ↓reduceIte, h2, false_and]
  rw [hl1_eq, hsum_bij]
  let t1 (q : ℕ × ℕ) : ℝ := if q.1 = k then 12 / ((q.2 : ℝ) - (q.1 : ℝ)) else 0
  let t2 (q : ℕ × ℕ) : ℝ := if q.2 = k then 12 / ((q.2 : ℝ) - (q.1 : ℝ)) else 0
  let t3 (q : ℕ × ℕ) : ℝ :=
    if q.1 < k ∧ k < q.2 then
      12 * (1 / ((q.2 : ℝ) - (q.1 : ℝ) - 1) - 1 / ((q.2 : ℝ) - (q.1 : ℝ)))
    else 0
  have hterm_le : ∀ q ∈ idxPairs, pairTerm q.1 q.2 ≤ t1 q + t2 q + t3 q := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    dsimp only [pairTerm, t1, t2, t3]
    by_cases h1 : q.1 = k
    · have h2 : q.2 ≠ k := by omega
      have h3 : ¬ (q.1 < k ∧ k < q.2) := by omega
      simp only [h3, ↓reduceIte]
      simp only [h1, h2, true_or, ↓reduceIte]
      linarith
    · by_cases h2 : q.2 = k
      · have h3 : ¬ (q.1 < k ∧ k < q.2) := by omega
        simp only [h3, ↓reduceIte]
        simp only [h1, h2, or_true, ↓reduceIte]
        linarith
      · by_cases h3 : q.1 < k ∧ k < q.2 <;>
          simp only [h1, h2, or_self, h3, ↓reduceIte] <;> linarith
  have hs1 : ∑ q ∈ idxPairs, t1 q ≤ 12 * harmonic n := by
    let S1 := (Finset.Ico (k + 1) L.length).image (fun j => (k, j))
    have hsub1 : idxPairs.filter (fun q => q.1 = k) ⊆ S1 := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hq
      rw [Finset.mem_image]
      refine ⟨q.2, Finset.mem_Ico.mpr ⟨by omega, hq.1.1.2⟩, Prod.ext hq.2.symm rfl⟩
    calc ∑ q ∈ idxPairs, t1 q
        = ∑ q ∈ idxPairs.filter (fun q => q.1 = k), 12 / ((q.2 : ℝ) - (q.1 : ℝ)) := by
            rw [Finset.sum_filter (s := idxPairs)]
      _ ≤ ∑ q ∈ S1, 12 / ((q.2 : ℝ) - (q.1 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun q hq _ => ?_
            rw [Finset.mem_image] at hq
            rcases hq with ⟨j, hj, rfl⟩
            rw [Finset.mem_Ico] at hj
            have : (k : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : k < j)
            exact div_nonneg (by norm_num) (by linarith)
      _ = ∑ j ∈ Finset.Ico (k + 1) L.length, 12 / ((j : ℝ) - (k : ℝ)) := by
            rw [Finset.sum_image]
            intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).2
      _ = 12 * ∑ d ∈ Finset.range (L.length - (k + 1)), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j - (k + 1)) (fun j hj => ?_)
              (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun d hd => ?_) (fun j hj => ?_)
            · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · rw [Finset.mem_Ico] at hj₁ hj₂; omega
            · rw [Finset.mem_range] at hd
              exact ⟨k + 1 + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · rw [Finset.mem_Ico] at hj
              have : ((j : ℝ) - (k : ℝ)) = (((j - (k + 1)) + 1 : ℕ) : ℝ) := by
                have hjk : k < j := by omega
                have hjsub : j - k = j - (k + 1) + 1 := by omega
                rw [← Nat.cast_sub (le_of_lt hjk), hjsub]
              rw [this, div_eq_mul_one_div]
      _ ≤ 12 * harmonic n := by
            exact mul_le_mul_of_nonneg_left (harmonic_mono (by omega)) (by norm_num)
  have hs2 : ∑ q ∈ idxPairs, t2 q ≤ 12 * harmonic n := by
    let S2 := (Finset.range k).image (fun i => (i, k))
    have hsub2 : idxPairs.filter (fun q => q.2 = k) ⊆ S2 := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hq
      rw [Finset.mem_image]
      refine ⟨q.1, Finset.mem_range.mpr (by omega), Prod.ext rfl hq.2.symm⟩
    calc ∑ q ∈ idxPairs, t2 q
        = ∑ q ∈ idxPairs.filter (fun q => q.2 = k), 12 / ((q.2 : ℝ) - (q.1 : ℝ)) := by
            rw [Finset.sum_filter (s := idxPairs)]
      _ ≤ ∑ q ∈ S2, 12 / ((q.2 : ℝ) - (q.1 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun q hq _ => ?_
            rw [Finset.mem_image] at hq
            rcases hq with ⟨i, hi, rfl⟩
            rw [Finset.mem_range] at hi
            have : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi
            exact div_nonneg (by norm_num) (by linarith)
      _ = ∑ i ∈ Finset.range k, 12 / ((k : ℝ) - (i : ℝ)) := by
            rw [Finset.sum_image]
            intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
      _ = 12 * ∑ i ∈ Finset.range k, (1 : ℝ) / ((k - i : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [← Nat.cast_sub (le_of_lt hi), div_eq_mul_one_div]
      _ ≤ 12 * harmonic n := by
            exact mul_le_mul_of_nonneg_left (sum_rev_harmonic_le (by omega)) (by norm_num)
  have hs3 : ∑ q ∈ idxPairs, t3 q ≤ 12 * harmonic n := by
    let S3 := Finset.range k ×ˢ Finset.Ico (k + 1) L.length
    have hsub3 : idxPairs.filter (fun q => q.1 < k ∧ k < q.2) ⊆ S3 := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      exact ⟨hq.2.1, ⟨hq.2.2, hq.1.1.2⟩⟩
    calc ∑ q ∈ idxPairs, t3 q
        = ∑ q ∈ idxPairs.filter (fun q => q.1 < k ∧ k < q.2),
            12 * (1 / ((q.2 : ℝ) - (q.1 : ℝ) - 1) - 1 / ((q.2 : ℝ) - (q.1 : ℝ))) := by
            rw [Finset.sum_filter (s := idxPairs)]
      _ ≤ ∑ q ∈ S3,
            12 * (1 / ((q.2 : ℝ) - (q.1 : ℝ) - 1) - 1 / ((q.2 : ℝ) - (q.1 : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun q hq _ => ?_
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hq
            have hy : (0 : ℝ) < (q.2 : ℝ) - (q.1 : ℝ) - 1 := by
              have : q.1 + 1 < q.2 := by omega
              have hltR : ((q.1 : ℝ) + 1) < (q.2 : ℝ) := by exact_mod_cast this
              linarith
            have hlt : 1 / ((q.2 : ℝ) - (q.1 : ℝ)) < 1 / ((q.2 : ℝ) - (q.1 : ℝ) - 1) :=
              one_div_lt_one_div_of_lt hy (by linarith)
            linarith
      _ = 12 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (k + 1) L.length,
            (1 / ((j : ℝ) - (i : ℝ) - 1) - 1 / ((j : ℝ) - (i : ℝ))) := by
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ ≤ 12 * ∑ i ∈ Finset.range k, (1 : ℝ) / ((k - i : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by norm_num)
            rw [Finset.mem_range] at hi
            have hki : 1 ≤ k - i := by omega
            have hbij :
                ∑ j ∈ Finset.Ico (k + 1) L.length,
                  (1 / ((j : ℝ) - (i : ℝ) - 1) - 1 / ((j : ℝ) - (i : ℝ))) =
                  ∑ d ∈ Finset.range (L.length - (k + 1)),
                    ((1 : ℝ) / (((k - i) + d : ℕ) : ℝ) -
                      (1 : ℝ) / (((k - i) + d + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_bij (fun j _ => j - (k + 1)) (fun j hj => ?_)
                (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun d hd => ?_) (fun j hj => ?_)
              · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
              · rw [Finset.mem_Ico] at hj₁ hj₂; omega
              · rw [Finset.mem_range] at hd
                exact ⟨k + 1 + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · rw [Finset.mem_Ico] at hj
                have ha : (j : ℝ) - (i : ℝ) - 1 = (((k - i) + (j - (k + 1)) : ℕ) : ℝ) := by
                  have h1 : i ≤ j := by omega
                  have h2 : 1 ≤ j - i := by omega
                  rw [← Nat.cast_sub h1, ← Nat.cast_one, ← Nat.cast_sub h2]
                  congr 1; omega
                have hb : (j : ℝ) - (i : ℝ) = (((k - i) + (j - (k + 1)) + 1 : ℕ) : ℝ) := by
                  have h1 : i ≤ j := by omega
                  rw [← Nat.cast_sub h1]
                  congr 1; omega
                rw [ha, hb]
            rw [hbij]
            exact sum_diff_inv_le hki
      _ ≤ 12 * harmonic n := by
            exact mul_le_mul_of_nonneg_left (sum_rev_harmonic_le (by omega)) (by norm_num)
  calc ∑ q ∈ idxPairs, pairTerm q.1 q.2
      ≤ ∑ q ∈ idxPairs, (t1 q + t2 q + t3 q) := Finset.sum_le_sum hterm_le
    _ = ∑ q ∈ idxPairs, t1 q + ∑ q ∈ idxPairs, t2 q + ∑ q ∈ idxPairs, t3 q := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 12 * harmonic n + 12 * harmonic n + 12 * harmonic n := by linarith
    _ = 36 * harmonic n := by ring

private lemma exists_eraseIdx_sublist {α : Type*} :
    ∀ {L₁ L₂ : List α}, List.Sublist L₁ L₂ → L₁.length < L₂.length →
      ∃ k < L₂.length, List.Sublist L₁ (L₂.eraseIdx k)
  | [], [], _, hlt => by simp only [List.length_nil] at hlt; omega
  | _, _ :: _, List.Sublist.cons _ hsub, _ =>
      ⟨0, by simp only [List.length_cons]; omega,
        by simpa only [List.eraseIdx_zero, List.tail_cons] using hsub⟩
  | _ :: L₁', _ :: L₂', List.Sublist.cons_cons a hsub, hlt => by
      have hlt' : L₁'.length < L₂'.length := by simp only [List.length_cons] at hlt; omega
      obtain ⟨k, hk, hsub'⟩ := exists_eraseIdx_sublist hsub hlt'
      refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
      simpa only [List.eraseIdx_cons_succ] using List.Sublist.cons_cons a hsub'

private lemma l1_triangle {m : ℕ} (u v w : Fin m → ℝ) :
    l1 u w ≤ l1 u v + l1 v w := by
  dsimp only [l1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => abs_sub_le (u i) (v i) (w i)

private lemma l1_symm {m : ℕ} (u v : Fin m → ℝ) : l1 u v = l1 v u := by
  dsimp only [l1]
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

private lemma l1_embedList_sublist {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) {L₁ L₂ : List (Fin n)}, L₂.Nodup → L₂.length ≤ n → List.Sublist L₁ L₂ →
      L₂.length - L₁.length ≤ d →
      l1 (embedList n L₂) (embedList n L₁) ≤ 36 * harmonic n * ((L₂.length - L₁.length : ℕ) : ℝ)
  | 0, L₁, L₂, _, _, hsub, hd => by
      have hlen_le := List.Sublist.length_le hsub
      have heq_len : L₁.length = L₂.length := by omega
      have heq : L₁ = L₂ := List.Sublist.eq_of_length hsub heq_len
      subst heq
      simp only [l1, sub_self, abs_zero, Finset.sum_const_zero, Nat.sub_self, Nat.cast_zero,
        mul_zero, le_refl]
  | d + 1, L₁, L₂, hL2, hLn, hsub, hd => by
      by_cases heq_len : L₁.length = L₂.length
      · have heq : L₁ = L₂ := List.Sublist.eq_of_length hsub heq_len
        subst heq
        simp only [l1, sub_self, abs_zero, Finset.sum_const_zero, Nat.sub_self, Nat.cast_zero,
          mul_zero, le_refl]
      · have hlt_len : L₁.length < L₂.length :=
          lt_of_le_of_ne (List.Sublist.length_le hsub) heq_len
        obtain ⟨k, hk, hsub'⟩ := exists_eraseIdx_sublist hsub hlt_len
        have hlen' : (L₂.eraseIdx k).length = L₂.length - 1 :=
          List.length_eraseIdx_of_lt hk
        have hnodup' : (L₂.eraseIdx k).Nodup := hL2.eraseIdx k
        have hdel := embedList_eraseIdx hn hL2 hLn hk
        have ih := l1_embedList_sublist hn d hnodup' (by omega) hsub' (by omega)
        have hdiff_cast : ((L₂.length - L₁.length : ℕ) : ℝ) =
            ((L₂.eraseIdx k).length - L₁.length : ℕ) + 1 := by
          have : L₂.length - L₁.length = (L₂.eraseIdx k).length - L₁.length + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        calc l1 (embedList n L₂) (embedList n L₁)
            ≤ l1 (embedList n L₂) (embedList n (L₂.eraseIdx k)) +
                l1 (embedList n (L₂.eraseIdx k)) (embedList n L₁) := l1_triangle _ _ _
          _ ≤ 36 * harmonic n + 36 * harmonic n * (((L₂.eraseIdx k).length - L₁.length : ℕ) : ℝ) :=
              add_le_add hdel ih
          _ = 36 * harmonic n * ((L₂.length - L₁.length : ℕ) : ℝ) := by
              rw [hdiff_cast]; ring

private lemma reverse_pairwise_gt_sublist :
    ∀ (m : ℕ) (r : List ℕ), r.Pairwise (· > ·) → (∀ x ∈ r, x < m) →
      List.Sublist r (List.range m).reverse
  | 0, r, _, hlt => by
      cases r with
      | nil => exact List.Sublist.refl _
      | cons x xs => exfalso; exact Nat.not_lt_zero x (hlt x List.mem_cons_self)
  | m + 1, [], _, _ => List.nil_sublist _
  | m + 1, x :: xs, hpw, hlt => by
      rw [List.pairwise_cons] at hpw
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hx : x ≤ m := Nat.lt_succ_iff.mp (hlt x List.mem_cons_self)
      rcases lt_or_eq_of_le hx with hxm | hxm
      · exact List.Sublist.cons _ (reverse_pairwise_gt_sublist m (x :: xs)
          (List.pairwise_cons.mpr hpw) fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact hxm
            · exact lt_trans (hpw.1 y hmem) hxm)
      · rw [hxm]; rw [hxm] at hpw
        exact List.Sublist.cons_cons m
          (reverse_pairwise_gt_sublist m xs hpw.2 fun y hy => hpw.1 y hy)

private lemma pairwise_lt_sublist_range {m : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ x ∈ l, x < m) : List.Sublist l (List.range m) := by
  have hrev : l.reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact hl
  have hsub := reverse_pairwise_gt_sublist m l.reverse hrev fun x hx =>
    hlt x (List.mem_reverse.mp hx)
  rw [← List.reverse_reverse l, ← List.reverse_reverse (List.range m)]
  exact List.Sublist.reverse hsub

private lemma sublist_map_of_map_sublist_aux {α β : Type*} {f : α → β}
    (hf : Function.Injective f) :
    ∀ {l₁' l₂' : List β}, List.Sublist l₁' l₂' →
      ∀ {l₁ l₂ : List α}, l₁' = l₁.map f → l₂' = l₂.map f → List.Sublist l₁ l₂
  | _, _, List.Sublist.slnil, l₁, l₂, h1, h2 => by
      cases l₁ with
      | nil => cases l₂ with
        | nil => exact List.Sublist.slnil
        | cons _ _ => simp at h2
      | cons _ _ => simp at h1
  | _, _, List.Sublist.cons _ hrest, l₁, l₂, h1, h2 => by
      cases l₂ with
      | nil => simp at h2
      | cons b l₂' =>
          simp only [List.map_cons, List.cons.injEq] at h2
          exact List.Sublist.cons b (sublist_map_of_map_sublist_aux hf hrest h1 h2.2)
  | _, _, List.Sublist.cons_cons _ hrest, l₁, l₂, h1, h2 => by
      cases l₁ with
      | nil => simp at h1
      | cons a l₁' =>
          cases l₂ with
          | nil => simp at h2
          | cons b l₂' =>
              simp only [List.map_cons, List.cons.injEq] at h1 h2
              have hab : a = b := hf (h1.1.symm.trans h2.1)
              subst hab
              exact List.Sublist.cons_cons a (sublist_map_of_map_sublist_aux hf hrest h1.2 h2.2)

private lemma sublist_map_of_map_sublist {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₂ l₁ : List α} (h : List.Sublist (l₁.map f) (l₂.map f)) : List.Sublist l₁ l₂ :=
  sublist_map_of_map_sublist_aux hf h rfl rfl

private lemma pairwise_lt_finRange_sublist {n : ℕ} {A : List (Fin n)}
    (hA : A.Pairwise (· < ·)) : List.Sublist A (List.finRange n) := by
  have hmap : (A.map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hA.imp fun h => h
  have hfr_map : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  have hsub : List.Sublist (A.map Fin.val) ((List.finRange n).map Fin.val) := by
    rw [hfr_map]
    exact pairwise_lt_sublist_range hmap fun x hx => by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.isLt
  exact sublist_map_of_map_sublist Fin.val_injective hsub

private lemma expansion_bound {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    l1 (embed n σ) (embed n τ) ≤
      (72 * (1 / Real.log 2 + 1)) * Real.log (n : ℝ) * (ulam σ τ : ℝ) := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S : Finset (Fin n) => StrictMonoOn (fun i => τ.symm (σ i)) (↑S : Set (Fin n)))
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [StrictMonoOn]⟩⟩
  obtain ⟨S, hSF, hS_max⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter] at hSF
  have hmono : StrictMonoOn (fun i => τ.symm (σ i)) (↑S : Set (Fin n)) := hSF.2
  have hlcs : lcs σ τ = S.card := hS_max
  let Slist : List (Fin n) := (List.finRange n).filter (fun i => decide (i ∈ S))
  have hSlist_sub : List.Sublist Slist (List.finRange n) := List.filter_sublist
  have hSlist_len : Slist.length = S.card := by
    have hnd : Slist.Nodup := (List.nodup_finRange n).filter _
    have hmem : ∀ i : Fin n, i ∈ Slist ↔ i ∈ S := fun i => by
      simp only [Slist, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    rw [List.mem_toFinset, hmem]
  have hSlist_pw : Slist.Pairwise (· < ·) := by
    have hfr : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j _ hj hij
      simp only [List.getElem_finRange]
      exact hij
    exact hfr.sublist hSlist_sub
  let Z : List (Fin n) := Slist.map σ
  have hZ_len : Z.length = lcs σ τ := by rw [List.length_map, hSlist_len, ← hlcs]
  have hZ_sub_σ : List.Sublist Z ((List.finRange n).map σ) := hSlist_sub.map σ
  let A : List (Fin n) := Slist.map (fun i => τ.symm (σ i))
  have hA_pw : A.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij => ?_) hSlist_pw
    have hiS : i ∈ S := by
      simp only [Slist, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      exact hi
    have hjS : j ∈ S := by
      simp only [Slist, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      exact hj
    exact hmono hiS hjS hij
  have hA_sub : List.Sublist A (List.finRange n) := pairwise_lt_finRange_sublist hA_pw
  have hZ_eq_A : Z = A.map τ := by
    dsimp only [Z, A]
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, τ.apply_symm_apply]
  have hZ_sub_τ : List.Sublist Z ((List.finRange n).map τ) := by
    rw [hZ_eq_A]
    exact hA_sub.map τ
  let Lσ := (List.finRange n).map σ
  let Lτ := (List.finRange n).map τ
  have hLσ_nodup : Lσ.Nodup := (List.nodup_finRange n).map σ.injective
  have hLτ_nodup : Lτ.Nodup := (List.nodup_finRange n).map τ.injective
  have hLσ_len : Lσ.length = n := by simp only [Lσ, List.length_map, List.length_finRange]
  have hLτ_len : Lτ.length = n := by simp only [Lτ, List.length_map, List.length_finRange]
  have hn1 : 1 ≤ n := by omega
  have hb1 := l1_embedList_sublist hn1 n hLσ_nodup (by omega) hZ_sub_σ (by omega)
  have hb2 := l1_embedList_sublist hn1 n hLτ_nodup (by omega) hZ_sub_τ (by omega)
  rw [l1_symm] at hb2
  have htri := l1_triangle (embedList n Lσ) (embedList n Z) (embedList n Lτ)
  rw [embedList_ofFn σ] at htri hb1
  rw [embedList_ofFn τ] at htri hb2
  have hdiff_σ : Lσ.length - Z.length = ulam σ τ := by rw [hLσ_len, hZ_len]; rfl
  have hdiff_τ : Lτ.length - Z.length = ulam σ τ := by rw [hLτ_len, hZ_len]; rfl
  rw [hdiff_σ] at hb1
  rw [hdiff_τ] at hb2
  have hsum : l1 (embed n σ) (embed n τ) ≤ 72 * harmonic n * (ulam σ τ : ℝ) := by
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hone_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogN_ge
  have hharm : harmonic n ≤ (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
    have h1 := harmonic_le_one_add_log hn1
    have h2 : 1 ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
      have : (1 / Real.log 2) * Real.log (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := by ring
      linarith
    linarith
  calc l1 (embed n σ) (embed n τ)
      ≤ 72 * harmonic n * (ulam σ τ : ℝ) := hsum
    _ ≤ 72 * ((1 / Real.log 2 + 1) * Real.log (n : ℝ)) * (ulam σ τ : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hharm (by norm_num)) (Nat.cast_nonneg _)
    _ = (72 * (1 / Real.log 2 + 1)) * Real.log (n : ℝ) * (ulam σ τ : ℝ) := by ring

private noncomputable def lisFun {N : ℕ} (Q : Fin N → ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter
    (fun S : Finset (Fin N) => StrictMonoOn Q (↑S : Set (Fin N)))).sup Finset.card

private lemma lisFun_le {N : ℕ} (Q : Fin N → ℕ) : lisFun Q ≤ N := by
  classical
  dsimp only [lisFun]
  refine Finset.sup_le fun S _ => ?_
  exact le_trans (Finset.card_le_univ S) (by simp only [Fintype.card_fin, le_refl])

private lemma lcs_eq_lisFun {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    lcs σ τ = lisFun (fun i : Fin n => (τ.symm (σ i)).val) := by
  dsimp only [lcs, lisFun]
  congr 1

private noncomputable def padFun {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (i : Fin M) : ℕ :=
  if h : i.val < n then (τ.symm (σ ⟨i.val, h⟩)).val else i.val

private lemma padFun_inj {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    Function.Injective (padFun M σ τ) := by
  intro i j hij
  dsimp only [padFun] at hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte] at hij
    have heq : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ :=
      σ.injective (τ.symm.injective (Fin.ext hij))
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
  · simp only [hi, hj, ↓reduceDIte] at hij
    omega
  · simp only [hi, hj, ↓reduceDIte] at hij
    omega
  · simp only [hi, hj, ↓reduceDIte] at hij
    exact Fin.ext hij

private lemma ulam_eq_pad_gap {n M : ℕ} (σ τ : Equiv.Perm (Fin n)) (hnM : n ≤ M) :
    ulam σ τ = M - lisFun (padFun M σ τ) := by
  classical
  have hlcs_le : lcs σ τ ≤ n := by
    rw [lcs_eq_lisFun]
    exact lisFun_le _
  have h1 : lcs σ τ + (M - n) ≤ lisFun (padFun M σ τ) := by
    let F := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S : Finset (Fin n) => StrictMonoOn (fun i => τ.symm (σ i)) (↑S : Set (Fin n)))
    have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [StrictMonoOn]⟩⟩
    obtain ⟨S, hSF, hS_max⟩ := Finset.exists_mem_eq_sup F hne Finset.card
    rw [Finset.mem_filter] at hSF
    change lcs σ τ = S.card at hS_max
    let S_lo : Finset (Fin M) := S.image (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnM⟩)
    let S_hi : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => n ≤ i.val)
    let T : Finset (Fin M) := S_lo ∪ S_hi
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1
      rw [Finset.mem_filter] at hx2
      rcases hx1 with ⟨a, _, rfl⟩
      dsimp only [Fin.val_mk] at hx2
      have := a.isLt
      omega
    have hSlo_card : S_lo.card = S.card := by
      refine Finset.card_image_of_injective S fun a b h => ?_
      exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
    have hShi_card : S_hi.card = M - n := by
      have hbij : S_hi.card = (Finset.range (M - n)).card := by
        refine Finset.card_bij (fun i _ => i.val - n) (fun i hi => ?_)
          (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun d hd => ?_)
        · rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
        · rw [Finset.mem_filter] at hi₁ hi₂; ext; omega
        · rw [Finset.mem_range] at hd
          refine ⟨⟨n + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [Fin.val_mk]; omega⟩, by dsimp only [Fin.val_mk]; omega⟩
      simpa only [Finset.card_range] using hbij
    have hT_card : T.card = S.card + (M - n) := by
      rw [Finset.card_union_of_disjoint hdisj, hSlo_card, hShi_card]
    have hT_mono : StrictMonoOn (padFun M σ τ) (↑T : Set (Fin M)) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_union] at hi hj
      rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
      · rw [Finset.mem_image] at hi1 hj1
        rcases hi1 with ⟨a, ha, rfl⟩
        rcases hj1 with ⟨b, hb, rfl⟩
        dsimp only [padFun]
        simp only [a.isLt, b.isLt, ↓reduceDIte]
        have hab : a < b := hij
        exact hSF.2 ha hb hab
      · rw [Finset.mem_image] at hi1
        rw [Finset.mem_filter] at hj2
        rcases hi1 with ⟨a, _, rfl⟩
        dsimp only [padFun]
        simp only [a.isLt, not_lt.mpr hj2.2, ↓reduceDIte]
        exact lt_of_lt_of_le (τ.symm (σ a)).isLt hj2.2
      · rw [Finset.mem_filter] at hi2
        rw [Finset.mem_image] at hj1
        rcases hj1 with ⟨b, _, rfl⟩
        exfalso
        have hbi : i.val < b.val := hij
        have := b.isLt
        omega
      · rw [Finset.mem_filter] at hi2 hj2
        dsimp only [padFun]
        simp only [not_lt.mpr hi2.2, not_lt.mpr hj2.2, ↓reduceDIte]
        exact hij
    have hT_mem : T ∈ (Finset.univ : Finset (Finset (Fin M))).filter
        (fun U : Finset (Fin M) => StrictMonoOn (padFun M σ τ) (↑U : Set (Fin M))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_mono⟩
    rw [hS_max, ← hT_card]
    exact Finset.le_sup hT_mem
  have h2 : lisFun (padFun M σ τ) ≤ lcs σ τ + (M - n) := by
    dsimp only [lisFun]
    refine Finset.sup_le fun T hTF => ?_
    rw [Finset.mem_filter] at hTF
    let T_lo := T.filter (fun i : Fin M => i.val < n)
    let T_hi := T.filter (fun i : Fin M => n ≤ i.val)
    have hT_le : T.card ≤ T_lo.card + T_hi.card := by
      have hsub : T ⊆ T_lo ∪ T_hi := by
        intro x hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hxn : x.val < n
        · exact Or.inl ⟨hx, hxn⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hxn⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le T_lo T_hi)
    have hlo_le : T_lo.card ≤ lcs σ τ := by
      let S : Finset (Fin n) := Finset.univ.filter fun a =>
        ∃ h : a.val < M, (⟨a.val, h⟩ : Fin M) ∈ T_lo
      have hS_card : S.card = T_lo.card := by
        refine Finset.card_bij (fun a _ => ⟨a.val, lt_of_lt_of_le a.isLt hnM⟩)
          (fun a ha => ?_) (fun a₁ _ a₂ _ heq => ?_) (fun i hi => ?_)
        · rw [Finset.mem_filter] at ha
          rcases ha.2 with ⟨_, hi⟩
          exact hi
        · exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) heq)
        · rw [Finset.mem_filter] at hi
          refine ⟨⟨i.val, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, by
            rw [Finset.mem_filter]; exact hi⟩, rfl⟩
      have hS_mono : StrictMonoOn (fun i => τ.symm (σ i)) (↑S : Set (Fin n)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨haM, haT⟩
        rcases hb.2 with ⟨hbM, hbT⟩
        rw [Finset.mem_filter] at haT hbT
        have hmt := hTF.2 haT.1 hbT.1 (show (⟨a.val, haM⟩ : Fin M) < ⟨b.val, hbM⟩ from hab)
        dsimp only [padFun] at hmt
        simp only [a.isLt, b.isLt, ↓reduceDIte] at hmt
        exact hmt
      rw [← hS_card]
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_mono⟩)
    have hhi_le : T_hi.card ≤ M - n := by
      have hsub : T_hi ⊆ Finset.univ.filter (fun i : Fin M => n ≤ i.val) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcard : (Finset.univ.filter (fun i : Fin M => n ≤ i.val)).card = M - n := by
        have hbij : (Finset.univ.filter (fun i : Fin M => n ≤ i.val)).card =
            (Finset.range (M - n)).card := by
          refine Finset.card_bij (fun i _ => i.val - n) (fun i hi => ?_)
            (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun d hd => ?_)
          · rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
          · rw [Finset.mem_filter] at hi₁ hi₂; ext; omega
          · rw [Finset.mem_range] at hd
            refine ⟨⟨n + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [Fin.val_mk]; omega⟩, by dsimp only [Fin.val_mk]; omega⟩
        simpa only [Finset.card_range] using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    omega
  dsimp only [ulam]
  omega

private noncomputable def weight (d : ℕ) : ℝ :=
  6 / ((2 ^ Nat.log 2 d : ℕ) : ℝ)

private lemma weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  dsimp only [weight]
  positivity

private lemma weight_le_twelve_div {d : ℕ} (hd : 1 ≤ d) : weight d ≤ 12 / (d : ℝ) := by
  have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hltR : (d : ℝ) < 2 * ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by
    have : (d : ℝ) < ((2 ^ (Nat.log 2 d + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat] at this
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow_pos : (0 : ℝ) < ((2 ^ Nat.log 2 d : ℕ) : ℝ) := by positivity
  dsimp only [weight]
  rw [div_le_div_iff₀ hpow_pos hd_pos]
  linarith

private lemma half_weight_halved_le {i j : ℕ} (hij : i < j) (hdiv : i / 2 < j / 2) :
    (1 / 2 : ℝ) * weight (j / 2 - i / 2) ≤ weight (j - i) := by
  let d' := j / 2 - i / 2
  have hlt_d' : d' < 2 ^ (Nat.log 2 d' + 1) := Nat.lt_pow_succ_log_self (by norm_num) d'
  have hji_le : j - i ≤ 2 * d' + 1 := by omega
  have hji_lt : j - i < 2 ^ (Nat.log 2 d' + 2) := by
    have hpow : 2 ^ (Nat.log 2 d' + 2) = 2 * 2 ^ (Nat.log 2 d' + 1) := by
      rw [Nat.pow_succ]; ring
    omega
  have hlog : Nat.log 2 (j - i) ≤ Nat.log 2 d' + 1 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hji_lt)
  have hpow : ((2 ^ Nat.log 2 (j - i) : ℕ) : ℝ) ≤ 2 * ((2 ^ Nat.log 2 d' : ℕ) : ℝ) := by
    have hp : 2 ^ Nat.log 2 (j - i) ≤ 2 ^ (Nat.log 2 d' + 1) :=
      Nat.pow_le_pow_right (by norm_num) hlog
    have hR : ((2 ^ Nat.log 2 (j - i) : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 d' + 1) : ℕ) : ℝ) := by
      exact_mod_cast hp
    rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hR
    linarith
  dsimp only [weight]
  have hp1 : (0 : ℝ) < ((2 ^ Nat.log 2 (j - i) : ℕ) : ℝ) := by positivity
  rw [show (1 / 2 : ℝ) * (6 / ((2 ^ Nat.log 2 d' : ℕ) : ℝ)) =
      6 / (2 * ((2 ^ Nat.log 2 d' : ℕ) : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by norm_num) hp1 hpow

private def split0 {K : ℕ} (Q : Fin (2 * K) → ℕ) (c : Fin K → Bool) (t : Fin K) : ℕ :=
  Q ⟨2 * t.val + if c t then 1 else 0, by
    cases c t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private def split1 {K : ℕ} (Q : Fin (2 * K) → ℕ) (c : Fin K → Bool) (t : Fin K) : ℕ :=
  split0 Q (fun x => !(c x)) t

private lemma split0_inj {K : ℕ} {Q : Fin (2 * K) → ℕ} (hQ : Function.Injective Q)
    (c : Fin K → Bool) : Function.Injective (split0 Q c) := by
  intro t₁ t₂ heq
  have h1 := hQ heq
  have hv := congrArg Fin.val h1
  dsimp only [Fin.val_mk] at hv
  cases hc1 : c t₁ <;> cases hc2 : c t₂ <;>
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hv <;> exact Fin.ext (by omega)

private lemma split1_inj {K : ℕ} {Q : Fin (2 * K) → ℕ} (hQ : Function.Injective Q)
    (c : Fin K → Bool) : Function.Injective (split1 Q c) :=
  split0_inj hQ (fun x => !(c x))

private def descentSet {K : ℕ} (Q : Fin (2 * K) → ℕ) : Finset ℕ :=
  (Finset.range (2 * K - 1)).filter fun k =>
    if hk : k + 1 < 2 * K then Q ⟨k + 1, hk⟩ < Q ⟨k, by omega⟩ else False

private def pairPos {K : ℕ} (c : Fin K → Bool) (t : Fin K) (flip : Bool) : Fin (2 * K) :=
  ⟨2 * t.val + (if xor (c t) flip then 1 else 0), by
    cases xor (c t) flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private lemma pairPos_ge {K : ℕ} (c : Fin K → Bool) (t : Fin K) (flip : Bool) :
    2 * t.val ≤ (pairPos c t flip).val := by
  dsimp only [pairPos]; omega

private lemma pairPos_le {K : ℕ} (c : Fin K → Bool) (t : Fin K) (flip : Bool) :
    (pairPos c t flip).val ≤ 2 * t.val + 1 := by
  dsimp only [pairPos]
  cases xor (c t) flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma pairPos_val {K : ℕ} (c : Fin K → Bool) (t : Fin K) (flip : Bool) :
    (pairPos c t flip).val = 2 * t.val + (if xor (c t) flip then 1 else 0) := rfl

private lemma pairPos_inj_same {K : ℕ} (c : Fin K → Bool) (flip : Bool) :
    Function.Injective (fun t => pairPos c t flip) := by
  intro t₁ t₂ heq
  have h1 := pairPos_ge c t₁ flip; have h2 := pairPos_le c t₁ flip
  have h3 := pairPos_ge c t₂ flip; have h4 := pairPos_le c t₂ flip
  have hv : (pairPos c t₁ flip).val = (pairPos c t₂ flip).val := congrArg Fin.val heq
  exact Fin.ext (by omega)

private lemma pairPos_ne_diff {K : ℕ} (c : Fin K → Bool) (t₁ t₂ : Fin K) :
    pairPos c t₁ false ≠ pairPos c t₂ true := by
  intro heq
  have hv : (pairPos c t₁ false).val = (pairPos c t₂ true).val := congrArg Fin.val heq
  by_cases heqt : t₁ = t₂
  · subst heqt
    cases hc : c t₁
    · have h0 : xor false false = false := rfl
      have h1 : xor false true = true := rfl
      rw [pairPos_val, pairPos_val, hc, h0, h1] at hv
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      omega
    · have h0 : xor true false = true := rfl
      have h1 : xor true true = false := rfl
      rw [pairPos_val, pairPos_val, hc, h0, h1] at hv
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      omega
  · have h1 := pairPos_ge c t₁ false; have h2 := pairPos_le c t₁ false
    have h3 := pairPos_ge c t₂ true; have h4 := pairPos_le c t₂ true
    have hne : t₁.val ≠ t₂.val := Fin.val_ne_of_ne heqt
    omega

private lemma lis_split0_bound {K : ℕ} {Q : Fin (2 * K) → ℕ} (hQ : Function.Injective Q)
    (c : Fin K → Bool) :
    2 * lisFun (split0 Q c) ≤ lisFun Q + 3 * (descentSet Q).card := by
  classical
  let FA := (Finset.univ : Finset (Finset (Fin K))).filter
    (fun A : Finset (Fin K) => StrictMonoOn (split0 Q c) (↑A : Set (Fin K)))
  have hFA_ne : FA.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [StrictMonoOn]⟩⟩
  obtain ⟨A, hAF, hA_max⟩ := Finset.exists_mem_eq_sup FA hFA_ne Finset.card
  rw [Finset.mem_filter] at hAF
  have hA_mono : StrictMonoOn (split0 Q c) (↑A : Set (Fin K)) := hAF.2
  change lisFun (split0 Q c) = A.card at hA_max
  let tsList : List (Fin K) := (List.finRange K).filter (fun t => decide (t ∈ A))
  have hts_len : tsList.length = A.card := by
    have hnd : tsList.Nodup := (List.nodup_finRange K).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext t
    simp only [tsList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have hts_pw : tsList.Pairwise (· < ·) := by
    have hfr : (List.finRange K).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j _ hj hij
      simp only [List.getElem_finRange]
      exact hij
    exact hfr.sublist List.filter_sublist
  have hts_mono : StrictMono fun m : Fin tsList.length => tsList[m.val] :=
    fun m₁ m₂ hm => hts_pw.rel_get_of_lt hm
  have hts_memA : ∀ m : Fin tsList.length, tsList[m.val] ∈ A := fun m => by
    have hm := List.getElem_mem (l := tsList) m.isLt
    simp only [tsList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    exact hm
  let r := tsList.length
  let bad (m : Fin r) : Prop :=
    ∃ k ∈ descentSet Q,
      2 * (tsList[m.val]).val ≤ k ∧
        k < if h : m.val + 1 < r then 2 * (tsList[m.val + 1]).val else 2 * (tsList[m.val]).val + 1
  have hbad_card : (Finset.univ.filter bad).card ≤ (descentSet Q).card := by
    choose f hf_mem hf_lo hf_hi using fun m (hm : m ∈ Finset.univ.filter bad) =>
      (Finset.mem_filter.mp hm).2
    refine Finset.card_le_card_of_injOn
      (fun m => if hm : m ∈ Finset.univ.filter bad then f m hm else 0)
      (fun m hm => by
        have hm' := Finset.mem_coe.mp hm
        simp only [hm', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hf_mem m hm'))
      (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    have hm₁' := Finset.mem_coe.mp hm₁
    have hm₂' := Finset.mem_coe.mp hm₂
    simp only [hm₁', hm₂', ↓reduceDIte] at heq
    have hlo1 := hf_lo m₁ hm₁'; have hhi1 := hf_hi m₁ hm₁'
    have hlo2 := hf_lo m₂ hm₂'; have hhi2 := hf_hi m₂ hm₂'
    by_contra hne
    have hlt_or : m₁.val < m₂.val ∨ m₂.val < m₁.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have hm1r : m₁.val + 1 < r := by omega
      simp only [hm1r, ↓reduceDIte] at hhi1
      have hts_le : (tsList[m₁.val + 1]).val ≤ (tsList[m₂.val]).val := by
        by_cases heqm : m₁.val + 1 = m₂.val
        · simp only [heqm, le_refl]
        · exact le_of_lt (hts_mono (show (⟨m₁.val + 1, hm1r⟩ : Fin r) < m₂ by
            change m₁.val + 1 < m₂.val; omega))
      omega
    · have hm2r : m₂.val + 1 < r := by omega
      simp only [hm2r, ↓reduceDIte] at hhi2
      have hts_le : (tsList[m₂.val + 1]).val ≤ (tsList[m₁.val]).val := by
        by_cases heqm : m₂.val + 1 = m₁.val
        · simp only [heqm, le_refl]
        · exact le_of_lt (hts_mono (show (⟨m₂.val + 1, hm2r⟩ : Fin r) < m₁ by
            change m₂.val + 1 < m₁.val; omega))
      omega
  let aPos (m : Fin r) : Fin (2 * K) := pairPos c tsList[m.val] false
  let bPos (m : Fin r) : Fin (2 * K) := pairPos c tsList[m.val] true
  have ha_eq_split : ∀ m : Fin r, Q (aPos m) = split0 Q c tsList[m.val] := fun m => by
    congr 1
    apply Fin.ext
    dsimp only [aPos, pairPos, split0]
    have h0 : xor (c tsList[m.val]) false = c tsList[m.val] := by cases c tsList[m.val] <;> rfl
    rw [h0]
  let goodB (m : Fin r) : Prop :=
    ¬ bad m ∧ (∀ h0 : 0 < m.val, ¬ bad ⟨m.val - 1, by omega⟩) ∧
      (∀ h1 : m.val + 1 < r, ¬ bad ⟨m.val + 1, h1⟩)
  let S_a : Finset (Fin (2 * K)) := Finset.univ.image aPos
  let S_b : Finset (Fin (2 * K)) := (Finset.univ.filter goodB).image bPos
  have hSa_inj : Function.Injective aPos := by
    intro m₁ m₂ heq
    have hteq := pairPos_inj_same c false heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact absurd hteq (ne_of_lt (hts_mono hlt))
    · exact absurd hteq.symm (ne_of_lt (hts_mono hlt))
  have hSb_inj : Function.Injective bPos := by
    intro m₁ m₂ heq
    have hteq := pairPos_inj_same c true heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact absurd hteq (ne_of_lt (hts_mono hlt))
    · exact absurd hteq.symm (ne_of_lt (hts_mono hlt))
  have hSa_card : S_a.card = r := by
    rw [Finset.card_image_of_injective _ hSa_inj, Finset.card_fin]
  have hSb_card : S_b.card = (Finset.univ.filter goodB).card :=
    Finset.card_image_of_injective _ hSb_inj
  have hgoodB_card : r ≤ (Finset.univ.filter goodB).card + 3 * (Finset.univ.filter bad).card := by
    let notGood := Finset.univ.filter fun m : Fin r => ¬ goodB m
    let Bbad := Finset.univ.filter bad
    let cover : Finset (Fin r) :=
      Bbad ∪ Bbad.image (fun m => ⟨min (m.val + 1) (r - 1), by omega⟩) ∪
        Bbad.image (fun m => ⟨m.val - 1, by omega⟩)
    have hnotGood_sub : notGood ⊆ cover := by
      intro m hm
      rw [Finset.mem_filter] at hm
      have hng : bad m ∨ (∃ h0 : 0 < m.val, bad ⟨m.val - 1, by omega⟩) ∨
          (∃ h1 : m.val + 1 < r, bad ⟨m.val + 1, h1⟩) := by
        dsimp only [goodB] at hm
        by_contra hnone
        push Not at hnone
        exact hm.2 hnone
      rw [Finset.mem_union, Finset.mem_union]
      rcases hng with h | ⟨h0, h⟩ | ⟨h1, h⟩
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · refine Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨⟨m.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩))
        ext; dsimp only; omega
      · refine Or.inr (Finset.mem_image.mpr
          ⟨⟨m.val + 1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩)
        ext; dsimp only; omega
    have hcov_card : cover.card ≤ 3 * Bbad.card := by
      have h1 := Finset.card_union_le
        (Bbad ∪ Bbad.image (fun m : Fin r => ⟨min (m.val + 1) (r - 1), by omega⟩))
        (Bbad.image (fun m : Fin r => ⟨m.val - 1, by omega⟩))
      have h2 := Finset.card_union_le Bbad
        (Bbad.image (fun m : Fin r => ⟨min (m.val + 1) (r - 1), by omega⟩))
      have h3 := Finset.card_image_le (s := Bbad)
        (f := fun m : Fin r => (⟨min (m.val + 1) (r - 1), by omega⟩ : Fin r))
      have h4 := Finset.card_image_le (s := Bbad)
        (f := fun m : Fin r => (⟨m.val - 1, by omega⟩ : Fin r))
      change cover.card ≤ _ at h1
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) goodB
    rw [Finset.card_fin] at hpart
    have hle := Finset.card_le_card hnotGood_sub
    dsimp only [notGood, Bbad] at hcov_card hle
    omega
  have hdisj : Disjoint S_a S_b := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨m₁, _, rfl⟩
    rcases hx2 with ⟨m₂, _, heq⟩
    exact pairPos_ne_diff c tsList[m₁.val] tsList[m₂.val] heq.symm
  have hnot_bad_inc : ∀ (m : Fin r), ¬ bad m →
      ∀ i j, 2 * (tsList[m.val]).val ≤ i → i ≤ j →
        j ≤ (if h : m.val + 1 < r then
          2 * (tsList[m.val + 1]).val else 2 * (tsList[m.val]).val + 1) →
        ∀ (hi : i < 2 * K) (hj : j < 2 * K), Q ⟨i, hi⟩ ≤ Q ⟨j, hj⟩ := by
    intro m hnbad i j hi_lo hij hj_hi hi hj
    suffices hstep : ∀ d, ∀ i' j', i' + d = j' →
        2 * (tsList[m.val]).val ≤ i' →
        j' ≤ (if h : m.val + 1 < r then
          2 * (tsList[m.val + 1]).val else 2 * (tsList[m.val]).val + 1) →
        ∀ (hi' : i' < 2 * K) (hj' : j' < 2 * K), Q ⟨i', hi'⟩ ≤ Q ⟨j', hj'⟩ by
      exact hstep (j - i) i j (Nat.add_sub_cancel' hij) hi_lo hj_hi hi hj
    intro d
    induction d with
    | zero =>
        intro i' j' hadd _ _ hi' hj'
        have hij' : i' = j' := by omega
        subst hij'
        exact le_refl _
    | succ d' ih =>
        intro i' j' hadd hi_lo' hj_hi' hi' hj'
        have hk_lt : i' + 1 < 2 * K := by omega
        have hk_le : Q ⟨i', hi'⟩ ≤ Q ⟨i' + 1, hk_lt⟩ := by
          by_contra hnot
          have hgt := Nat.lt_of_not_le hnot
          have hupper_lt : i' < if h : m.val + 1 < r then 2 * (tsList[m.val + 1]).val else
              2 * (tsList[m.val]).val + 1 := by omega
          have hk_range : i' < 2 * K - 1 := by omega
          have hk_mem : i' ∈ descentSet Q := by
            rw [descentSet, Finset.mem_filter, Finset.mem_range]
            refine ⟨hk_range, ?_⟩
            simp only [hk_lt, ↓reduceDIte]
            exact hgt
          exact hnbad ⟨i', hk_mem, hi_lo', hupper_lt⟩
        exact le_trans hk_le (ih (i' + 1) j' (by omega) (by omega) hj_hi' hk_lt hj')
  have hnbad_pair_le : ∀ (m : Fin r), ¬ bad m →
      Q ⟨2 * (tsList[m.val]).val, by omega⟩ ≤ Q (aPos m) ∧
      Q (aPos m) ≤ Q ⟨2 * (tsList[m.val]).val + 1, by omega⟩ ∧
      Q ⟨2 * (tsList[m.val]).val, by omega⟩ ≤ Q (bPos m) ∧
      Q (bPos m) ≤ Q ⟨2 * (tsList[m.val]).val + 1, by omega⟩ := by
    intro m hm
    have htop : 2 * (tsList[m.val]).val + 1 ≤
        (if h : m.val + 1 < r then
          2 * (tsList[m.val + 1]).val else 2 * (tsList[m.val]).val + 1) := by
      split_ifs with h1
      · have := hts_mono (show m < ⟨m.val + 1, h1⟩ by change m.val < m.val + 1; omega)
        have hv := Fin.lt_def.mp this
        dsimp only at hv
        omega
      · exact le_refl _
    have ha1 := pairPos_ge c tsList[m.val] false
    have ha2 := pairPos_le c tsList[m.val] false
    have hb1 := pairPos_ge c tsList[m.val] true
    have hb2 := pairPos_le c tsList[m.val] true
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hnot_bad_inc m hm _ _ (le_refl _) ha1 (le_trans ha2 htop) _ _
    · exact hnot_bad_inc m hm _ _ ha1 ha2 htop _ _
    · exact hnot_bad_inc m hm _ _ (le_refl _) hb1 (le_trans hb2 htop) _ _
    · exact hnot_bad_inc m hm _ _ hb1 hb2 htop _ _
  have hnbad_bridge : ∀ (m₁ m₂ : Fin r), m₁.val + 1 = m₂.val → ¬ bad m₁ →
      Q ⟨2 * (tsList[m₁.val]).val + 1, by omega⟩ ≤ Q ⟨2 * (tsList[m₂.val]).val, by omega⟩ := by
    intro m₁ m₂ h12 hm
    have hm1 : m₁.val + 1 < r := by omega
    have htop : 2 * (tsList[m₂.val]).val ≤
        (if h : m₁.val + 1 < r then
          2 * (tsList[m₁.val + 1]).val else 2 * (tsList[m₁.val]).val + 1) := by
      simp only [hm1, ↓reduceDIte]
      have hts_eq : (tsList[m₁.val + 1]'hm1).val = (tsList[m₂.val]'m₂.isLt).val := by
        simp only [h12]
      exact le_of_eq (congrArg (2 * ·) hts_eq.symm)
    have hle : 2 * (tsList[m₁.val]).val + 1 ≤ 2 * (tsList[m₂.val]).val := by
      have := hts_mono (show m₁ < m₂ by change m₁.val < m₂.val; omega)
      have hv := Fin.lt_def.mp this
      dsimp only at hv
      omega
    exact hnot_bad_inc m₁ hm _ _ (by omega) hle htop _ _
  have ha_mono : ∀ m₁ m₂ : Fin r, m₁ ≤ m₂ → Q (aPos m₁) ≤ Q (aPos m₂) := by
    intro m₁ m₂ hm12
    rcases eq_or_lt_of_le hm12 with rfl | hlt
    · exact le_refl _
    · rw [ha_eq_split, ha_eq_split]
      exact le_of_lt (hA_mono (hts_memA m₁) (hts_memA m₂) (hts_mono hlt))
  have hm_lt_of_pos : ∀ {m₁ m₂ : Fin r} {f₁ f₂ : Bool},
      pairPos c tsList[m₁.val] f₁ < pairPos c tsList[m₂.val] f₂ → m₁ ≤ m₂ := by
    intro m₁ m₂ f₁ f₂ hlt
    by_contra hnot
    have hm21 : m₂ < m₁ := Nat.lt_of_not_le hnot
    have hts := Fin.lt_def.mp (hts_mono hm21)
    dsimp only at hts
    have h1 := pairPos_ge c tsList[m₁.val] f₁
    have h2 := pairPos_le c tsList[m₂.val] f₂
    omega
  have hS_mono : StrictMonoOn Q (↑(S_a ∪ S_b) : Set (Fin (2 * K))) := by
    intro x hx y hy hxy
    have hlt_or_eq : Q x < Q y ∨ Q x = Q y := by
      suffices hle : Q x ≤ Q y from lt_or_eq_of_le hle
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx hy
      have hx_cases : (∃ m : Fin r, x = aPos m) ∨ (∃ m : Fin r, goodB m ∧ x = bPos m) := by
        rcases hx with ⟨m, _, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨m, rfl⟩
        · exact Or.inr ⟨m, (Finset.mem_filter.mp hm).2, rfl⟩
      have hy_cases : (∃ m : Fin r, y = aPos m) ∨ (∃ m : Fin r, goodB m ∧ y = bPos m) := by
        rcases hy with ⟨m, _, rfl⟩ | ⟨m, hm, rfl⟩
        · exact Or.inl ⟨m, rfl⟩
        · exact Or.inr ⟨m, (Finset.mem_filter.mp hm).2, rfl⟩
      rcases hx_cases with ⟨m₁, rfl⟩ | ⟨m₁, hgm₁, rfl⟩ <;>
        rcases hy_cases with ⟨m₂, rfl⟩ | ⟨m₂, hgm₂, rfl⟩
      · exact ha_mono m₁ m₂ (hm_lt_of_pos hxy)
      · have hm12 := hm_lt_of_pos hxy
        rcases eq_or_lt_of_le hm12 with rfl | hlt12
        · have ha1 := pairPos_ge c tsList[m₁.val] false
          have hb2 := pairPos_le c tsList[m₁.val] true
          have htop : (bPos m₁).val ≤
              (if h : m₁.val + 1 < r then
                2 * (tsList[m₁.val + 1]).val else 2 * (tsList[m₁.val]).val + 1) := by
            split_ifs with h1
            · have := hts_mono (show m₁ < ⟨m₁.val + 1, h1⟩ by change m₁.val < m₁.val + 1; omega)
              have hv := Fin.lt_def.mp this
              dsimp only at hv
              have h2 : 2 * (tsList[m₁.val]).val + 1 ≤ 2 * (tsList[m₁.val + 1]).val := by linarith
              exact le_trans hb2 h2
            · exact hb2
          exact hnot_bad_inc m₁ hgm₂.1 _ _ ha1 (le_of_lt hxy) htop _ _
        · have h0 : 0 < m₂.val := by omega
          have hn1 := hgm₂.2.1 h0
          have hm1_le : m₁ ≤ ⟨m₂.val - 1, by omega⟩ := by change m₁.val ≤ m₂.val - 1; omega
          have hstep1 := ha_mono m₁ ⟨m₂.val - 1, by omega⟩ hm1_le
          have hstep2 := (hnbad_pair_le ⟨m₂.val - 1, by omega⟩ hn1).2.1
          have hstep3 := hnbad_bridge ⟨m₂.val - 1, by omega⟩ m₂ (by dsimp only; omega) hn1
          have hstep4 := (hnbad_pair_le m₂ hgm₂.1).2.2.1
          exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 hstep4))
      · have hm12 := hm_lt_of_pos hxy
        rcases eq_or_lt_of_le hm12 with rfl | hlt12
        · have hb1 := pairPos_ge c tsList[m₁.val] true
          have ha2 := pairPos_le c tsList[m₁.val] false
          have htop : (aPos m₁).val ≤
              (if h : m₁.val + 1 < r then
                2 * (tsList[m₁.val + 1]).val else 2 * (tsList[m₁.val]).val + 1) := by
            split_ifs with h1
            · have := hts_mono (show m₁ < ⟨m₁.val + 1, h1⟩ by change m₁.val < m₁.val + 1; omega)
              have hv := Fin.lt_def.mp this
              dsimp only at hv
              have h2 : 2 * (tsList[m₁.val]).val + 1 ≤ 2 * (tsList[m₁.val + 1]).val := by linarith
              exact le_trans ha2 h2
            · exact ha2
          exact hnot_bad_inc m₁ hgm₁.1 _ _ hb1 (le_of_lt hxy) htop _ _
        · have hm1r : m₁.val + 1 < r := by omega
          have hn1 := hgm₁.2.2 hm1r
          have hstep1 := (hnbad_pair_le m₁ hgm₁.1).2.2.2
          have hstep2 := hnbad_bridge m₁ ⟨m₁.val + 1, hm1r⟩ rfl hgm₁.1
          have hstep3 := (hnbad_pair_le ⟨m₁.val + 1, hm1r⟩ hn1).1
          have hstep4 := ha_mono ⟨m₁.val + 1, hm1r⟩ m₂ (by change m₁.val + 1 ≤ m₂.val; omega)
          exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 hstep4))
      · have hm12 := hm_lt_of_pos hxy
        have hm1lt : m₁ < m₂ := lt_of_le_of_ne hm12 fun heq => by
          subst heq; exact lt_irrefl _ hxy
        have hm1lt_v : m₁.val < m₂.val := hm1lt
        have hm1r : m₁.val + 1 < r := by omega
        have hn1 := hgm₁.2.2 hm1r
        have hstep1 := (hnbad_pair_le m₁ hgm₁.1).2.2.2
        have hstep2 := hnbad_bridge m₁ ⟨m₁.val + 1, hm1r⟩ rfl hgm₁.1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1lt_v) with hadj | hfar
        · have hm_eq : (⟨m₁.val + 1, hm1r⟩ : Fin r) = m₂ := Fin.ext hadj
          rw [hm_eq] at hstep2
          exact le_trans hstep1 (le_trans hstep2 (hnbad_pair_le m₂ hgm₂.1).2.2.1)
        · have hstep3 := (hnbad_pair_le ⟨m₁.val + 1, hm1r⟩ hn1).1
          have h0 : 0 < m₂.val := by omega
          have hn2 := hgm₂.2.1 h0
          have hstep4 := ha_mono ⟨m₁.val + 1, hm1r⟩ ⟨m₂.val - 1, by omega⟩
            (by change m₁.val + 1 ≤ m₂.val - 1; omega)
          have hstep5 := (hnbad_pair_le ⟨m₂.val - 1, by omega⟩ hn2).2.1
          have hstep6 := hnbad_bridge ⟨m₂.val - 1, by omega⟩ m₂ (by dsimp only; omega) hn2
          have hstep7 := (hnbad_pair_le m₂ hgm₂.1).2.2.1
          exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 (le_trans hstep4
            (le_trans hstep5 (le_trans hstep6 hstep7)))))
    rcases hlt_or_eq with hlt | heq
    · exact hlt
    · exfalso; exact ne_of_lt hxy (hQ heq)
  have hmem_F : (S_a ∪ S_b) ∈ (Finset.univ : Finset (Finset (Fin (2 * K)))).filter
      (fun S : Finset (Fin (2 * K)) => StrictMonoOn Q (↑S : Set (Fin (2 * K)))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_mono⟩
  have hle_lis : (S_a ∪ S_b).card ≤ lisFun Q := Finset.le_sup hmem_F
  rw [Finset.card_union_of_disjoint hdisj, hSa_card, hSb_card] at hle_lis
  omega

private lemma lis_split1_bound {K : ℕ} {Q : Fin (2 * K) → ℕ} (hQ : Function.Injective Q)
    (c : Fin K → Bool) :
    2 * lisFun (split1 Q c) ≤ lisFun Q + 3 * (descentSet Q).card :=
  lis_split0_bound hQ (fun x => !(c x))

private lemma lis_split_avg_bound {K : ℕ} {Q : Fin (2 * K) → ℕ} (hQ : Function.Injective Q)
    (c : Fin K → Bool) :
    2 * K - lisFun Q ≤ (K - lisFun (split0 Q c)) + (K - lisFun (split1 Q c)) +
      3 * (descentSet Q).card := by
  have h0 := lis_split0_bound hQ c
  have h1 := lis_split1_bound hQ c
  have hl0 := lisFun_le (split0 Q c)
  have hl1 := lisFun_le (split1 Q c)
  have hlQ := lisFun_le Q
  omega

private lemma sum_bool_two_coords {K : ℕ} {t s : Fin K} (hts : t ≠ s) (g : Bool → Bool → ℝ) :
    4 * ∑ c : Fin K → Bool, g (c t) (c s) =
      ((Fintype.card (Fin K → Bool) : ℕ) : ℝ) *
        (g false false + g false true + g true false + g true true) := by
  classical
  let fib (b₁ b₂ : Bool) : Finset (Fin K → Bool) :=
    Finset.univ.filter (fun c => c t = b₁ ∧ c s = b₂)
  let flip (b₁ b₂ : Bool) (c : Fin K → Bool) : Fin K → Bool := fun x =>
    if x = t then xor (c t) b₁ else if x = s then xor (c s) b₂ else c x
  have hfib_card : ∀ b₁ b₂ : Bool, (fib b₁ b₂).card = (fib false false).card := by
    intro b₁ b₂
    refine Finset.card_bij (fun c _ => flip b₁ b₂ c) (fun c hc => ?_)
      (fun c₁ _ c₂ _ heq => ?_) (fun c hc => ?_)
    · rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [flip]; simp only [↓reduceIte, hc.2.1]; cases b₁ <;> rfl
      · dsimp only [flip]; simp only [hts.symm, ↓reduceIte, hc.2.2]; cases b₂ <;> rfl
    · funext x
      have hx := congrFun heq x
      dsimp only [flip] at hx
      have hxor : ∀ a b₁ b₂ : Bool, xor a b₂ = xor b₁ b₂ → a = b₁ := by
        intro a b₁ b₂; cases a <;> cases b₁ <;> cases b₂ <;> decide
      by_cases hxt : x = t
      · subst hxt; simp only [↓reduceIte] at hx; exact hxor _ _ _ hx
      · by_cases hxs : x = s
        · subst hxs; simp only [hxt, ↓reduceIte] at hx; exact hxor _ _ _ hx
        · simp only [hxt, hxs, ↓reduceIte] at hx; exact hx
    · refine ⟨flip b₁ b₂ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · dsimp only [flip]; rw [Finset.mem_filter] at hc
        simp only [↓reduceIte, hc.2.1]; cases b₁ <;> rfl
      · dsimp only [flip]; rw [Finset.mem_filter] at hc
        simp only [hts.symm, ↓reduceIte, hc.2.2]; cases b₂ <;> rfl
      · funext x
        dsimp only [flip]
        by_cases hxt : x = t
        · subst hxt; simp only [↓reduceIte]; cases c x <;> cases b₁ <;> rfl
        · by_cases hxs : x = s
          · subst hxs; simp only [hxt, ↓reduceIte]; cases c x <;> cases b₂ <;> rfl
          · simp only [hxt, hxs, ↓reduceIte]
  have huniv_part : (Finset.univ : Finset (Fin K → Bool)) =
      fib false false ∪ fib false true ∪ fib true false ∪ fib true true := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, fib, Finset.mem_filter, true_and, true_iff]
    cases c t <;> cases c s <;> tauto
  have hdisj : ∀ b₁ b₂ b₁' b₂', (b₁, b₂) ≠ (b₁', b₂') → Disjoint (fib b₁ b₂) (fib b₁' b₂') := by
    intro b₁ b₂ b₁' b₂' hne
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  have hcard_sum : Fintype.card (Fin K → Bool) = 4 * (fib false false).card := by
    have hu : Fintype.card (Fin K → Bool) = (Finset.univ : Finset (Fin K → Bool)).card := rfl
    rw [hu, huniv_part]
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩, hdisj _ _ _ _ (by decide)⟩)]
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩)]
    rw [Finset.card_union_of_disjoint (hdisj _ _ _ _ (by decide))]
    rw [hfib_card false true, hfib_card true false, hfib_card true true]
    ring
  have hsum_split : ∑ c : Fin K → Bool, g (c t) (c s) =
      ∑ c ∈ fib false false, g (c t) (c s) + ∑ c ∈ fib false true, g (c t) (c s) +
        ∑ c ∈ fib true false, g (c t) (c s) + ∑ c ∈ fib true true, g (c t) (c s) := by
    rw [huniv_part]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩, hdisj _ _ _ _ (by decide)⟩)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj _ _ _ _ (by decide), hdisj _ _ _ _ (by decide)⟩)]
    rw [Finset.sum_union (hdisj _ _ _ _ (by decide))]
  have hfib_sum : ∀ b₁ b₂ : Bool,
      ∑ c ∈ fib b₁ b₂, g (c t) (c s) = ((fib false false).card : ℝ) * g b₁ b₂ := by
    intro b₁ b₂
    calc ∑ c ∈ fib b₁ b₂, g (c t) (c s)
        = ∑ _ ∈ fib b₁ b₂, g b₁ b₂ := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.mem_filter] at hc
            rw [hc.2.1, hc.2.2]
      _ = ((fib b₁ b₂).card : ℝ) * g b₁ b₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((fib false false).card : ℝ) * g b₁ b₂ := by rw [hfib_card b₁ b₂]
  rw [hsum_split, hfib_sum false false, hfib_sum false true, hfib_sum true false,
    hfib_sum true true, hcard_sum]
  push_cast
  ring

private def invPairs {N : ℕ} (Q : Fin N → ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2 ∧ Q p.2 < Q p.1

private lemma gap_le_sum_weight :
    ∀ (L : ℕ) (Q : Fin (2 ^ L) → ℕ), Function.Injective Q →
      ((2 ^ L : ℕ) : ℝ) - (lisFun Q : ℝ) ≤
        ∑ p ∈ invPairs Q, weight (p.2.val - p.1.val)
  | 0, Q, _ => by
      have h1 : 1 ≤ lisFun Q := by
        classical
        let S : Finset (Fin (2 ^ 0)) := Finset.univ
        have hS : StrictMonoOn Q (↑S : Set (Fin (2 ^ 0))) := fun a _ b _ hab => by omega
        have hmem : S ∈ (Finset.univ : Finset (Finset (Fin (2 ^ 0)))).filter
            (fun U : Finset (Fin (2 ^ 0)) => StrictMonoOn Q (↑U : Set (Fin (2 ^ 0)))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
        have hle := Finset.le_sup (f := Finset.card) hmem
        simp only [S, Finset.card_fin, Nat.pow_zero] at hle
        exact hle
      have h2 : lisFun Q ≤ 2 ^ 0 := lisFun_le Q
      have heq : lisFun Q = 1 := by omega
      have hpow0 : ((2 ^ 0 : ℕ) : ℝ) = 1 := by norm_num
      rw [hpow0, heq, Nat.cast_one, sub_self]
      exact Finset.sum_nonneg fun _ _ => weight_nonneg _
  | L + 1, Q, hQ => by
      classical
      let K := 2 ^ L
      have hpow : 2 ^ (L + 1) = 2 * K := by rw [Nat.pow_succ, Nat.mul_comm]
      let e : Fin (2 * K) ≃ Fin (2 ^ (L + 1)) := finCongr hpow.symm
      let Q' : Fin (2 * K) → ℕ := Q ∘ e
      have hQ' : Function.Injective Q' := hQ.comp e.injective
      have hlis_eq : lisFun Q' = lisFun Q := by
        dsimp only [lisFun]
        let fMap (S : Finset (Fin (2 * K))) : Finset (Fin (2 ^ (L + 1))) := S.image e
        have hsup1 : lisFun Q' ≤ lisFun Q := by
          refine Finset.sup_le fun S hSF => ?_
          rw [Finset.mem_filter] at hSF
          have hSm : StrictMonoOn Q (↑(fMap S) : Set (Fin (2 ^ (L + 1)))) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_image] at ha hb
            rcases ha with ⟨a', ha', rfl⟩
            rcases hb with ⟨b', hb', rfl⟩
            exact hSF.2 ha' hb' hab
          have hcard : (fMap S).card = S.card := Finset.card_image_of_injective _ e.injective
          rw [← hcard]
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSm⟩)
        have hsup2 : lisFun Q ≤ lisFun Q' := by
          refine Finset.sup_le fun T hTF => ?_
          rw [Finset.mem_filter] at hTF
          let S : Finset (Fin (2 * K)) := T.image e.symm
          have hSm : StrictMonoOn Q' (↑S : Set (Fin (2 * K))) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_image] at ha hb
            rcases ha with ⟨a', ha', rfl⟩
            rcases hb with ⟨b', hb', rfl⟩
            dsimp only [Q', Function.comp_apply]
            simp only [e.apply_symm_apply]
            exact hTF.2 ha' hb' hab
          have hcard : S.card = T.card := Finset.card_image_of_injective _ e.symm.injective
          rw [← hcard]
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSm⟩)
        exact le_antisymm hsup1 hsup2
      have hinv_eq : ∑ p ∈ invPairs Q', weight (p.2.val - p.1.val) =
          ∑ p ∈ invPairs Q, weight (p.2.val - p.1.val) := by
        refine Finset.sum_bij (fun p _ => (e p.1, e p.2)) (fun p hp => ?_)
          (fun p₁ _ p₂ _ heq => ?_) (fun q hq => ?_) (fun p _ => rfl)
        · rw [invPairs, Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp.2.1, hp.2.2⟩
        · exact Prod.ext (e.injective (congrArg Prod.fst heq))
            (e.injective (congrArg Prod.snd heq))
        · rw [invPairs, Finset.mem_filter] at hq
          refine ⟨(e.symm q.1, e.symm q.2), ?_, by ext <;> simp⟩
          rw [invPairs, Finset.mem_filter]
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hq.2.1, hq.2.2⟩
      have hcast_eq : ((2 ^ (L + 1) : ℕ) : ℝ) - (lisFun Q : ℝ) =
          ((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ) := by
        rw [hlis_eq]
        exact congrArg (fun m : ℕ => (m : ℝ) - (lisFun Q : ℝ)) hpow
      rw [hcast_eq, ← hinv_eq]
      let N_c := Fintype.card (Fin K → Bool)
      have hNc_pos : (0 : ℝ) < (N_c : ℝ) := by positivity
      have hsum_c : (N_c : ℝ) * (((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ)) ≤
          ∑ c : Fin K → Bool,
            (((K : ℝ) - (lisFun (split0 Q' c) : ℝ)) + ((K : ℝ) - (lisFun (split1 Q' c) : ℝ))) +
          (N_c : ℝ) * (3 * ((descentSet Q').card : ℝ)) := by
        calc (N_c : ℝ) * (((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ))
            = ∑ _ : Fin K → Bool, (((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ c : Fin K → Bool,
                ((((K : ℝ) - (lisFun (split0 Q' c) : ℝ)) +
                  ((K : ℝ) - (lisFun (split1 Q' c) : ℝ))) + 3 * ((descentSet Q').card : ℝ)) := by
                refine Finset.sum_le_sum fun c _ => ?_
                have hnat := lis_split_avg_bound hQ' c
                have hR : ((2 * K - lisFun Q' : ℕ) : ℝ) ≤
                    ((K - lisFun (split0 Q' c) + (K - lisFun (split1 Q' c)) +
                      3 * (descentSet Q').card : ℕ) : ℝ) := by exact_mod_cast hnat
                have hlQ := lisFun_le Q'
                have hl0 := lisFun_le (split0 Q' c)
                have hl1 := lisFun_le (split1 Q' c)
                rw [Nat.cast_sub hlQ, Nat.cast_add, Nat.cast_add, Nat.cast_sub hl0,
                  Nat.cast_sub hl1] at hR
                have h3 : ((3 * (descentSet Q').card : ℕ) : ℝ) =
                    3 * ((descentSet Q').card : ℝ) := by
                  push_cast; rfl
                rw [h3] at hR
                exact hR
          _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      let allPairs := (Finset.univ ×ˢ Finset.univ).filter fun q : Fin K × Fin K => q.1 < q.2
      have hih_sum : ∑ c : Fin K → Bool,
            (((K : ℝ) - (lisFun (split0 Q' c) : ℝ)) + ((K : ℝ) - (lisFun (split1 Q' c) : ℝ))) ≤
          ∑ c : Fin K → Bool,
            (∑ q ∈ allPairs,
              ((if split0 Q' c q.2 < split0 Q' c q.1 then weight (q.2.val - q.1.val) else 0) +
               (if split1 Q' c q.2 < split1 Q' c q.1 then weight (q.2.val - q.1.val) else 0))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have ih0 := gap_le_sum_weight L (split0 Q' c) (split0_inj hQ' c)
        have ih1 := gap_le_sum_weight L (split1 Q' c) (split1_inj hQ' c)
        have hrew0 : ∑ p ∈ invPairs (split0 Q' c), weight (p.2.val - p.1.val) =
            ∑ q ∈ allPairs,
              (if split0 Q' c q.2 < split0 Q' c q.1 then weight (q.2.val - q.1.val) else 0) := by
          dsimp only [invPairs, allPairs]
          rw [Finset.sum_filter (s := Finset.univ ×ˢ Finset.univ),
            Finset.sum_filter (s := Finset.univ ×ˢ Finset.univ)]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h1 : q.1 < q.2 <;> by_cases h2 : split0 Q' c q.2 < split0 Q' c q.1 <;>
            simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
        have hrew1 : ∑ p ∈ invPairs (split1 Q' c), weight (p.2.val - p.1.val) =
            ∑ q ∈ allPairs,
              (if split1 Q' c q.2 < split1 Q' c q.1 then weight (q.2.val - q.1.val) else 0) := by
          dsimp only [invPairs, allPairs]
          rw [Finset.sum_filter (s := Finset.univ ×ˢ Finset.univ),
            Finset.sum_filter (s := Finset.univ ×ˢ Finset.univ)]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h1 : q.1 < q.2 <;> by_cases h2 : split1 Q' c q.2 < split1 Q' c q.1 <;>
            simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
        rw [Finset.sum_add_distrib, ← hrew0, ← hrew1]
        exact add_le_add ih0 ih1
      have hswap : (∑ c : Fin K → Bool, ∑ q ∈ allPairs,
            ((if split0 Q' c q.2 < split0 Q' c q.1 then weight (q.2.val - q.1.val) else 0) +
             (if split1 Q' c q.2 < split1 Q' c q.1 then weight (q.2.val - q.1.val) else 0))) =
          (N_c : ℝ) * ∑ q ∈ allPairs, (1 / 2 : ℝ) * weight (q.2.val - q.1.val) *
            ((if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_filter] at hq
        have hts : q.1 ≠ q.2 := ne_of_lt hq.2
        let g (b₁ b₂ : Bool) : ℝ :=
          (if Q' ⟨2 * q.2.val + if b₂ then 1 else 0, by split_ifs <;> omega⟩ <
              Q' ⟨2 * q.1.val + if b₁ then 1 else 0, by split_ifs <;> omega⟩
            then weight (q.2.val - q.1.val) else 0) +
          (if Q' ⟨2 * q.2.val + if !b₂ then 1 else 0, by split_ifs <;> omega⟩ <
              Q' ⟨2 * q.1.val + if !b₁ then 1 else 0, by split_ifs <;> omega⟩
            then weight (q.2.val - q.1.val) else 0)
        have hrew_g : (fun c : Fin K → Bool =>
            (if split0 Q' c q.2 < split0 Q' c q.1 then weight (q.2.val - q.1.val) else 0) +
            (if split1 Q' c q.2 < split1 Q' c q.1 then weight (q.2.val - q.1.val) else 0)) =
            fun c => g (c q.1) (c q.2) := by
          funext c
          dsimp only [g, split0, split1]
          rfl
        have hfib := sum_bool_two_coords hts g
        have hsum_g : g false false + g false true + g true false + g true true =
            2 * weight (q.2.val - q.1.val) *
              ((if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
               (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                  Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
               (if Q' ⟨2 * q.2.val, by omega⟩ <
                  Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0) +
               (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                  Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0)) := by
          have hiw : ∀ (P : Prop) [Decidable P],
              (if P then weight (q.2.val - q.1.val) else 0) =
              weight (q.2.val - q.1.val) * (if P then (1 : ℝ) else 0) := fun P _ => by
            split_ifs <;> ring
          dsimp only [g]
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, hiw]
          ring
        rw [hrew_g]
        apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
        rw [hfib]
        dsimp only [N_c]
        rw [hsum_g]
        ring
      have hcross_sum :
          ∑ q ∈ allPairs, (1 / 2 : ℝ) * weight (q.2.val - q.1.val) *
            ((if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0)) =
          ∑ p ∈ invPairs Q',
            if p.1.val / 2 < p.2.val / 2 then
              (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) else 0 := by
        let fPart (q : Fin K × Fin K) : ℝ :=
          (if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then
            (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
          (if Q' ⟨2 * q.2.val + 1, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then
            (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
          (if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val + 1, by omega⟩ then
            (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
          (if Q' ⟨2 * q.2.val + 1, by omega⟩ < Q' ⟨2 * q.1.val + 1, by omega⟩ then
            (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0)
        have hfp : ∑ q ∈ allPairs, (1 / 2 : ℝ) * weight (q.2.val - q.1.val) *
            ((if Q' ⟨2 * q.2.val, by omega⟩ < Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0) +
             (if Q' ⟨2 * q.2.val + 1, by omega⟩ <
                Q' ⟨2 * q.1.val + 1, by omega⟩ then (1 : ℝ) else 0)) =
            ∑ q ∈ allPairs, fPart q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [fPart]; split_ifs <;> ring
        rw [hfp]
        let P00 := (invPairs Q').filter fun p =>
          p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = 0 ∧ p.2.val % 2 = 0
        let P01 := (invPairs Q').filter fun p =>
          p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = 0 ∧ p.2.val % 2 = 1
        let P10 := (invPairs Q').filter fun p =>
          p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = 1 ∧ p.2.val % 2 = 0
        let P11 := (invPairs Q').filter fun p =>
          p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = 1 ∧ p.2.val % 2 = 1
        have hbij_piece : ∀ (a b : ℕ) (ha : a < 2) (hb : b < 2),
            (∑ q ∈ allPairs, if Q' ⟨2 * q.2.val + b, by omega⟩ < Q' ⟨2 * q.1.val + a, by omega⟩ then
              (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) =
            ∑ p ∈ (invPairs Q').filter (fun p =>
                p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = a ∧ p.2.val % 2 = b),
              (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) := by
          intro a b ha hb
          rw [← Finset.sum_filter]
          refine Finset.sum_bij
            (fun q _ => (⟨2 * q.1.val + a, by omega⟩, ⟨2 * q.2.val + b, by omega⟩))
            (fun q hq => ?_) (fun q₁ _ q₂ _ heq => ?_) (fun p hp => ?_) (fun q _ => ?_)
          · rw [Finset.mem_filter, Finset.mem_filter] at hq
            rcases hq with ⟨⟨_, hq12⟩, hQlt⟩
            rw [Finset.mem_filter, invPairs, Finset.mem_filter]
            refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              by change 2 * q.1.val + a < 2 * q.2.val + b; omega, hQlt⟩,
              by change (2 * q.1.val + a) / 2 < (2 * q.2.val + b) / 2; omega,
              by change (2 * q.1.val + a) % 2 = a; omega,
              by change (2 * q.2.val + b) % 2 = b; omega⟩
          · have hv1 := congrArg (fun p : Fin (2 * K) × Fin (2 * K) => p.1.val) heq
            have hv2 := congrArg (fun p : Fin (2 * K) × Fin (2 * K) => p.2.val) heq
            dsimp only at hv1 hv2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · rw [Finset.mem_filter, invPairs, Finset.mem_filter] at hp
            rcases hp with ⟨⟨_, _, hQlt⟩, hdiv, hma, hmb⟩
            refine ⟨(⟨p.1.val / 2, by omega⟩, ⟨p.2.val / 2, by omega⟩), ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_filter]
              refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdiv⟩, ?_⟩
              have h1eq : (⟨2 * (p.1.val / 2) + a, by omega⟩ : Fin (2 * K)) = p.1 :=
                Fin.ext (by dsimp only; omega)
              have h2eq : (⟨2 * (p.2.val / 2) + b, by omega⟩ : Fin (2 * K)) = p.2 :=
                Fin.ext (by dsimp only; omega)
              rw [h1eq, h2eq]
              exact hQlt
            · ext <;> dsimp only <;> omega
          · dsimp only
            have h1 : (2 * q.1.val + a) / 2 = q.1.val := by omega
            have h2 : (2 * q.2.val + b) / 2 = q.2.val := by omega
            rw [h1, h2]
        have hfpart_sum : ∑ q ∈ allPairs, fPart q =
            ∑ p ∈ P00, (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) +
            ∑ p ∈ P01, (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) +
            ∑ p ∈ P10, (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) +
            ∑ p ∈ P11, (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) := by
          have hs : ∀ q, fPart q =
              (if Q' ⟨2 * q.2.val + 0, by omega⟩ < Q' ⟨2 * q.1.val + 0, by omega⟩ then
                (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
              (if Q' ⟨2 * q.2.val + 1, by omega⟩ < Q' ⟨2 * q.1.val + 0, by omega⟩ then
                (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
              (if Q' ⟨2 * q.2.val + 0, by omega⟩ < Q' ⟨2 * q.1.val + 1, by omega⟩ then
                (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) +
              (if Q' ⟨2 * q.2.val + 1, by omega⟩ < Q' ⟨2 * q.1.val + 1, by omega⟩ then
                (1 / 2 : ℝ) * weight (q.2.val - q.1.val) else 0) := fun q => by
            dsimp only [fPart, Nat.add_zero]
          simp only [hs, Finset.sum_add_distrib]
          rw [hbij_piece 0 0 (by omega) (by omega), hbij_piece 0 1 (by omega) (by omega),
            hbij_piece 1 0 (by omega) (by omega), hbij_piece 1 1 (by omega) (by omega)]
        rw [hfpart_sum]
        have hP_part : (invPairs Q').filter (fun p => p.1.val / 2 < p.2.val / 2) =
            P00 ∪ P01 ∪ P10 ∪ P11 := by
          ext p
          simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter]
          have hmod : ∀ x : ℕ, x % 2 = 0 ∨ x % 2 = 1 := fun x => by omega
          constructor
          · rintro ⟨hi, hd⟩
            rcases hmod p.1.val with h1 | h1 <;> rcases hmod p.2.val with h2 | h2
            · exact Or.inl (Or.inl (Or.inl ⟨hi, hd, h1, h2⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hi, hd, h1, h2⟩))
            · exact Or.inl (Or.inr ⟨hi, hd, h1, h2⟩)
            · exact Or.inr ⟨hi, hd, h1, h2⟩
          · rintro (((⟨hi, hd, _, _⟩ | ⟨hi, hd, _, _⟩) | ⟨hi, hd, _, _⟩) | ⟨hi, hd, _, _⟩) <;>
              exact ⟨hi, hd⟩
        have hP_disj : ∀ a b a' b', (a, b) ≠ (a', b') →
            Disjoint
              ((invPairs Q').filter fun p =>
                p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = a ∧ p.2.val % 2 = b)
              ((invPairs Q').filter fun p =>
                p.1.val / 2 < p.2.val / 2 ∧ p.1.val % 2 = a' ∧ p.2.val % 2 = b') := by
          intro a b a' b' hne
          rw [Finset.disjoint_left]
          intro p h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))
        rw [← Finset.sum_filter, hP_part]
        rw [Finset.sum_union (by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
          exact ⟨⟨hP_disj 0 0 1 1 (by decide), hP_disj 0 1 1 1 (by decide)⟩,
            hP_disj 1 0 1 1 (by decide)⟩)]
        rw [Finset.sum_union (by
          rw [Finset.disjoint_union_left]
          exact ⟨hP_disj 0 0 1 0 (by decide), hP_disj 0 1 1 0 (by decide)⟩)]
        rw [Finset.sum_union (hP_disj 0 0 0 1 (by decide))]
      have hdesc_le : 3 * ((descentSet Q').card : ℝ) ≤
          ∑ p ∈ invPairs Q', if p.2.val = p.1.val + 1 then (3 : ℝ) else 0 := by
        rw [← Finset.sum_filter (s := invPairs Q')]
        have hcard_le : (descentSet Q').card ≤
            ((invPairs Q').filter fun p => p.2.val = p.1.val + 1).card := by
          have hK_pos : 0 < 2 * K := by positivity
          refine Finset.card_le_card_of_injOn
            (fun k => (⟨k % (2 * K), Nat.mod_lt _ hK_pos⟩,
              ⟨(k + 1) % (2 * K), Nat.mod_lt _ hK_pos⟩))
            (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
          · rw [Finset.mem_coe, descentSet, Finset.mem_filter, Finset.mem_range] at hk
            rcases hk with ⟨hk1, hk2⟩
            have hk_lt : k + 1 < 2 * K := by omega
            simp only [hk_lt, ↓reduceDIte] at hk2
            have hmk1 : k % (2 * K) = k := Nat.mod_eq_of_lt (by omega)
            have hmk2 : (k + 1) % (2 * K) = k + 1 := Nat.mod_eq_of_lt hk_lt
            have h1eq : (⟨k % (2 * K), Nat.mod_lt _ hK_pos⟩ : Fin (2 * K)) =
                ⟨k, by omega⟩ := Fin.ext hmk1
            have h2eq : (⟨(k + 1) % (2 * K), Nat.mod_lt _ hK_pos⟩ : Fin (2 * K)) =
                ⟨k + 1, hk_lt⟩ := Fin.ext hmk2
            dsimp only
            rw [h1eq, h2eq]
            rw [Finset.mem_coe, Finset.mem_filter, invPairs, Finset.mem_filter]
            refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              by change k < k + 1; omega, hk2⟩, by change k + 1 = k + 1; rfl⟩
          · rw [Finset.mem_coe, descentSet, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            have hv := congrArg (fun p : Fin (2 * K) × Fin (2 * K) => p.1.val) heq
            dsimp only at hv
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
            exact hv
        calc 3 * ((descentSet Q').card : ℝ)
            ≤ 3 * (((invPairs Q').filter fun p => p.2.val = p.1.val + 1).card : ℝ) := by
                exact_mod_cast Nat.mul_le_mul_left 3 hcard_le
          _ = ∑ _ ∈ (invPairs Q').filter fun p => p.2.val = p.1.val + 1, (3 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hpointwise : ∀ p ∈ invPairs Q',
          (if p.1.val / 2 < p.2.val / 2 then
            (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) else 0) +
          (if p.2.val = p.1.val + 1 then (3 : ℝ) else 0) ≤
          weight (p.2.val - p.1.val) := by
        intro p hp
        rw [invPairs, Finset.mem_filter] at hp
        have hp12 : p.1.val < p.2.val := hp.2.1
        by_cases hadj : p.2.val = p.1.val + 1
        · simp only [hadj, Nat.add_sub_cancel_left, ↓reduceIte]
          have hw1 : weight 1 = 6 := by simp [weight]
          by_cases hdiv : p.1.val / 2 < (p.1.val + 1) / 2
          · simp only [hdiv, ↓reduceIte]
            have hdif : (p.1.val + 1) / 2 - p.1.val / 2 = 1 := by omega
            rw [hdif, hw1]; norm_num
          · simp only [hdiv, ↓reduceIte, zero_add]; rw [hw1]; norm_num
        · simp only [hadj, ↓reduceIte, add_zero]
          by_cases hdiv : p.1.val / 2 < p.2.val / 2
          · simp only [hdiv, ↓reduceIte]
            exact half_weight_halved_le hp12 hdiv
          · simp only [hdiv, ↓reduceIte]
            exact weight_nonneg _
      have htotal_Nc : (N_c : ℝ) * (((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ)) ≤
          (N_c : ℝ) * ∑ p ∈ invPairs Q', weight (p.2.val - p.1.val) := by
        calc (N_c : ℝ) * (((2 * K : ℕ) : ℝ) - (lisFun Q' : ℝ))
            ≤ ∑ c : Fin K → Bool,
                (((K : ℝ) - (lisFun (split0 Q' c) : ℝ)) + ((K : ℝ) - (lisFun (split1 Q' c) : ℝ))) +
              (N_c : ℝ) * (3 * ((descentSet Q').card : ℝ)) := hsum_c
          _ ≤ (N_c : ℝ) * (∑ p ∈ invPairs Q',
                if p.1.val / 2 < p.2.val / 2 then
                  (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) else 0) +
              (N_c : ℝ) * ∑ p ∈ invPairs Q', (if p.2.val = p.1.val + 1 then (3 : ℝ) else 0) := by
                have hA := le_trans hih_sum (le_of_eq (hswap.trans (congrArg _ hcross_sum)))
                have hB := mul_le_mul_of_nonneg_left hdesc_le (le_of_lt hNc_pos)
                exact add_le_add hA hB
          _ = (N_c : ℝ) * ∑ p ∈ invPairs Q',
                ((if p.1.val / 2 < p.2.val / 2 then
                  (1 / 2 : ℝ) * weight (p.2.val / 2 - p.1.val / 2) else 0) +
                 (if p.2.val = p.1.val + 1 then (3 : ℝ) else 0)) := by
                rw [← mul_add, ← Finset.sum_add_distrib]
          _ ≤ (N_c : ℝ) * ∑ p ∈ invPairs Q', weight (p.2.val - p.1.val) := by
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpointwise) (le_of_lt hNc_pos)
      exact le_of_mul_le_mul_left htotal_Nc hNc_pos

private lemma contraction_bound {n : ℕ} (hn : 1 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    (ulam σ τ : ℝ) ≤ l1 (embed n σ) (embed n τ) := by
  let L := Nat.clog 2 n
  let M := 2 ^ L
  have hnM : n ≤ M := Nat.le_pow_clog (by norm_num) n
  let Q := padFun M σ τ
  have hQ_inj : Function.Injective Q := padFun_inj M σ τ
  have hulam : ulam σ τ = M - lisFun Q := ulam_eq_pad_gap σ τ hnM
  have hgap : (ulam σ τ : ℝ) ≤ ∑ p ∈ invPairs Q, weight (p.2.val - p.1.val) := by
    have h1 := gap_le_sum_weight L Q hQ_inj
    have hle := lisFun_le Q
    rw [hulam, Nat.cast_sub hle]
    exact h1
  have hw_le : ∑ p ∈ invPairs Q, weight (p.2.val - p.1.val) ≤
      ∑ p ∈ invPairs Q, 12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [invPairs, Finset.mem_filter] at hp
    have h12 : 1 ≤ p.2.val - p.1.val := by
      have : p.1.val < p.2.val := hp.2.1
      omega
    have heq : ((p.2.val - p.1.val : ℕ) : ℝ) = (p.2.val : ℝ) - (p.1.val : ℝ) :=
      Nat.cast_sub (le_of_lt hp.2.1)
    rw [← heq]
    exact weight_le_twelve_div h12
  have hinv_n : ∀ p ∈ invPairs Q, ∃ (h2 : p.2.val < n) (h1 : p.1.val < n),
      τ.symm (σ ⟨p.2.val, h2⟩) < τ.symm (σ ⟨p.1.val, h1⟩) := by
    intro p hp
    rw [invPairs, Finset.mem_filter] at hp
    rcases hp with ⟨_, hp12, hQgt⟩
    have hp2_lt : p.2.val < n := by
      by_contra hnot
      dsimp only [Q, padFun] at hQgt
      simp only [hnot, ↓reduceDIte] at hQgt
      by_cases hp1_lt : p.1.val < n
      · simp only [hp1_lt, ↓reduceDIte] at hQgt
        omega
      · simp only [hp1_lt, ↓reduceDIte] at hQgt
        have : p.1.val < p.2.val := hp12
        omega
    have hp1_lt : p.1.val < n := lt_trans hp12 hp2_lt
    dsimp only [Q, padFun] at hQgt
    simp only [hp1_lt, hp2_lt, ↓reduceDIte] at hQgt
    exact ⟨hp2_lt, hp1_lt, hQgt⟩
  let toCoord (p : Fin M × Fin M) (hp : p ∈ invPairs Q) : Fin (n * n) :=
    let hinfo := hinv_n p hp
    let u := σ ⟨p.1.val, hinfo.2.1⟩
    let v := σ ⟨p.2.val, hinfo.1⟩
    ⟨min u.val v.val * n + max u.val v.val, by
      have hmax : max u.val v.val < n := by omega
      have hmin : min u.val v.val + 1 ≤ n := by omega
      nlinarith⟩
  have hcoord_inj : ∀ p₁ hp₁ p₂ hp₂, toCoord p₁ hp₁ = toCoord p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [toCoord] at hv
    have h1 := hinv_n p₁ hp₁; have h2 := hinv_n p₂ hp₂
    let u₁ := σ ⟨p₁.1.val, h1.2.1⟩; let v₁ := σ ⟨p₁.2.val, h1.1⟩
    let u₂ := σ ⟨p₂.1.val, h2.2.1⟩; let v₂ := σ ⟨p₂.2.val, h2.1⟩
    have hmax1 : max u₁.val v₁.val < n := by omega
    have hmax2 : max u₂.val v₂.val < n := by omega
    have hdiv1 : (min u₁.val v₁.val * n + max u₁.val v₁.val) / n = min u₁.val v₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax1, Nat.zero_add]
    have hdiv2 : (min u₂.val v₂.val * n + max u₂.val v₂.val) / n = min u₂.val v₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax2, Nat.zero_add]
    have hmod1 : (min u₁.val v₁.val * n + max u₁.val v₁.val) % n = max u₁.val v₁.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax1]
    have hmod2 : (min u₂.val v₂.val * n + max u₂.val v₂.val) % n = max u₂.val v₂.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax2]
    have hmin_eq : min u₁.val v₁.val = min u₂.val v₂.val := by
      have := congrArg (· / n) hv
      rw [hdiv1, hdiv2] at this
      exact this
    have hmax_eq : max u₁.val v₁.val = max u₂.val v₂.val := by
      have := congrArg (· % n) hv
      rw [hmod1, hmod2] at this
      exact this
    have hset : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hu1_in : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
      rw [← hset]; exact Finset.mem_insert_self _ _
    have hv1_in : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
      rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in hv1_in
    have hp1_12 : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2.1
    have hp2_12 : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2.1
    have hu1_eq : ∀ {a b}, σ a = σ b → a = b := fun h => σ.injective h
    rcases hu1_in with hu | hu <;> rcases hv1_in with hv | hv
    · have h1' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hu)
      have h2' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hv)
      dsimp only [Fin.val_mk] at h1' h2'; omega
    · have h1' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hu)
      have h2' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hv)
      dsimp only [Fin.val_mk] at h1' h2'
      exact Prod.ext (Fin.ext h1') (Fin.ext h2')
    · have h1' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hu)
      have h2' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hv)
      dsimp only [Fin.val_mk] at h1' h2'; omega
    · have h1' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hu)
      have h2' := congrArg (Fin.val : Fin n → ℕ) (hu1_eq hv)
      dsimp only [Fin.val_mk] at h1' h2'; omega
  have hterm_le : ∀ p (hp : p ∈ invPairs Q),
      12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) ≤
        |embed n σ (toCoord p hp) - embed n τ (toCoord p hp)| := by
    intro p hp
    have hinfo := hinv_n p hp
    have hp12 : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2.1
    let u := σ ⟨p.1.val, hinfo.2.1⟩
    let v := σ ⟨p.2.val, hinfo.1⟩
    have huv_ne : u ≠ v := fun heq => by
      have := congrArg Fin.val (σ.injective heq)
      dsimp only at this
      omega
    have hmax : max u.val v.val < n := by omega
    have hdiv : (toCoord p hp).val / n = min u.val v.val := by
      dsimp only [toCoord]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hmax, Nat.zero_add]
    have hmod : (toCoord p hp).val % n = max u.val v.val := by
      dsimp only [toCoord]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmax]
    have hpos_ij : (0 : ℝ) < (p.2.val : ℝ) - (p.1.val : ℝ) := by
      have : (p.1.val : ℝ) < (p.2.val : ℝ) := by exact_mod_cast hp12
      linarith
    have hpos_tau : (0 : ℝ) < ((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ) := by
      have htv : τ.symm (σ ⟨p.2.val, hinfo.1⟩) < τ.symm (σ ⟨p.1.val, hinfo.2.1⟩) := hinfo.2.2
      have hR : ((τ.symm v : ℕ) : ℝ) < ((τ.symm u : ℕ) : ℝ) := by exact_mod_cast htv
      linarith
    have hσu : (σ.symm u).val = p.1.val := by simp [u]
    have hσv : (σ.symm v).val = p.2.val := by simp [v]
    have hlt_coord : (toCoord p hp).val / n < (toCoord p hp).val % n := by
      have : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      omega
    dsimp only [embed]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with huv | huv
    · have ha : (⟨(toCoord p hp).val / n,
          (Nat.div_lt_iff_lt_mul hn).mpr (toCoord p hp).isLt⟩ : Fin n) = u :=
        Fin.ext (by dsimp only [Fin.val_mk]; rw [hdiv]; exact Nat.min_eq_left (le_of_lt huv))
      have hb : (⟨(toCoord p hp).val % n, Nat.mod_lt _ hn⟩ : Fin n) = v :=
        Fin.ext (by dsimp only [Fin.val_mk]; rw [hmod]; exact Nat.max_eq_right (le_of_lt huv))
      simp only [ha, hb, hlt_coord, ↓reduceIte, hσu, hσv]
      have hrew : 12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) -
          12 / (((τ.symm v : ℕ) : ℝ) - ((τ.symm u : ℕ) : ℝ)) =
          12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) +
            12 / (((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ)) := by
        rw [sub_eq_add_neg, ← div_neg, neg_sub]
      rw [hrew, abs_of_pos
        (add_pos (div_pos (by norm_num) hpos_ij) (div_pos (by norm_num) hpos_tau))]
      have hτpos : 0 ≤ 12 / (((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ)) :=
        le_of_lt (div_pos (by norm_num) hpos_tau)
      linarith
    · have ha : (⟨(toCoord p hp).val / n,
          (Nat.div_lt_iff_lt_mul hn).mpr (toCoord p hp).isLt⟩ : Fin n) = v :=
        Fin.ext (by dsimp only [Fin.val_mk]; rw [hdiv]; exact Nat.min_eq_right (le_of_lt huv))
      have hb : (⟨(toCoord p hp).val % n, Nat.mod_lt _ hn⟩ : Fin n) = u :=
        Fin.ext (by dsimp only [Fin.val_mk]; rw [hmod]; exact Nat.max_eq_left (le_of_lt huv))
      simp only [ha, hb, hlt_coord, ↓reduceIte, hσu, hσv]
      have hrew : 12 / ((p.1.val : ℝ) - (p.2.val : ℝ)) -
          12 / (((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ)) =
          -(12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) +
            12 / (((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ))) := by
        rw [show (p.1.val : ℝ) - (p.2.val : ℝ) = -((p.2.val : ℝ) - (p.1.val : ℝ)) by ring,
          div_neg]
        ring
      rw [hrew, abs_neg,
        abs_of_pos (add_pos (div_pos (by norm_num) hpos_ij) (div_pos (by norm_num) hpos_tau))]
      have hτpos : 0 ≤ 12 / (((τ.symm u : ℕ) : ℝ) - ((τ.symm v : ℕ) : ℝ)) :=
        le_of_lt (div_pos (by norm_num) hpos_tau)
      linarith
  let imgCoords : Finset (Fin (n * n)) := (invPairs Q).attach.image fun p => toCoord p.1 p.2
  calc (ulam σ τ : ℝ)
      ≤ ∑ p ∈ invPairs Q, weight (p.2.val - p.1.val) := hgap
    _ ≤ ∑ p ∈ invPairs Q, 12 / ((p.2.val : ℝ) - (p.1.val : ℝ)) := hw_le
    _ ≤ ∑ p ∈ (invPairs Q).attach, |embed n σ (toCoord p.1 p.2) - embed n τ (toCoord p.1 p.2)| := by
          rw [← Finset.sum_attach (invPairs Q) fun p => 12 / ((p.2.val : ℝ) - (p.1.val : ℝ))]
          exact Finset.sum_le_sum fun p _ => hterm_le p.1 p.2
    _ = ∑ c ∈ imgCoords, |embed n σ c - embed n τ c| := by
          rw [Finset.sum_image]
          intro p₁ _ p₂ _ heq
          exact Subtype.ext (hcoord_inj p₁.1 p₁.2 p₂.1 p₂.2 heq)
    _ ≤ l1 (embed n σ) (embed n τ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

theorem upper_proof : Boundless.Problems.Curated.UlamL1Distortion.Upper := by
  refine ⟨72 * (1 / Real.log 2 + 1), fun n hn =>
    ⟨n * n, embed n, fun σ τ => ⟨contraction_bound (by omega) σ τ, expansion_bound hn σ τ⟩⟩⟩

end CsEIr0023Upper

theorem BR.solution : Boundless.Problems.Curated.UlamL1Distortion.Upper :=
  CsEIr0023Upper.upper_proof

import Boundless.Problems.FL.WallClockOrderStatistic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice

namespace Boundless.Problems.FL.WallClockOrderStatistic

open Finset

section Proof

open Classical

/-- Lexicographic order on worker indices sorting by compute time `τ` and breaking ties by index. -/
private def idxRel {m : ℕ} (τ : Fin m → ℝ) (i j : Fin m) : Prop :=
  τ i < τ j ∨ (τ i = τ j ∧ i ≤ j)

private lemma idxRel_trans {m : ℕ} (τ : Fin m → ℝ) : IsTrans (Fin m) (idxRel τ) :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, le_trans hl1 hl2⟩⟩

private lemma idxRel_antisymm {m : ℕ} (τ : Fin m → ℝ) : Std.Antisymm (idxRel τ) :=
  ⟨fun _ _ h1 h2 => by
    rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (he2 ▸ lt_irrefl _)
    · exact absurd h2 (he1 ▸ lt_irrefl _)
    · exact le_antisymm hl1 hl2⟩

private lemma idxRel_total {m : ℕ} (τ : Fin m → ℝ) : Std.Total (idxRel τ) :=
  ⟨fun i j => by
    rcases lt_trichotomy (τ i) (τ j) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩

private lemma idxRel_le {m : ℕ} {τ : Fin m → ℝ} {i j : Fin m} (h : idxRel τ i j) :
    τ i ≤ τ j := by
  rcases h with h | ⟨he, _⟩
  · exact le_of_lt h
  · exact le_of_eq he

/-- Existence of a sorting permutation `e : Fin m ≃ Fin m` such that `τ ∘ e` is monotone and
`orderStat τ j = τ (e ⟨j - 1, _⟩)` for every `1 ≤ j ≤ m`. -/
private lemma exists_sort_equiv {m : ℕ} (τ : Fin m → ℝ) :
    ∃ e : Fin m ≃ Fin m,
      Monotone (fun k => τ (e k)) ∧
      ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ m) →
        orderStat τ j = τ (e ⟨j - 1, by omega⟩) := by
  have : IsTrans (Fin m) (idxRel τ) := idxRel_trans τ
  have : Std.Antisymm (idxRel τ) := idxRel_antisymm τ
  have : Std.Total (idxRel τ) := idxRel_total τ
  set L : List (Fin m) := (univ : Finset (Fin m)).val.sort (idxRel τ)
  have hcoe : (L : Multiset (Fin m)) = (univ : Finset (Fin m)).val :=
    Multiset.sort_eq _ (idxRel τ)
  have hlen : L.length = m := by
    rw [Multiset.length_sort]
    simp
  have hnodup : L.Nodup := by
    rw [← Multiset.coe_nodup, hcoe]
    exact (univ : Finset (Fin m)).nodup
  have hsorted : L.Pairwise (idxRel τ) :=
    Multiset.pairwise_sort _ (idxRel τ)
  have hmap_sorted : (L.map τ).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hsorted.imp (fun h => idxRel_le h))
  have hmap_eq : (univ.val.map τ).sort (· ≤ ·) = L.map τ := by
    have hperm : ((univ.val.map τ).sort (· ≤ ·)).Perm (L.map τ) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, hcoe]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Multiset.pairwise_sort _ (· ≤ ·)) hmap_sorted
  let f : Fin m → Fin m := fun k => L.get (k.cast hlen.symm)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hget := List.nodup_iff_injective_get.mp hnodup hEq
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
  · intro k₁ k₂ hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hrel : idxRel τ (f k₁) (f k₂) :=
        List.pairwise_iff_get.mp hsorted (k₁.cast hlen.symm) (k₂.cast hlen.symm)
          (by simpa using hlt)
      exact idxRel_le hrel
  · intro j hj1 hjm
    unfold orderStat
    rw [hmap_eq]
    have hidx : j - 1 < (L.map τ).length := by
      rw [List.length_map, hlen]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_map]
    rfl

/-- For any nonempty subset `T` of sorted indices, `roundCost τ (T.map e)` equals `τ (e (T.max' hT))`. -/
private lemma roundCost_map_sort {m : ℕ} {τ : Fin m → ℝ} (e : Fin m ≃ Fin m)
    (hmono : Monotone (fun k => τ (e k))) {T : Finset (Fin m)} (hT : T.Nonempty) :
    roundCost τ (T.map e.toEmbedding) = τ (e (T.max' hT)) := by
  unfold roundCost
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · refine ⟨e (T.max' hT), ?_, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨T.max' hT, Finset.max'_mem T hT, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨k, hk, rfl⟩
    exact hmono (Finset.le_max' T k hk)

/-- Cardinality of `{i : Fin m | i.val < k}` is `k` when `k ≤ m`. -/
private lemma card_filter_lt {m k : ℕ} (hk : k ≤ m) :
    ((univ : Finset (Fin m)).filter (fun i => i.val < k)).card = k := by
  have hbij : ((univ : Finset (Fin m)).filter (fun i => i.val < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext hEq
    · intro a ha
      have ha' : a < k := Finset.mem_range.mp ha
      exact ⟨⟨a, Nat.lt_of_lt_of_le ha' hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `{i : Fin m | i.val ≤ k}` is `k + 1` when `k < m`. -/
private lemma card_filter_le {m k : ℕ} (hk : k < m) :
    ((univ : Finset (Fin m)).filter (fun i => i.val ≤ k)).card = k + 1 := by
  have heq : (univ : Finset (Fin m)).filter (fun i => i.val ≤ k) =
      (univ : Finset (Fin m)).filter (fun i => i.val < k + 1) := by
    ext i
    simp [Nat.lt_succ_iff]
  rw [heq]
  exact card_filter_lt (Nat.succ_le_of_lt hk)

/-- Number of `b`-subsets of `Fin m` whose maximum element is `k` equals `C(k, b - 1)`. -/
private lemma card_powersetCard_max_eq {m b : ℕ} (hb : 1 ≤ b) (k : Fin m) :
    ((powersetCard b (univ : Finset (Fin m))).filter
      (fun T => ∃ hT : T.Nonempty, T.max' hT = k)).card =
      k.val.choose (b - 1) := by
  set B : Finset (Fin m) := univ.filter (fun i => i.val < k.val)
  have hBcard : B.card = k.val := card_filter_lt (le_of_lt k.isLt)
  rw [← hBcard, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun U _ => insert k U) ?_ ?_ ?_
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
    have hk_not : k ∉ U := fun hkU =>
      lt_irrefl k.val (Finset.mem_filter.mp (hUsub hkU)).2
    have hcard : (insert k U).card = b := by
      rw [Finset.card_insert_of_notMem hk_not, hUcard]
      omega
    have hne : (insert k U).Nonempty := Finset.insert_nonempty k U
    have hmax : (insert k U).max' hne = k := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact le_rfl
        · exact le_of_lt (Finset.mem_filter.mp (hUsub hxU)).2
      · exact Finset.le_max' _ k (Finset.mem_insert_self k U)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hne, hmax⟩
  · intro U₁ hU₁ U₂ hU₂ hEq
    have hk1 : k ∉ U₁ := fun hkU =>
      lt_irrefl k.val (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hU₁).1 hkU)).2
    have hk2 : k ∉ U₂ := fun hkU =>
      lt_irrefl k.val (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hU₂).1 hkU)).2
    have h := congrArg (fun S => S.erase k) hEq
    simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using h
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hTne, hTmax⟩
    rcases Finset.mem_powersetCard.mp hTpow with ⟨_, hTcard⟩
    have hkT : k ∈ T := hTmax ▸ Finset.max'_mem T hTne
    refine ⟨T.erase k, ?_, Finset.insert_erase hkT⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxT⟩
      have hxle : x ≤ k := hTmax ▸ Finset.le_max' T x hxT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hxle (Fin.val_ne_of_ne hxne)⟩
    · rw [Finset.card_erase_of_mem hkT, hTcard]

/-- Number of `b`-subsets of `Fin m` containing a fixed worker `i` equals `C(m - 1, b - 1)`. -/
private lemma card_powersetCard_mem {m b : ℕ} (hb : 1 ≤ b) (i : Fin m) :
    ((powersetCard b (univ : Finset (Fin m))).filter (fun S => i ∈ S)).card =
      (m - 1).choose (b - 1) := by
  have herase_card : ((univ : Finset (Fin m)).erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← herase_card, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun U _ => insert i U) ?_ ?_ ?_
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
    have hi_not : i ∉ U := fun hiU => (Finset.mem_erase.mp (hUsub hiU)).1 rfl
    have hcard : (insert i U).card = b := by
      rw [Finset.card_insert_of_notMem hi_not, hUcard]
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
       Finset.mem_insert_self i U⟩
  · intro U₁ hU₁ U₂ hU₂ hEq
    have hi1 : i ∉ U₁ := fun hiU =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU₁).1 hiU)).1 rfl
    have hi2 : i ∉ U₂ := fun hiU =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU₂).1 hiU)).1 rfl
    have h := congrArg (fun S => S.erase i) hEq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using h
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hiS⟩
    rcases Finset.mem_powersetCard.mp hSpow with ⟨_, hScard⟩
    refine ⟨S.erase i, ?_, Finset.insert_erase hiS⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, _⟩
      exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem hiS, hScard]

/-- Every worker time is at least `tauMin τ` when `m ≥ 1`. -/
private lemma tauMin_le {m : ℕ} (_ : 1 ≤ m) (τ : Fin m → ℝ) (i : Fin m) :
    tauMin τ ≤ τ i := by
  unfold tauMin
  exact csInf_le (Set.Finite.bddBelow (Set.finite_range τ)) ⟨i, rfl⟩

/-- Absorption identity `b * C(m, b) = m * C(m - 1, b - 1)` for `1 ≤ b ≤ m`. -/
private lemma mul_choose_absorption {m b : ℕ} (hb : 1 ≤ b) (hbm : b ≤ m) :
    b * m.choose b = m * (m - 1).choose (b - 1) := by
  have h := Nat.add_one_mul_choose_eq (m - 1) (b - 1)
  have hm1 : (m - 1) + 1 = m := by omega
  have hb1 : (b - 1) + 1 = b := by omega
  rw [hm1, hb1] at h
  rw [Nat.mul_comm, ← h]

end Proof

/-- Complete proof of CS-H-FL-0013 `Goal`: the cheapest `b`-worker round costs exactly `τ_(b)`. -/
theorem goal_true : Goal := by
  intro m τ _ b hb hbm
  obtain ⟨e, hmono, hord⟩ := exists_sort_equiv τ
  constructor
  · -- Attainment by the first `b` workers in sorted order.
    set T₀ : Finset (Fin m) := univ.filter (fun k => k.val < b)
    have hT₀card : T₀.card = b := card_filter_lt hbm
    have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
    have hT₀max : T₀.max' hT₀ne = ⟨b - 1, by omega⟩ := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun k hk => ?_
        have hklt : k.val < b := (Finset.mem_filter.mp hk).2
        change k.val ≤ b - 1
        omega
      · refine Finset.le_max' _ (⟨b - 1, by omega⟩ : Fin m) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    refine ⟨T₀.map e.toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map, hT₀card]
    · rw [roundCost_map_sort e hmono hT₀ne, hT₀max, hord b hb hbm]
  · -- Lower bound for every `b`-subset `S`.
    intro S hScard
    set T : Finset (Fin m) := S.map e.symm.toEmbedding
    have hTcard : T.card = b := by rw [Finset.card_map, hScard]
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hS_eq : S = T.map e.toEmbedding := by
      ext x
      simp [T]
    have hTsub : T ⊆ (univ : Finset (Fin m)).filter (fun k => k.val ≤ (T.max' hTne).val) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' T k hk⟩
    have hle_card : b ≤ (T.max' hTne).val + 1 := by
      calc b = T.card := hTcard.symm
        _ ≤ ((univ : Finset (Fin m)).filter (fun k => k.val ≤ (T.max' hTne).val)).card :=
            Finset.card_le_card hTsub
        _ = (T.max' hTne).val + 1 := card_filter_le (T.max' hTne).isLt
    have hk_ge : (⟨b - 1, by omega⟩ : Fin m) ≤ T.max' hTne := by
      change b - 1 ≤ (T.max' hTne).val
      omega
    rw [hS_eq, roundCost_map_sort e hmono hTne, hord b hb hbm]
    exact hmono hk_ge

/-- Complete proof of CS-H-FL-0013 `Upper`: exact order-statistic expectation formula and
two-sided bracket for uniformly random `b`-subsets. -/
theorem upper_true : Upper := by
  intro m τ hprof b hb hbm
  obtain ⟨e, hmono, hord⟩ := exists_sort_equiv τ
  have hchoose_pos : (0 : ℝ) < (m.choose b : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hbm)
  have hm_ge : 1 ≤ m := le_trans hb hbm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Part 1: Exact order-statistic formula.
  have hPart1 : expectedCost τ b =
      (∑ j ∈ Icc b m, orderStat τ j * ((j - 1).choose (b - 1) : ℝ)) / (m.choose b : ℝ) := by
    unfold expectedCost
    congr 1
    -- Reindex `S` by `T ↦ T.map e`.
    have hreindex :
        ∑ S ∈ powersetCard b (univ : Finset (Fin m)), roundCost τ S =
          ∑ T ∈ powersetCard b (univ : Finset (Fin m)),
            roundCost τ (T.map e.toEmbedding) := by
      symm
      refine Finset.sum_bij (fun T _ => T.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨_, hTcard⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hTcard]⟩
      · intro T₁ _ T₂ _ hEq
        ext k
        have h := Finset.ext_iff.mp hEq (e k)
        simpa using h
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
        refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
        · exact Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_map, hScard]⟩
        · ext x
          simp
      · intro _ _
        rfl
    rw [hreindex]
    -- Group `T ∈ powersetCard b univ` by its maximum index `k ∈ Fin m`.
    let maxIdx : Finset (Fin m) → Fin m := fun T =>
      if h : T.Nonempty then T.max' h else ⟨0, by omega⟩
    have hfiber :
        ∑ T ∈ powersetCard b (univ : Finset (Fin m)), roundCost τ (T.map e.toEmbedding) =
          ∑ k : Fin m,
            ∑ T ∈ (powersetCard b (univ : Finset (Fin m))).filter (fun T => maxIdx T = k),
              roundCost τ (T.map e.toEmbedding) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := maxIdx) (t := (univ : Finset (Fin m)))
        (fun _ _ => Finset.mem_univ _)]
    rw [hfiber]
    have hterm : ∀ k : Fin m,
        ∑ T ∈ (powersetCard b (univ : Finset (Fin m))).filter (fun T => maxIdx T = k),
          roundCost τ (T.map e.toEmbedding) =
          τ (e k) * (k.val.choose (b - 1) : ℝ) := by
      intro k
      have hconst : ∀ T ∈ (powersetCard b (univ : Finset (Fin m))).filter (fun T => maxIdx T = k),
          roundCost τ (T.map e.toEmbedding) = τ (e k) := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTpow, hmaxk⟩
        have hTne : T.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hTpow).2]; omega)
        have hmax_eq : T.max' hTne = k := by
          simpa [maxIdx, hTne] using hmaxk
        rw [roundCost_map_sort e hmono hTne, hmax_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfilt_eq :
          (powersetCard b (univ : Finset (Fin m))).filter (fun T => maxIdx T = k) =
            (powersetCard b (univ : Finset (Fin m))).filter
              (fun T => ∃ hT : T.Nonempty, T.max' hT = k) := by
        ext T
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hTpow, hmaxk⟩
          have hTne : T.Nonempty :=
            Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hTpow).2]; omega)
          exact ⟨hTpow, hTne, by simpa [maxIdx, hTne] using hmaxk⟩
        · rintro ⟨hTpow, hTne, hmaxk⟩
          exact ⟨hTpow, by simpa [maxIdx, hTne] using hmaxk⟩
      rw [hfilt_eq, card_powersetCard_max_eq hb k]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    -- Drop indices `k.val < b - 1` where `C(k.val, b - 1) = 0`, then reindex to `j = k.val + 1 ∈ Icc b m`.
    have hsplit :
        ∑ k : Fin m, τ (e k) * (k.val.choose (b - 1) : ℝ) =
          ∑ k ∈ (univ : Finset (Fin m)).filter (fun k => b - 1 ≤ k.val),
            τ (e k) * (k.val.choose (b - 1) : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hlt : k.val < b - 1 := by
        have : ¬ (b - 1 ≤ k.val) := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun k _ => k.val + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hge : b - 1 ≤ k.val := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt k.isLt⟩
    · intro k₁ _ k₂ _ hEq
      exact Fin.ext (by omega)
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hjb, hjm⟩
      refine ⟨(⟨j - 1, by omega⟩ : Fin m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · intro k hk
      have hge : b - 1 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hj1 : 1 ≤ k.val + 1 := by omega
      have hjm : k.val + 1 ≤ m := Nat.succ_le_of_lt k.isLt
      have hord_k := hord (k.val + 1) hj1 hjm
      simp only [Nat.add_sub_cancel] at hord_k ⊢
      rw [hord_k]
  -- Part 2: Lower bracket `orderStat τ b ≤ expectedCost τ b`.
  have hPart2 : orderStat τ b ≤ expectedCost τ b := by
    unfold expectedCost
    rw [le_div_iff₀ hchoose_pos]
    have hlb : ∀ S ∈ powersetCard b (univ : Finset (Fin m)), orderStat τ b ≤ roundCost τ S := by
      intro S hS
      exact (goal_true m τ hprof b hb hbm).2 S (Finset.mem_powersetCard.mp hS).2
    calc orderStat τ b * (m.choose b : ℝ)
        = ∑ _S ∈ powersetCard b (univ : Finset (Fin m)), orderStat τ b := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ powersetCard b (univ : Finset (Fin m)), roundCost τ S :=
            Finset.sum_le_sum hlb
  -- Part 3: Upper bracket `expectedCost τ b ≤ tauMin τ + (b / m) * ∑ i, (τ i - tauMin τ)`.
  have hPart3 : expectedCost τ b ≤ tauMin τ + (b / m : ℝ) * ∑ i, (τ i - tauMin τ) := by
    unfold expectedCost
    rw [div_le_iff₀ hchoose_pos]
    -- Pointwise bound: for every `b`-subset `S`, `roundCost τ S ≤ tauMin τ + ∑ i ∈ S, (τ i - tauMin τ)`.
    have hpt : ∀ S ∈ powersetCard b (univ : Finset (Fin m)),
        roundCost τ S ≤ tauMin τ + ∑ i ∈ S, (τ i - tauMin τ) := by
      intro S hS
      have hScard : S.card = b := (Finset.mem_powersetCard.mp hS).2
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hImgNe : (τ '' (S : Set (Fin m))).Nonempty := let ⟨x, hx⟩ := hSne; ⟨τ x, x, Finset.mem_coe.mpr hx, rfl⟩
      unfold roundCost
      refine csSup_le hImgNe ?_
      rintro _ ⟨i, hi, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      have hle_sum : τ i - tauMin τ ≤ ∑ j ∈ S, (τ j - tauMin τ) :=
        Finset.single_le_sum (f := fun j => τ j - tauMin τ)
          (fun j _ => sub_nonneg.mpr (tauMin_le hm_ge τ j)) hiS
      linarith
    -- Swap the double sum over `S` and `i ∈ S`.
    have hswap :
        ∑ S ∈ powersetCard b (univ : Finset (Fin m)), ∑ i ∈ S, (τ i - tauMin τ) =
          ((m - 1).choose (b - 1) : ℝ) * ∑ i : Fin m, (τ i - tauMin τ) := by
      calc ∑ S ∈ powersetCard b (univ : Finset (Fin m)), ∑ i ∈ S, (τ i - tauMin τ)
          = ∑ S ∈ powersetCard b (univ : Finset (Fin m)),
              ∑ i : Fin m, if i ∈ S then (τ i - tauMin τ) else 0 := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [← Finset.sum_filter]
                congr 1
                ext i
                simp
        _ = ∑ i : Fin m,
              ∑ S ∈ powersetCard b (univ : Finset (Fin m)),
                if i ∈ S then (τ i - tauMin τ) else 0 := Finset.sum_comm
        _ = ∑ i : Fin m,
              ((m - 1).choose (b - 1) : ℝ) * (τ i - tauMin τ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                  card_powersetCard_mem hb i]
        _ = ((m - 1).choose (b - 1) : ℝ) * ∑ i : Fin m, (τ i - tauMin τ) := by
              rw [Finset.mul_sum]
    have habs : ((b : ℝ) / (m : ℝ)) * (m.choose b : ℝ) = ((m - 1).choose (b - 1) : ℝ) := by
      have hnat : (b : ℝ) * (m.choose b : ℝ) = (m : ℝ) * ((m - 1).choose (b - 1) : ℝ) := by
        exact_mod_cast mul_choose_absorption hb hbm
      rw [div_mul_eq_mul_div, hnat, mul_div_cancel_left₀ _ hm_pos.ne']
    calc ∑ S ∈ powersetCard b (univ : Finset (Fin m)), roundCost τ S
        ≤ ∑ S ∈ powersetCard b (univ : Finset (Fin m)),
            (tauMin τ + ∑ i ∈ S, (τ i - tauMin τ)) := Finset.sum_le_sum hpt
      _ = (∑ _S ∈ powersetCard b (univ : Finset (Fin m)), tauMin τ) +
            ∑ S ∈ powersetCard b (univ : Finset (Fin m)), ∑ i ∈ S, (τ i - tauMin τ) :=
              Finset.sum_add_distrib
      _ = tauMin τ * (m.choose b : ℝ) +
            ((m - 1).choose (b - 1) : ℝ) * ∑ i : Fin m, (τ i - tauMin τ) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_comm (m.choose b : ℝ) (tauMin τ), hswap]
      _ = (tauMin τ + ((b : ℝ) / (m : ℝ)) * ∑ i : Fin m, (τ i - tauMin τ)) * (m.choose b : ℝ) := by
              rw [add_mul, mul_right_comm ((b : ℝ) / (m : ℝ)), habs]
  exact ⟨hPart1, hPart2, hPart3⟩

end Boundless.Problems.FL.WallClockOrderStatistic

theorem BR.solution : Boundless.Problems.FL.WallClockOrderStatistic.Goal :=
  Boundless.Problems.FL.WallClockOrderStatistic.goal_true

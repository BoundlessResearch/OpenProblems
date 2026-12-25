import Boundless.Problems.Curated.MatroidIntersectionLPGap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace MatroidIntersectionLPGapUpper

open Finset
open Boundless.Problems.Curated.MatroidIntersectionLPGap

private lemma rank_eq_eRk {m : ℕ} (M : Matroid (Fin m)) (S : Finset (Fin m)) :
    (rank M S : ℕ∞) = M.eRk (S : Set (Fin m)) := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBasis' (S : Set (Fin m))
  have hBfin : B.Finite := Set.toFinite B
  let Bf : Finset (Fin m) := hBfin.toFinset
  have hBf_coe : (Bf : Set (Fin m)) = B := Set.Finite.coe_toFinset hBfin
  have hBf_sub : Bf ⊆ S := by
    intro e he
    exact hB.subset (hBf_coe ▸ he)
  have hBf_ind : M.Indep (Bf : Set (Fin m)) := hBf_coe.symm ▸ hB.indep
  have hle : rank M S ≤ Bf.card := by
    unfold rank
    refine Finset.sup_le fun I hI => ?_
    rcases Finset.mem_filter.mp hI with ⟨hIsub, hIind⟩
    have h1 : (I : Set (Fin m)).encard ≤ M.eRk (S : Set (Fin m)) :=
      hIind.encard_le_eRk_of_subset (Finset.coe_subset.mpr (Finset.mem_powerset.mp hIsub))
    rw [← hB.encard_eq_eRk, ← hBf_coe, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard] at h1
    exact Nat.cast_le.mp h1
  have hge : Bf.card ≤ rank M S := by
    unfold rank
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBf_sub, hBf_ind⟩)
  have heq : rank M S = Bf.card := le_antisymm hle hge
  rw [heq, ← Set.encard_coe_eq_coe_finsetCard, hBf_coe, hB.encard_eq_eRk]

private lemma rank_empty {m : ℕ} (M : Matroid (Fin m)) : rank M ∅ = 0 := by
  have h := rank_eq_eRk M ∅
  simp only [Finset.coe_empty, Matroid.eRk_empty] at h
  exact_mod_cast h

private lemma rank_mono {m : ℕ} (M : Matroid (Fin m)) {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    rank M A ≤ rank M B := by
  have h := M.eRk_mono (Finset.coe_subset.mpr hAB)
  rw [← rank_eq_eRk, ← rank_eq_eRk] at h
  exact Nat.cast_le.mp h

private lemma rank_le_card {m : ℕ} (M : Matroid (Fin m)) (S : Finset (Fin m)) :
    rank M S ≤ S.card := by
  have h := M.eRk_le_encard (S : Set (Fin m))
  rw [← rank_eq_eRk, Set.encard_coe_eq_coe_finsetCard] at h
  exact Nat.cast_le.mp h

private lemma rank_submod {m : ℕ} (M : Matroid (Fin m)) (A B : Finset (Fin m)) :
    rank M (A ∩ B) + rank M (A ∪ B) ≤ rank M A + rank M B := by
  have h := M.eRk_inter_add_eRk_union_le (A : Set (Fin m)) (B : Set (Fin m))
  rw [← Finset.coe_inter, ← Finset.coe_union, ← rank_eq_eRk, ← rank_eq_eRk,
    ← rank_eq_eRk, ← rank_eq_eRk] at h
  exact_mod_cast h

open Classical in
private lemma rank_closure_le_card {m : ℕ} (M : Matroid (Fin m)) (I : Finset (Fin m))
    (hI : M.Indep (I : Set (Fin m))) :
    let C := Finset.univ.filter (fun e => e ∈ I ∨ ¬ M.Indep (insert e (I : Set (Fin m))))
    rank M C ≤ I.card := by
  intro C
  have hsub : (C : Set (Fin m)) ∩ M.E ⊆ M.closure (I : Set (Fin m)) := by
    intro e he
    rcases he with ⟨heC, heE⟩
    have heC' : e ∈ I ∨ ¬ M.Indep (insert e (I : Set (Fin m))) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp heC)).2
    rcases heC' with heI | hnot
    · exact M.subset_closure (I : Set (Fin m)) hI.subset_ground heI
    · rw [hI.mem_closure_iff']
      exact ⟨heE, fun h => (hnot h).elim⟩
  have h1 : M.eRk (C : Set (Fin m)) ≤ M.eRk (M.closure (I : Set (Fin m))) := by
    rw [← M.eRk_inter_ground]
    exact M.eRk_mono hsub
  rw [M.eRk_closure_eq, hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, ← rank_eq_eRk] at h1
  exact Nat.cast_le.mp h1

private def Poly {k m : ℕ} (M : Fin k → Matroid (Fin m)) (A : Finset (Fin m)) :
    Set (Fin m → ℝ) :=
  {y | LPFeasible M y ∧ ∀ e, e ∉ A → y e = 0}

private lemma zero_mem_Poly {k m : ℕ} (M : Fin k → Matroid (Fin m)) (A : Finset (Fin m)) :
    (0 : Fin m → ℝ) ∈ Poly M A := by
  refine ⟨⟨fun _ => ⟨le_refl 0, zero_le_one⟩, fun i S => ?_⟩, fun _ _ => rfl⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact Nat.cast_nonneg _

private lemma isCompact_Poly {k m : ℕ} (M : Fin k → Matroid (Fin m)) (A : Finset (Fin m)) :
    IsCompact (Poly M A) := by
  let box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Poly M A ⊆ box := by
    intro y hy e _
    exact hy.1.1 e
  have hclosed : IsClosed (Poly M A) := by
    have h1 : IsClosed {y : Fin m → ℝ | ∀ e, 0 ≤ y e ∧ y e ≤ 1} := by
      have : {y : Fin m → ℝ | ∀ e, 0 ≤ y e ∧ y e ≤ 1} =
          ⋂ e : Fin m, ({y | 0 ≤ y e} ∩ {y | y e ≤ 1}) := by
        ext y; simp
      rw [this]
      exact isClosed_iInter fun e =>
        (isClosed_le continuous_const (continuous_apply e)).inter
          (isClosed_le (continuous_apply e) continuous_const)
    have h2 : IsClosed {y : Fin m → ℝ | ∀ i (S : Finset (Fin m)),
        (∑ e ∈ S, y e) ≤ (rank (M i) S : ℝ)} := by
      have : {y : Fin m → ℝ | ∀ i (S : Finset (Fin m)),
          (∑ e ∈ S, y e) ≤ (rank (M i) S : ℝ)} =
          ⋂ i : Fin k, ⋂ S : Finset (Fin m), {y | (∑ e ∈ S, y e) ≤ (rank (M i) S : ℝ)} := by
        ext y; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun S =>
        isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {y : Fin m → ℝ | ∀ e, e ∉ A → y e = 0} := by
      have : {y : Fin m → ℝ | ∀ e, e ∉ A → y e = 0} =
          ⋂ e : Fin m, ⋂ _ : e ∉ A, {y | y e = 0} := by
        ext y; simp
      rw [this]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply e) continuous_const
    exact (h1.inter h2).inter h3
  exact hbox_comp.of_isClosed_subset hclosed hsub

private lemma poly_exists_extreme_opt {k m : ℕ} (M : Fin k → Matroid (Fin m))
    (A : Finset (Fin m)) (c : Fin m → ℝ) :
    ∃ x ∈ Poly M A,
      (∀ y ∈ Poly M A, ∑ e, c e * y e ≤ ∑ e, c e * x e) ∧
      (∀ v : Fin m → ℝ, x + v ∈ Poly M A → x - v ∈ Poly M A → v = 0) := by
  have hcomp0 : IsCompact (Poly M A) := isCompact_Poly M A
  have hne0 : (Poly M A).Nonempty := ⟨0, zero_mem_Poly M A⟩
  have hcont_obj : Continuous (fun y : Fin m → ℝ => ∑ e, c e * y e) := by fun_prop
  obtain ⟨x0, hx0_mem, hx0_max⟩ := hcomp0.exists_isMaxOn hne0 hcont_obj.continuousOn
  let K0 : Set (Fin m → ℝ) := {y ∈ Poly M A | ∀ z ∈ Poly M A, ∑ e, c e * z e ≤ ∑ e, c e * y e}
  have hK0_ne : K0.Nonempty := ⟨x0, hx0_mem, fun z hz => hx0_max hz⟩
  have hK0_comp : IsCompact K0 := by
    have hcl : IsClosed {y : Fin m → ℝ | ∑ e, c e * x0 e ≤ ∑ e, c e * y e} :=
      isClosed_le continuous_const hcont_obj
    have heq : K0 = Poly M A ∩ {y : Fin m → ℝ | ∑ e, c e * x0 e ≤ ∑ e, c e * y e} := by
      ext y
      simp only [K0, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro hy; exact ⟨hy.1, hy.2 x0 hx0_mem⟩
      · intro hy; exact ⟨hy.1, fun z hz => le_trans (hx0_max hz) hy.2⟩
    rw [heq]
    exact hcomp0.inter_right hcl
  have hlex : ∀ j (hjm : j ≤ m),
      ∃ K : Set (Fin m → ℝ), K ⊆ K0 ∧ K.Nonempty ∧ IsCompact K ∧
        (∀ x ∈ K, ∀ v : Fin m → ℝ, x + v ∈ K0 → x - v ∈ K0 →
          x + v ∈ K ∧ x - v ∈ K ∧ ∀ r (hr : r < j), v ⟨r, lt_of_lt_of_le hr hjm⟩ = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨K0, Set.Subset.rfl, hK0_ne, hK0_comp, fun _ _ _ hp hm => ⟨hp, hm, ?_⟩⟩
      intro r hr
      omega
    | succ j ih =>
      intro hjm
      obtain ⟨K, hKsub, hKne, hKcomp, hKprop⟩ := ih (Nat.le_of_succ_le hjm)
      let idx : Fin m := ⟨j, hjm⟩
      obtain ⟨xj, hxj_mem, hxj_max⟩ :=
        hKcomp.exists_isMaxOn hKne (continuous_apply idx).continuousOn
      let K' : Set (Fin m → ℝ) := {y ∈ K | ∀ z ∈ K, z idx ≤ y idx}
      have hK'_ne : K'.Nonempty := ⟨xj, hxj_mem, fun z hz => hxj_max hz⟩
      have hK'_comp : IsCompact K' := by
        have heq : K' = K ∩ {y : Fin m → ℝ | xj idx ≤ y idx} := by
          ext y
          simp only [K', Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · intro hy; exact ⟨hy.1, hy.2 xj hxj_mem⟩
          · intro hy; exact ⟨hy.1, fun z hz => le_trans (hxj_max hz) hy.2⟩
        rw [heq]
        exact hKcomp.inter_right (isClosed_le continuous_const (continuous_apply idx))
      refine ⟨K', fun y hy => hKsub hy.1, hK'_ne, hK'_comp, ?_⟩
      intro x hx v hp hm
      obtain ⟨hpK, hmK, hprev⟩ := hKprop x hx.1 v hp hm
      have hle1 : (x + v) idx ≤ x idx := hx.2 (x + v) hpK
      have hle2 : (x - v) idx ≤ x idx := hx.2 (x - v) hmK
      have hvj : v idx = 0 := by
        simp only [Pi.add_apply, Pi.sub_apply] at hle1 hle2
        linarith
      refine ⟨⟨hpK, fun z hz => ?_⟩, ⟨hmK, fun z hz => ?_⟩, ?_⟩
      · have := hx.2 z hz
        simp only [Pi.add_apply, hvj, add_zero]
        exact this
      · have := hx.2 z hz
        simp only [Pi.sub_apply, hvj, sub_zero]
        exact this
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hprev r hlt
        · exact hvj
  obtain ⟨Km, hKm_sub, ⟨x, hxKm⟩, _, hKm_prop⟩ := hlex m (le_refl m)
  have hxK0 : x ∈ K0 := hKm_sub hxKm
  refine ⟨x, hxK0.1, hxK0.2, ?_⟩
  intro v hp hm
  have hcv1 : ∑ e, c e * (x + v) e ≤ ∑ e, c e * x e := hxK0.2 (x + v) hp
  have hcv2 : ∑ e, c e * (x - v) e ≤ ∑ e, c e * x e := hxK0.2 (x - v) hm
  have hsum_add : ∑ e, c e * (x + v) e = (∑ e, c e * x e) + ∑ e, c e * v e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Pi.add_apply, mul_add]
  have hsum_sub : ∑ e, c e * (x - v) e = (∑ e, c e * x e) - ∑ e, c e * v e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Pi.sub_apply, mul_sub]
  have hcv0 : ∑ e, c e * v e = 0 := by linarith
  have hpK0 : x + v ∈ K0 := ⟨hp, fun z hz => by
    have := hxK0.2 z hz
    linarith⟩
  have hmK0 : x - v ∈ K0 := ⟨hm, fun z hz => by
    have := hxK0.2 z hz
    linarith⟩
  obtain ⟨_, _, hvzero⟩ := hKm_prop x hxKm v hpK0 hmK0
  ext e
  exact hvzero e.val e.isLt

private def indH {m : ℕ} (H : Finset (Fin m)) (S : Finset (Fin m)) : ↥H → ℝ :=
  fun e => if e.val ∈ S then 1 else 0

private lemma indH_union_disjoint {m : ℕ} (H S₁ S₂ : Finset (Fin m)) (h : Disjoint S₁ S₂) :
    indH H (S₁ ∪ S₂) = indH H S₁ + indH H S₂ := by
  ext e
  simp only [indH, Pi.add_apply, Finset.mem_union]
  by_cases h1 : e.val ∈ S₁ <;> by_cases h2 : e.val ∈ S₂
  · exfalso
    exact Finset.disjoint_left.mp h h1 h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma indH_empty {m : ℕ} (H : Finset (Fin m)) : indH H ∅ = 0 := by
  ext e
  simp [indH]

private lemma finrank_tight_family_le {m : ℕ} (M : Matroid (Fin m)) (H : Finset (Fin m))
    (y : Fin m → ℝ) (hy_pos : ∀ e ∈ H, 0 < y e)
    (T : Finset (Finset (Fin m)))
    (hT_sub : ∀ S ∈ T, S ⊆ H)
    (hT_tight : ∀ S ∈ T, ∑ e ∈ S, y e = (rank M S : ℝ))
    (hT_empty : ∅ ∈ T)
    (hT_union : ∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T)
    (hT_inter : ∀ A ∈ T, ∀ B ∈ T, A ∩ B ∈ T) :
    (Module.finrank ℝ (Submodule.span ℝ ((fun S => indH H S) '' (T : Set (Finset (Fin m))))) : ℝ)
      ≤ ∑ e ∈ T.biUnion id, y e := by
  classical
  have hmain : ∀ n : ℕ, ∀ T : Finset (Finset (Fin m)),
      (T.biUnion id).card ≤ n →
      (∀ S ∈ T, S ⊆ H) →
      (∀ S ∈ T, ∑ e ∈ S, y e = (rank M S : ℝ)) →
      ∅ ∈ T →
      (∀ A ∈ T, ∀ B ∈ T, A ∪ B ∈ T) →
      (∀ A ∈ T, ∀ B ∈ T, A ∩ B ∈ T) →
      (Module.finrank ℝ (Submodule.span ℝ ((fun S => indH H S) '' (T : Set (Finset (Fin m))))) : ℝ)
        ≤ ∑ e ∈ T.biUnion id, y e := by
    intro n
    induction n with
    | zero =>
      intro T hcard _ _ _ _ _
      have hUempty : T.biUnion id = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hspan_bot :
          Submodule.span ℝ ((fun S => indH H S) '' (T : Set (Finset (Fin m)))) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro v ⟨S, hST, rfl⟩
        have hSe : S = ∅ := by
          ext e
          simp only [Finset.notMem_empty, iff_false]
          intro he
          have : e ∈ T.biUnion id := Finset.mem_biUnion.mpr ⟨S, hST, he⟩
          rw [hUempty] at this
          exact Finset.notMem_empty e this
        dsimp only
        rw [hSe, indH_empty]
      rw [hspan_bot, finrank_bot, hUempty, Finset.sum_empty]
      simp
    | succ n ih =>
      intro T hcard hTsub hTtight hTempty hTunion hTinter
      set U := T.biUnion id
      by_cases hUempty : U = ∅
      · exact ih T (by
          change U.card ≤ n
          rw [hUempty, Finset.card_empty]
          exact Nat.zero_le n) hTsub hTtight hTempty hTunion hTinter
      · have hU_mem : U ∈ T := by
          have hfin : ∀ F : Finset (Finset (Fin m)), F ⊆ T → F.biUnion id ∈ T := by
            intro F
            induction F using Finset.induction_on with
            | empty =>
              intro _
              simpa using hTempty
            | @insert A F' hAF' ihF =>
              intro hsubF
              rw [Finset.biUnion_insert]
              exact hTunion A (hsubF (Finset.mem_insert_self A F')) _
                (ihF (fun B hB => hsubF (Finset.mem_insert_of_mem hB)))
          exact hfin T (Finset.Subset.rfl)
        let PropT := T.filter (fun S => S ⊂ U)
        have hPropT_ne : PropT.Nonempty :=
          ⟨∅, Finset.mem_filter.mpr ⟨hTempty, Finset.empty_ssubset.mpr
            (Finset.nonempty_iff_ne_empty.mpr hUempty)⟩⟩
        obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := Finset.exists_max_image PropT Finset.card hPropT_ne
        have hM₀_T : M₀ ∈ T := (Finset.mem_filter.mp hM₀_mem).1
        have hM₀_ssub : M₀ ⊂ U := (Finset.mem_filter.mp hM₀_mem).2
        let B := U \ M₀
        have hB_ne : B.Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
          hM₀_ssub.ne (Finset.Subset.antisymm hM₀_ssub.subset hsub)
        let T' := T.filter (fun S => S ⊆ M₀)
        have hT'_U : T'.biUnion id = M₀ := by
          ext e
          simp only [Finset.mem_biUnion, id_eq, T', Finset.mem_filter]
          constructor
          · rintro ⟨S, ⟨_, hSM⟩, heS⟩
            exact hSM heS
          · intro heM
            exact ⟨M₀, ⟨hM₀_T, Finset.Subset.rfl⟩, heM⟩
        have hM₀_card : M₀.card ≤ n := by
          have := Finset.card_lt_card hM₀_ssub
          omega
        have hih := ih T' (by rw [hT'_U]; exact hM₀_card)
          (fun S hS => hTsub S (Finset.mem_filter.mp hS).1)
          (fun S hS => hTtight S (Finset.mem_filter.mp hS).1)
          (Finset.mem_filter.mpr ⟨hTempty, Finset.empty_subset M₀⟩)
          (fun A hA B' hB' => Finset.mem_filter.mpr
            ⟨hTunion A (Finset.mem_filter.mp hA).1 B' (Finset.mem_filter.mp hB').1,
              Finset.union_subset (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB').2⟩)
          (fun A hA B' hB' => Finset.mem_filter.mpr
            ⟨hTinter A (Finset.mem_filter.mp hA).1 B' (Finset.mem_filter.mp hB').1,
              Finset.Subset.trans Finset.inter_subset_left (Finset.mem_filter.mp hA).2⟩)
        rw [hT'_U] at hih
        let W := Submodule.span ℝ ((fun S => indH H S) '' (T : Set (Finset (Fin m))))
        let W' := Submodule.span ℝ ((fun S => indH H S) '' (T' : Set (Finset (Fin m))))
        have hW_le : W ≤ W' ⊔ Submodule.span ℝ {indH H B} := by
          rw [Submodule.span_le]
          rintro v ⟨S, hST, rfl⟩
          by_cases hSM : S ⊆ M₀
          · exact Submodule.mem_sup_left (Submodule.subset_span
              ⟨S, Finset.mem_filter.mpr ⟨hST, hSM⟩, rfl⟩)
          · have hSU : S ⊆ U := fun e he => Finset.mem_biUnion.mpr ⟨S, hST, he⟩
            have hMU_sub : M₀ ∪ S ⊆ U := Finset.union_subset hM₀_ssub.subset hSU
            have hMU_eq : M₀ ∪ S = U := by
              by_contra hne
              have hssub : M₀ ∪ S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hMU_sub, hne⟩
              have hmemP : M₀ ∪ S ∈ PropT := Finset.mem_filter.mpr ⟨hTunion M₀ hM₀_T S hST, hssub⟩
              have hcard_le : (M₀ ∪ S).card ≤ M₀.card := hM₀_max (M₀ ∪ S) hmemP
              have hM₀_ssub_MU : M₀ ⊂ M₀ ∪ S := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
                intro heq
                exact hSM (heq ▸ Finset.subset_union_right)
              have := Finset.card_lt_card hM₀_ssub_MU
              omega
            have hBS : B ⊆ S := by
              intro e heB
              rcases Finset.mem_sdiff.mp heB with ⟨heU, heM⟩
              rw [← hMU_eq] at heU
              rcases Finset.mem_union.mp heU with h1 | h2
              · exact (heM h1).elim
              · exact h2
            have hSeq : S = (S ∩ M₀) ∪ B := by
              ext e
              simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff]
              constructor
              · intro heS
                by_cases heM : e ∈ M₀
                · exact Or.inl ⟨heS, heM⟩
                · exact Or.inr ⟨hSU heS, heM⟩
              · rintro (⟨heS, _⟩ | ⟨heU, heM⟩)
                · exact heS
                · exact hBS (Finset.mem_sdiff.mpr ⟨heU, heM⟩)
            have hdisj : Disjoint (S ∩ M₀) B := by
              refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            dsimp only
            rw [hSeq, indH_union_disjoint H _ _ hdisj]
            have hSM_T' : S ∩ M₀ ∈ T' :=
              Finset.mem_filter.mpr ⟨hTinter S hST M₀ hM₀_T, Finset.inter_subset_right⟩
            exact Submodule.add_mem_sup (Submodule.subset_span ⟨S ∩ M₀, hSM_T', rfl⟩)
              (Submodule.subset_span (Set.mem_singleton _))
        have hfin_le : Module.finrank ℝ W ≤ Module.finrank ℝ W' + 1 := by
          have h1 : Module.finrank ℝ W ≤
              Module.finrank ℝ ↥(W' ⊔ Submodule.span ℝ {indH H B}) :=
            Submodule.finrank_mono hW_le
          have h2 : Module.finrank ℝ ↥(W' ⊔ Submodule.span ℝ {indH H B}) ≤
              Module.finrank ℝ W' + Module.finrank ℝ ↥(Submodule.span ℝ {indH H B}) := by
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq W'
              (Submodule.span ℝ {indH H B})
            omega
          have h3 : Module.finrank ℝ ↥(Submodule.span ℝ {indH H B}) ≤ 1 := by
            have := finrank_span_le_card (R := ℝ) ({indH H B} : Set (↥H → ℝ))
            simpa using this
          omega
        have hsum_split : ∑ e ∈ U, y e = (∑ e ∈ M₀, y e) + ∑ e ∈ B, y e := by
          have hdisj : Disjoint M₀ B := Finset.disjoint_sdiff
          have hunion : M₀ ∪ B = U := Finset.union_sdiff_of_subset hM₀_ssub.subset
          rw [← hunion, Finset.sum_union hdisj]
        have hB_pos : 0 < ∑ e ∈ B, y e := by
          obtain ⟨e₀, he₀⟩ := hB_ne
          have hsubB : B ⊆ H := Finset.Subset.trans Finset.sdiff_subset (hTsub U hU_mem)
          exact Finset.sum_pos (fun e he => hy_pos e (hsubB he)) ⟨e₀, he₀⟩
        have hB_ge_one : (1 : ℝ) ≤ ∑ e ∈ B, y e := by
          have hU_eq := hTtight U hU_mem
          have hM₀_eq := hTtight M₀ hM₀_T
          have hrank_lt : rank M M₀ < rank M U := by
            have : (rank M M₀ : ℝ) < (rank M U : ℝ) := by linarith
            exact_mod_cast this
          have hrank_succ : rank M M₀ + 1 ≤ rank M U := hrank_lt
          have hreal : (rank M M₀ : ℝ) + 1 ≤ (rank M U : ℝ) := by exact_mod_cast hrank_succ
          linarith
        have hfin_real : (Module.finrank ℝ W : ℝ) ≤ (Module.finrank ℝ W' : ℝ) + 1 := by
          exact_mod_cast hfin_le
        linarith
  exact hmain (T.biUnion id).card T (le_refl _) hT_sub hT_tight hT_empty hT_union hT_inter

private lemma extreme_density_bound {k m : ℕ} (hk : 2 ≤ k) (M : Fin k → Matroid (Fin m))
    (A : Finset (Fin m)) (x : Fin m → ℝ) (hx_mem : x ∈ Poly M A)
    (hx_ext : ∀ v : Fin m → ℝ, x + v ∈ Poly M A → x - v ∈ Poly M A → v = 0) :
    let H := A.filter (fun e => 0 < x e)
    (H.card : ℝ) ≤ (k : ℝ) * ∑ e ∈ H, x e := by
  classical
  intro H
  have hH_sub : H ⊆ A := Finset.filter_subset _ A
  have hx_pos : ∀ e ∈ H, 0 < x e := fun e he => (Finset.mem_filter.mp he).2
  have hx_zero : ∀ e, e ∉ H → x e = 0 := by
    intro e he
    by_cases heA : e ∈ A
    · have hnot : ¬ (0 < x e) := fun h => he (Finset.mem_filter.mpr ⟨heA, h⟩)
      have hge := (hx_mem.1.1 e).1
      linarith
    · exact hx_mem.2 e heA
  let T : Fin k → Finset (Finset (Fin m)) := fun i =>
    H.powerset.filter (fun S => ∑ e ∈ S, x e = (rank (M i) S : ℝ))
  let Wi : Fin k → Submodule ℝ (↥H → ℝ) := fun i =>
    Submodule.span ℝ ((fun S => indH H S) '' (T i : Set (Finset (Fin m))))
  let W : Submodule ℝ (↥H → ℝ) := ⨆ i : Fin k, Wi i
  have hW_top : W = ⊤ := by
    by_contra hne
    have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
    have hU_ne : U ≠ ⊥ := by
      intro hbot
      rw [hbot] at hcompl
      exact hne (codisjoint_bot.mp hcompl.codisjoint)
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    let projU : (↥H → ℝ) →ₗ[ℝ] U := Submodule.projectionOnto U W hcompl.symm
    obtain ⟨ψ, hψu⟩ : ∃ ψ : U →ₗ[ℝ] ℝ, ψ ⟨u, huU⟩ ≠ 0 := by
      let u' : U := ⟨u, huU⟩
      have hu'0 : u' ≠ 0 := fun h => hu0 (congr_arg Subtype.val h)
      let b := Module.Basis.ofVectorSpace ℝ U
      have hnotall : ∃ j, b.repr u' j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hu'0
        apply b.repr.injective
        ext j
        simpa using hall j
      rcases hnotall with ⟨j, hj⟩
      exact ⟨(Finsupp.lapply j).comp b.repr.toLinearMap, hj⟩
    let φ : (↥H → ℝ) →ₗ[ℝ] ℝ := ψ.comp projU
    have hφW : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      have hproj : projU w = 0 := Submodule.projectionOnto_apply_of_mem_right hcompl.symm hw
      simp [φ, hproj]
    have hφu : φ u ≠ 0 := by
      have hproj : projU u = ⟨u, huU⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hcompl.symm huU
      simpa [φ, hproj] using hψu
    let v : Fin m → ℝ := fun e => if h : e ∈ H then φ (Pi.single ⟨e, h⟩ 1) else 0
    have hv_eval : ∀ w : ↥H → ℝ, φ w = ∑ e : ↥H, w e * v e.val := by
      intro w
      have hw : w = ∑ e : ↥H, w e • Pi.single e (1 : ℝ) := by
        ext e
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]
      simp [v, e.property]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφu
      rw [hv_eval u]
      simp [hv0]
    have hv_zero_out : ∀ e, e ∉ H → v e = 0 := by
      intro e he
      simp [v, he]
    have hv_tight : ∀ i (S : Finset (Fin m)),
        ∑ e ∈ S, x e = (rank (M i) S : ℝ) → ∑ e ∈ S, v e = 0 := by
      intro i S htight
      have hSH_sub : S ∩ H ⊆ H := Finset.inter_subset_right
      have hsum_eq : ∑ e ∈ S, x e = ∑ e ∈ S ∩ H, x e := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun e heS henot => ?_
        exact hx_zero e (fun heH => henot (Finset.mem_inter.mpr ⟨heS, heH⟩))
      have hSH_tight : ∑ e ∈ S ∩ H, x e = (rank (M i) (S ∩ H) : ℝ) := by
        have hle1 : ∑ e ∈ S ∩ H, x e ≤ (rank (M i) (S ∩ H) : ℝ) := hx_mem.1.2 i (S ∩ H)
        have hle2 : (rank (M i) (S ∩ H) : ℝ) ≤ (rank (M i) S : ℝ) := by
          exact_mod_cast rank_mono (M i) Finset.inter_subset_left
        linarith
      have hSH_mem : S ∩ H ∈ T i :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSH_sub, hSH_tight⟩
      have hind_mem : indH H (S ∩ H) ∈ W :=
        le_iSup Wi i (Submodule.subset_span ⟨S ∩ H, hSH_mem, rfl⟩)
      have hφ0 : φ (indH H (S ∩ H)) = 0 := hφW _ hind_mem
      have hv_sum_eq : ∑ e ∈ S, v e = ∑ e ∈ S ∩ H, v e := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun e heS henot => ?_
        exact hv_zero_out e (fun heH => henot (Finset.mem_inter.mpr ⟨heS, heH⟩))
      rw [hv_sum_eq]
      have hsum_coe : ∑ e ∈ S ∩ H, v e = ∑ e : ↥H, indH H (S ∩ H) e * v e.val := by
        simp only [indH]
        rw [Finset.sum_coe_sort H (fun e => (if e ∈ S ∩ H then (1 : ℝ) else 0) * v e)]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · intro ⟨heS, heH⟩; exact ⟨heH, heS, heH⟩
        · intro ⟨_, heS, heH⟩; exact ⟨heS, heH⟩
      rw [hsum_coe, ← hv_eval]
      exact hφ0
    let posList1 : Finset ℝ := H.image (fun e => x e / (|v e| + 1))
    let slackPairs : Finset (Fin k × Finset (Fin m)) :=
      Finset.univ.filter (fun p => ∑ e ∈ p.2, x e < (rank (M p.1) p.2 : ℝ))
    let posList2 : Finset ℝ := slackPairs.image (fun p =>
      ((rank (M p.1) p.2 : ℝ) - ∑ e ∈ p.2, x e) / (|∑ e ∈ p.2, v e| + 1))
    let allPos : Finset ℝ := insert 1 (posList1 ∪ posList2)
    have hallPos_pos : ∀ r ∈ allPos, 0 < r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · norm_num
      · rcases Finset.mem_union.mp hr' with hr1 | hr2
        · rcases Finset.mem_image.mp hr1 with ⟨e, heH, rfl⟩
          exact div_pos (hx_pos e heH) (by positivity)
        · rcases Finset.mem_image.mp hr2 with ⟨p, hp, rfl⟩
          have hlt := (Finset.mem_filter.mp hp).2
          exact div_pos (by linarith) (by positivity)
    let ε : ℝ := allPos.min' (Finset.insert_nonempty 1 _)
    have hε_pos : 0 < ε := hallPos_pos ε (Finset.min'_mem allPos _)
    have hε_le_1 : ∀ e ∈ H, ε ≤ x e / (|v e| + 1) := by
      intro e heH
      exact Finset.min'_le allPos _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heH)))
    have hε_le_2 : ∀ i (S : Finset (Fin m)), ∑ e ∈ S, x e < (rank (M i) S : ℝ) →
        ε ≤ ((rank (M i) S : ℝ) - ∑ e ∈ S, x e) / (|∑ e ∈ S, v e| + 1) := by
      intro i S hlt
      have hp : (i, S) ∈ slackPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact Finset.min'_le allPos _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    have hfeas : ∀ s : ℝ, |s| = ε → x + s • v ∈ Poly M A := by
      intro s hs
      have hrank_ok : ∀ i (S : Finset (Fin m)),
          ∑ e ∈ S, (x + s • v) e ≤ (rank (M i) S : ℝ) := by
        intro i S
        have hsum_split : ∑ e ∈ S, (x + s • v) e = (∑ e ∈ S, x e) + s * ∑ e ∈ S, v e := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hsum_split]
        rcases eq_or_lt_of_le (hx_mem.1.2 i S) with htight | hlt
        · rw [hv_tight i S htight, mul_zero, add_zero, htight]
        · have hbound := hε_le_2 i S hlt
          have hden : 0 < |∑ e ∈ S, v e| + 1 := by positivity
          have h1 : ε * (|∑ e ∈ S, v e| + 1) ≤ (rank (M i) S : ℝ) - ∑ e ∈ S, x e :=
            (le_div_iff₀ hden).mp hbound
          have h2 : s * ∑ e ∈ S, v e ≤ |s * ∑ e ∈ S, v e| := le_abs_self _
          rw [abs_mul, hs] at h2
          nlinarith
      refine ⟨⟨fun e => ?_, hrank_ok⟩, fun e heA => ?_⟩
      · have hle1 : (x + s • v) e ≤ 1 := by
          have i0 : Fin k := ⟨0, by omega⟩
          have hr := hrank_ok i0 {e}
          simp only [Finset.sum_singleton] at hr
          have hrc : (rank (M i0) {e} : ℝ) ≤ 1 := by
            have := rank_le_card (M i0) {e}
            simp only [Finset.card_singleton] at this
            exact_mod_cast this
          linarith
        have hge0 : 0 ≤ (x + s • v) e := by
          by_cases heH : e ∈ H
          · have hbound := hε_le_1 e heH
            have hden : 0 < |v e| + 1 := by positivity
            have h1 : ε * (|v e| + 1) ≤ x e := (le_div_iff₀ hden).mp hbound
            have h2 : -(s * v e) ≤ |s * v e| := neg_le_abs _
            rw [abs_mul, hs] at h2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
          · simp [Pi.add_apply, Pi.smul_apply, hx_zero e heH, hv_zero_out e heH]
        exact ⟨hge0, hle1⟩
      · have heH : e ∉ H := fun h => heA (hH_sub h)
        simp [Pi.add_apply, Pi.smul_apply, hx_zero e heH, hv_zero_out e heH]
    have hp : x + ε • v ∈ Poly M A := hfeas ε (abs_of_pos hε_pos)
    have hm : x - ε • v ∈ Poly M A := by
      have h := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
      rwa [neg_smul, ← sub_eq_add_neg] at h
    have hzero : ε • v = 0 := hx_ext (ε • v) hp hm
    have hv0 : v = 0 := (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hε_pos)
    exact hv_ne hv0
  have hcard_eq : H.card = Module.finrank ℝ W := by
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hfin_iSup : Module.finrank ℝ W ≤ ∑ i : Fin k, Module.finrank ℝ (Wi i) := by
    have hfin_sup : ∀ (F : Finset (Fin k)),
        Module.finrank ℝ ↥(F.sup Wi) ≤ ∑ i ∈ F, Module.finrank ℝ (Wi i) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F' ha ihF =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (Wi a) (F'.sup Wi)
        omega
    have hsup_eq : W = Finset.univ.sup Wi := by
      simp [W, Finset.sup_eq_iSup]
    rw [hsup_eq]
    exact hfin_sup Finset.univ
  have hper_i : ∀ i : Fin k, (Module.finrank ℝ (Wi i) : ℝ) ≤ ∑ e ∈ H, x e := by
    intro i
    have hTi_empty : ∅ ∈ T i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset H), ?_⟩
      simp [rank_empty]
    have hTi_union : ∀ S₁ ∈ T i, ∀ S₂ ∈ T i, S₁ ∪ S₂ ∈ T i := by
      intro S₁ h1 S₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨h1sub, h1eq⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2sub, h2eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp h1sub) (Finset.mem_powerset.mp h2sub)), ?_⟩
      have hsum := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := x)
      have hsubm : (rank (M i) (S₁ ∩ S₂) : ℝ) + (rank (M i) (S₁ ∪ S₂) : ℝ) ≤
          (rank (M i) S₁ : ℝ) + (rank (M i) S₂ : ℝ) := by
        exact_mod_cast rank_submod (M i) S₁ S₂
      have hle_u := hx_mem.1.2 i (S₁ ∪ S₂)
      have hle_i := hx_mem.1.2 i (S₁ ∩ S₂)
      linarith
    have hTi_inter : ∀ S₁ ∈ T i, ∀ S₂ ∈ T i, S₁ ∩ S₂ ∈ T i := by
      intro S₁ h1 S₂ h2
      rcases Finset.mem_filter.mp h1 with ⟨h1sub, h1eq⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2sub, h2eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans Finset.inter_subset_left (Finset.mem_powerset.mp h1sub)), ?_⟩
      have hsum := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := x)
      have hsubm : (rank (M i) (S₁ ∩ S₂) : ℝ) + (rank (M i) (S₁ ∪ S₂) : ℝ) ≤
          (rank (M i) S₁ : ℝ) + (rank (M i) S₂ : ℝ) := by
        exact_mod_cast rank_submod (M i) S₁ S₂
      have hle_u := hx_mem.1.2 i (S₁ ∪ S₂)
      have hle_i := hx_mem.1.2 i (S₁ ∩ S₂)
      linarith
    have hle := finrank_tight_family_le (M i) H x hx_pos (T i)
      (fun S hS => Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      (fun S hS => (Finset.mem_filter.mp hS).2) hTi_empty hTi_union hTi_inter
    have hU_sub : (T i).biUnion id ⊆ H := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨S, hST, heS⟩
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hST).1 heS
    have hsum_le : ∑ e ∈ (T i).biUnion id, x e ≤ ∑ e ∈ H, x e :=
      Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun e heH _ => le_of_lt (hx_pos e heH)
    exact le_trans hle hsum_le
  calc
    (H.card : ℝ) = (Module.finrank ℝ W : ℝ) := by exact_mod_cast hcard_eq
    _ ≤ ((∑ i : Fin k, Module.finrank ℝ (Wi i) : ℕ) : ℝ) := by exact_mod_cast hfin_iSup
    _ = ∑ i : Fin k, (Module.finrank ℝ (Wi i) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin k, ∑ e ∈ H, x e := Finset.sum_le_sum fun i _ => hper_i i
    _ = (k : ℝ) * ∑ e ∈ H, x e := by simp

private lemma layer_lemma {k m : ℕ} (hk : 2 ≤ k) (M : Fin k → Matroid (Fin m))
    (A : Finset (Fin m)) (x : Fin m → ℝ) (hx_mem : x ∈ Poly M A)
    (hx_ext : ∀ v : Fin m → ℝ, x + v ∈ Poly M A → x - v ∈ Poly M A → v = 0) :
    let X := ∑ e ∈ A, x e
    let d : Fin m → ℝ := fun e => (k : ℝ) - ((k : ℝ) - 1) * x e
    (∑ e ∈ A, d e * x e) ≤ ((k : ℝ) - 1 + 1 / (k : ℝ)) * X ∧
    ∀ I : Finset (Fin m), I ⊆ A →
      (∀ i, (M i).Indep (I : Set (Fin m))) →
      (∀ e ∈ A, e ∉ I → ¬ ∀ i, (M i).Indep (insert e (I : Set (Fin m)))) →
      X ≤ ∑ e ∈ I, d e := by
  classical
  intro X d
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  set H := A.filter (fun e => 0 < x e)
  have hH_sub : H ⊆ A := Finset.filter_subset _ A
  have hx_zero_A : ∀ e ∈ A, e ∉ H → x e = 0 := by
    intro e heA heH
    have hnot : ¬ (0 < x e) := fun h => heH (Finset.mem_filter.mpr ⟨heA, h⟩)
    have hge := (hx_mem.1.1 e).1
    linarith
  have hX_eq : X = ∑ e ∈ H, x e := by
    symm
    exact Finset.sum_subset hH_sub hx_zero_A
  have hsq_eq : ∑ e ∈ A, x e ^ 2 = ∑ e ∈ H, x e ^ 2 := by
    symm
    refine Finset.sum_subset hH_sub fun e heA heH => ?_
    rw [hx_zero_A e heA heH]
    ring
  constructor
  · have hcs : X ^ 2 ≤ (H.card : ℝ) * ∑ e ∈ H, x e ^ 2 := by
      rw [hX_eq]
      have h := sq_sum_le_card_mul_sum_sq (s := H) (f := x)
      simpa using h
    have hdens : (H.card : ℝ) ≤ (k : ℝ) * X := by
      rw [hX_eq]
      exact extreme_density_bound hk M A x hx_mem hx_ext
    have hsq_lb : X / (k : ℝ) ≤ ∑ e ∈ A, x e ^ 2 := by
      rw [hsq_eq]
      by_cases hX0 : X = 0
      · rw [hX0, zero_div]
        exact Finset.sum_nonneg fun e _ => sq_nonneg (x e)
      · have hX_pos : 0 < X := by
          have hnn : 0 ≤ X := Finset.sum_nonneg fun e _ => (hx_mem.1.1 e).1
          exact lt_of_le_of_ne hnn (Ne.symm hX0)
        have h1 : X ^ 2 ≤ (k : ℝ) * X * ∑ e ∈ H, x e ^ 2 :=
          le_trans hcs (mul_le_mul_of_nonneg_right hdens
            (Finset.sum_nonneg fun e _ => sq_nonneg (x e)))
        rw [div_le_iff₀ hk_pos]
        nlinarith
    have hdx : ∑ e ∈ A, d e * x e = (k : ℝ) * X - ((k : ℝ) - 1) * ∑ e ∈ A, x e ^ 2 := by
      dsimp only [d, X]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hdx]
    have h1 : ((k : ℝ) - 1) * (X / (k : ℝ)) ≤ ((k : ℝ) - 1) * ∑ e ∈ A, x e ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_lb hk1_nn
    have h2 : ((k : ℝ) - 1 + 1 / (k : ℝ)) * X = (k : ℝ) * X - ((k : ℝ) - 1) * (X / (k : ℝ)) := by
      field_simp
      ring
    linarith
  · intro I hIA hIind hImax
    let C : Fin k → Finset (Fin m) := fun i =>
      Finset.univ.filter (fun e => e ∈ I ∨ ¬ (M i).Indep (insert e (I : Set (Fin m))))
    have hCI : ∀ i, I ⊆ C i := fun i e heI =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl heI⟩
    have hCrank : ∀ i, ∑ e ∈ C i, x e ≤ (I.card : ℝ) := by
      intro i
      have hrc : rank (M i) (C i) ≤ I.card := by
        simpa [C] using rank_closure_le_card (M i) I (hIind i)
      exact le_trans (hx_mem.1.2 i (C i)) (by exact_mod_cast hrc)
    have hcover : ∀ e ∈ A, ∃ i : Fin k, e ∈ C i := by
      intro e heA
      by_cases heI : e ∈ I
      · exact ⟨⟨0, by omega⟩, hCI _ heI⟩
      · have hnot := hImax e heA heI
        push Not at hnot
        rcases hnot with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hi⟩⟩
    have hpt : ∀ e ∈ A,
        x e + (if e ∈ I then ((k : ℝ) - 1) * x e else 0) ≤
          ∑ i : Fin k, if e ∈ C i then x e else 0 := by
      intro e heA
      have hxnn : 0 ≤ x e := (hx_mem.1.1 e).1
      by_cases heI : e ∈ I
      · simp only [heI, ite_true]
        have hall : ∑ i : Fin k, (if e ∈ C i then x e else 0) = (k : ℝ) * x e := by
          have : ∀ i : Fin k, (if e ∈ C i then x e else 0) = x e := fun i =>
            ite_eq_left (hCI i heI)
          simp [this]
        rw [hall]
        ring_nf
        exact le_refl _
      · simp only [heI, ite_false, add_zero]
        obtain ⟨i₀, hi₀⟩ := hcover e heA
        have h1 : x e = (if e ∈ C i₀ then x e else 0) := (ite_eq_left hi₀).symm
        conv_lhs => rw [h1]
        exact Finset.single_le_sum (f := fun i => if e ∈ C i then x e else 0)
          (fun i _ => by split_ifs <;> linarith) (Finset.mem_univ i₀)
    have hsum_A : X + ((k : ℝ) - 1) * ∑ e ∈ I, x e ≤ ∑ i : Fin k, ∑ e ∈ C i, x e := by
      have hlhs : X + ((k : ℝ) - 1) * ∑ e ∈ I, x e =
          ∑ e ∈ A, (x e + if e ∈ I then ((k : ℝ) - 1) * x e else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hfilt : A.filter (fun e => e ∈ I) = I := by
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hIA h, h⟩⟩
        rw [hfilt, Finset.mul_sum]
      rw [hlhs]
      calc
        ∑ e ∈ A, (x e + if e ∈ I then ((k : ℝ) - 1) * x e else 0)
            ≤ ∑ e ∈ A, ∑ i : Fin k, (if e ∈ C i then x e else 0) := Finset.sum_le_sum hpt
        _ = ∑ i : Fin k, ∑ e ∈ A, (if e ∈ C i then x e else 0) := Finset.sum_comm
        _ ≤ ∑ i : Fin k, ∑ e ∈ C i, x e := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he => (Finset.mem_filter.mp he).2) (fun e _ _ => (hx_mem.1.1 e).1)
    have hsum_ub : ∑ i : Fin k, ∑ e ∈ C i, x e ≤ (k : ℝ) * (I.card : ℝ) := by
      calc
        ∑ i : Fin k, ∑ e ∈ C i, x e ≤ ∑ _i : Fin k, (I.card : ℝ) :=
          Finset.sum_le_sum fun i _ => hCrank i
        _ = (k : ℝ) * (I.card : ℝ) := by simp
    have hdi : ∑ e ∈ I, d e = (k : ℝ) * (I.card : ℝ) - ((k : ℝ) - 1) * ∑ e ∈ I, x e := by
      dsimp only [d]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      ring
    linarith

private lemma extend_to_maximal {k m : ℕ} (M : Fin k → Matroid (Fin m)) (A S : Finset (Fin m))
    (hSA : S ⊆ A) (hSind : ∀ i, (M i).Indep (S : Set (Fin m))) :
    ∃ I : Finset (Fin m), S ⊆ I ∧ I ⊆ A ∧
      (∀ i, (M i).Indep (I : Set (Fin m))) ∧
      (∀ e ∈ A, e ∉ I → ¬ ∀ i, (M i).Indep (insert e (I : Set (Fin m)))) := by
  classical
  let F := A.powerset.filter (fun I => S ⊆ I ∧ ∀ i, (M i).Indep (I : Set (Fin m)))
  have hSF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, Finset.Subset.rfl, hSind⟩
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card ⟨S, hSF⟩
  rcases Finset.mem_filter.mp hIF with ⟨hIA, hSI, hIind⟩
  refine ⟨I, hSI, Finset.mem_powerset.mp hIA, hIind, ?_⟩
  intro e heA heI hins
  have hIe_sub : insert e I ⊆ A := Finset.insert_subset heA (Finset.mem_powerset.mp hIA)
  have hIe_F : insert e I ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIe_sub,
      Finset.Subset.trans hSI (Finset.subset_insert e I), ?_⟩
    intro i
    simpa [Finset.coe_insert] using hins i
  have hcard := hImax (insert e I) hIe_F
  rw [Finset.card_insert_of_notMem heI] at hcard
  omega

private lemma local_ratio_induction {k m : ℕ} (hk : 2 ≤ k) (M : Fin k → Matroid (Fin m)) :
    ∀ n : ℕ, ∀ A : Finset (Fin m), A.card ≤ n →
      ∀ c : Fin m → ℝ, (∀ e ∈ A, 0 < c e) → (∀ e, e ∉ A → c e = 0) →
      ∃ I : Finset (Fin m), I ⊆ A ∧ (∀ i, (M i).Indep (I : Set (Fin m))) ∧
        ∀ y ∈ Poly M A, ∑ e, c e * y e ≤ ((k : ℝ) - 1 + 1 / (k : ℝ)) * ∑ e ∈ I, c e := by
  classical
  intro n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set α : ℝ := (k : ℝ) - 1 + 1 / (k : ℝ)
  have hα_pos : 0 < α := by
    have : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have : (0 : ℝ) < 1 / (k : ℝ) := div_pos one_pos hk_pos
    linarith
  induction n with
  | zero =>
    intro A hA c _ hc0
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    refine ⟨∅, Finset.empty_subset A, fun i => by simp, ?_⟩
    intro y _
    have h0 : ∑ e, c e * y e = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hc0 e (by rw [hAe]; exact Finset.notMem_empty e), zero_mul]
    rw [h0, Finset.sum_empty, mul_zero]
  | succ n ih =>
    intro A hA c hc_pos hc_zero
    by_cases hAe : A = ∅
    · exact ih A (by rw [hAe, Finset.card_empty]; exact Nat.zero_le n) c hc_pos hc_zero
    · obtain ⟨x, hx_mem, hx_max, hx_ext⟩ := poly_exists_extreme_opt M A c
      set X := ∑ e ∈ A, x e
      by_cases hX0 : X = 0
      · have hx_all0 : ∀ e, x e = 0 := by
          intro e
          by_cases heA : e ∈ A
          · have hnn : ∀ a ∈ A, 0 ≤ x a := fun a _ => (hx_mem.1.1 a).1
            exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hX0 e heA
          · exact hx_mem.2 e heA
        refine ⟨∅, Finset.empty_subset A, fun i => by simp, ?_⟩
        intro y hy
        have hle := hx_max y hy
        have hx0_sum : ∑ e, c e * x e = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [hx_all0 e, mul_zero]
        rw [Finset.sum_empty, mul_zero]
        linarith
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
        obtain ⟨hd_x, hd_I⟩ := layer_lemma hk M A x hx_mem hx_ext
        let d : Fin m → ℝ := fun e => (k : ℝ) - ((k : ℝ) - 1) * x e
        have hd_pos : ∀ e ∈ A, 0 < d e := by
          intro e _
          have hx1 := (hx_mem.1.1 e).2
          have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            linarith
          have : ((k : ℝ) - 1) * x e ≤ (k : ℝ) - 1 := by nlinarith
          dsimp only [d]
          linarith
        obtain ⟨e₀, he₀A, he₀_min⟩ := Finset.exists_min_image A (fun e => c e / d e) hAne
        let lam : ℝ := c e₀ / d e₀
        have hlam_pos : 0 < lam := div_pos (hc_pos e₀ he₀A) (hd_pos e₀ he₀A)
        let c' : Fin m → ℝ := fun e => if e ∈ A then c e - lam * d e else 0
        have hc'_nn : ∀ e, 0 ≤ c' e := by
          intro e
          by_cases heA : e ∈ A
          · simp only [c', heA, ite_true]
            have hle := he₀_min e heA
            have hmul := (le_div_iff₀ (hd_pos e heA)).mp hle
            linarith
          · simp [c', heA]
        have hc'_e₀ : c' e₀ = 0 := by
          simp only [c', he₀A, ite_true, lam]
          have hd0 : d e₀ ≠ 0 := ne_of_gt (hd_pos e₀ he₀A)
          field_simp
          ring
        let B := A.filter (fun e => 0 < c' e)
        have hB_ssub : B ⊂ A := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ A, ?_⟩
          intro heq
          have : e₀ ∈ B := heq ▸ he₀A
          have hpos := (Finset.mem_filter.mp this).2
          linarith
        have hB_card : B.card ≤ n := by
          have := Finset.card_lt_card hB_ssub
          omega
        have hc'_zero_out : ∀ e, e ∉ B → c' e = 0 := by
          intro e heB
          by_cases heA : e ∈ A
          · have hnot : ¬ (0 < c' e) := fun h => heB (Finset.mem_filter.mpr ⟨heA, h⟩)
            have hge := hc'_nn e
            linarith
          · simp [c', heA]
        obtain ⟨S, hSB, hSind, hSopt⟩ := ih B hB_card c'
          (fun e heB => (Finset.mem_filter.mp heB).2) hc'_zero_out
        obtain ⟨I, hSI, hIA, hIind, hImax⟩ :=
          extend_to_maximal M A S (Finset.Subset.trans hSB hB_ssub.subset) hSind
        have hI_d : X ≤ ∑ e ∈ I, d e := hd_I I hIA hIind hImax
        let xB : Fin m → ℝ := fun e => if e ∈ B then x e else 0
        have hxB_poly : xB ∈ Poly M B := by
          refine ⟨⟨fun e => ?_, fun i T => ?_⟩, fun e heB => by simp [xB, heB]⟩
          · by_cases heB : e ∈ B
            · simp only [xB, heB, ite_true]; exact hx_mem.1.1 e
            · simp [xB, heB]
          · calc
              ∑ e ∈ T, xB e ≤ ∑ e ∈ T, x e := by
                refine Finset.sum_le_sum fun e _ => ?_
                by_cases heB : e ∈ B
                · simp [xB, heB]
                · simp [xB, heB, (hx_mem.1.1 e).1]
              _ ≤ (rank (M i) T : ℝ) := hx_mem.1.2 i T
        have hc'_x_eq : ∑ e, c' e * x e = ∑ e, c' e * xB e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases heB : e ∈ B
          · simp [xB, heB]
          · rw [hc'_zero_out e heB, zero_mul, zero_mul]
        have hc'_S_le : ∑ e, c' e * x e ≤ α * ∑ e ∈ S, c' e := by
          rw [hc'_x_eq]
          exact hSopt xB hxB_poly
        have hc'_S_I : ∑ e ∈ S, c' e ≤ ∑ e ∈ I, c' e :=
          Finset.sum_le_sum_of_subset_of_nonneg hSI fun e _ _ => hc'_nn e
        have hc_split_x : ∑ e, c e * x e = (∑ e, c' e * x e) + lam * ∑ e ∈ A, d e * x e := by
          have h1 : ∑ e, c e * x e = ∑ e ∈ A, c e * x e := by
            symm
            refine Finset.sum_subset (Finset.subset_univ A) fun e _ heA => ?_
            rw [hc_zero e heA, zero_mul]
          have h2 : ∑ e, c' e * x e = ∑ e ∈ A, (c e - lam * d e) * x e := by
            symm
            calc
              ∑ e ∈ A, (c e - lam * d e) * x e = ∑ e ∈ A, c' e * x e :=
                Finset.sum_congr rfl fun e heA => by simp [c', heA]
              _ = ∑ e, c' e * x e := Finset.sum_subset (Finset.subset_univ A) fun e _ heA => by
                simp [c', heA]
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        have hc_split_I : ∑ e ∈ I, c e = (∑ e ∈ I, c' e) + lam * ∑ e ∈ I, d e := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e heI => ?_
          have heA : e ∈ A := hIA heI
          simp only [c', heA, ite_true]
          ring
        refine ⟨I, hIA, hIind, ?_⟩
        intro y hy
        have hy_le : ∑ e, c e * y e ≤ ∑ e, c e * x e := hx_max y hy
        have hstep1 : lam * ∑ e ∈ A, d e * x e ≤ lam * (α * X) :=
          mul_le_mul_of_nonneg_left hd_x (le_of_lt hlam_pos)
        have hstep2 : lam * (α * X) ≤ α * (lam * ∑ e ∈ I, d e) := by
          have := mul_le_mul_of_nonneg_left hI_d (le_of_lt (mul_pos hα_pos hlam_pos))
          linarith
        have hstep3 : α * ∑ e ∈ S, c' e ≤ α * ∑ e ∈ I, c' e :=
          mul_le_mul_of_nonneg_left hc'_S_I (le_of_lt hα_pos)
        nlinarith

end MatroidIntersectionLPGapUpper

theorem BR.solution : Boundless.Problems.Curated.MatroidIntersectionLPGap.Upper := by
  classical
  open MatroidIntersectionLPGapUpper in
  intro k m hk M w hw x hx
  let A : Finset (Fin m) := Finset.univ.filter (fun e => 0 < w e)
  let c : Fin m → ℝ := fun e => if e ∈ A then w e else 0
  have hc_pos : ∀ e ∈ A, 0 < c e := fun e heA => by
    simp only [c, heA, ite_true]
    exact (Finset.mem_filter.mp heA).2
  have hc_zero : ∀ e, e ∉ A → c e = 0 := fun e heA => by simp [c, heA]
  obtain ⟨I, hIA, hIind, hIopt⟩ := local_ratio_induction hk M A.card A (le_refl _) c hc_pos hc_zero
  let xA : Fin m → ℝ := fun e => if e ∈ A then x e else 0
  have hxA_poly : xA ∈ Poly M A := by
    refine ⟨⟨fun e => ?_, fun i S => ?_⟩, fun e heA => by simp [xA, heA]⟩
    · by_cases heA : e ∈ A
      · simp only [xA, heA, ite_true]; exact hx.1 e
      · simp [xA, heA]
    · calc
        ∑ e ∈ S, xA e ≤ ∑ e ∈ S, x e := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases heA : e ∈ A
          · simp [xA, heA]
          · simp [xA, heA, (hx.1 e).1]
        _ ≤ (Boundless.Problems.Curated.MatroidIntersectionLPGap.rank (M i) S : ℝ) := hx.2 i S
  have hwx : ∑ e, w e * x e = ∑ e, c e * xA e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heA : e ∈ A
    · simp [c, xA, heA]
    · have hw0 : w e = 0 := by
        have hnot : ¬ (0 < w e) := fun h => heA (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
        have hge := hw e
        linarith
      simp [c, xA, heA, hw0]
  have hwI : ∑ e ∈ I, c e = ∑ e ∈ I, w e :=
    Finset.sum_congr rfl fun e heI => by simp [c, hIA heI]
  refine ⟨I, hIind, ?_⟩
  rw [hwx, ← hwI]
  exact hIopt xA hxA_poly

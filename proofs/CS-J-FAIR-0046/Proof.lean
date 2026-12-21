import Boundless.Problems.Fair.ValueOfRandomizationStructured
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

namespace Boundless.Problems.Fair.ValueOfRandomizationStructured

open Finset

/-! No.No.No. Section 1: Within-Group Top-`d` Dominance Lemma & Proof of `Goal` -/

/-- For any finite group `G` and fractional vector `x ∈ [0,1]` with total mass `d : ℕ` on `G`,
there exists a subset `S ⊆ G` of size `d` whose sum of utilities dominates `∑_{i ∈ G} u_i x_i`. -/
private lemma exists_subset_dominating {n : ℕ} (G : Finset (Fin n)) (u x : Fin n → ℝ) (d : ℕ)
    (hx : ∀ i ∈ G, 0 ≤ x i ∧ x i ≤ 1) (hsum : ∑ i ∈ G, x i = (d : ℝ)) :
    ∃ S : Finset (Fin n), S ⊆ G ∧ S.card = d ∧ ∑ i ∈ G, u i * x i ≤ ∑ i ∈ S, u i := by
  have hd_le : d ≤ G.card := by
    have h1 : (d : ℝ) ≤ (G.card : ℝ) := by
      rw [← hsum]
      calc ∑ i ∈ G, x i ≤ ∑ _i ∈ G, (1 : ℝ) := Finset.sum_le_sum (fun i hi => (hx i hi).2)
        _ = (G.card : ℝ) := by simp
    exact_mod_cast h1
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨∅, Finset.empty_subset G, rfl, ?_⟩
    have hx0 : ∀ i ∈ G, x i = 0 := by
      have h0 : ∑ i ∈ G, x i = 0 := by simpa using hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => (hx i hi).1)).mp h0
    have hux0 : ∑ i ∈ G, u i * x i = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hx0 i hi, mul_zero])
    simp [hux0]
  · have hP_ne : (powersetCard d G).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := congrArg Finset.card hemp
      rw [Finset.card_powersetCard, Finset.card_empty] at hcard
      exact (Nat.choose_pos hd_le).ne' hcard
    obtain ⟨S, hS_mem, hS_max⟩ :=
      Finset.exists_max_image (powersetCard d G) (fun T => ∑ i ∈ T, u i) hP_ne
    rcases Finset.mem_powersetCard.mp hS_mem with ⟨hS_sub, hS_card⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Swap optimality: every item in S has utility ≥ every item in G \ S
    have hswap : ∀ i ∈ S, ∀ j ∈ G \ S, u j ≤ u i := by
      intro i hi j hj
      have hjG : j ∈ G := (Finset.mem_sdiff.mp hj).1
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hji : j ≠ i := fun h => hjS (h ▸ hi)
      let T : Finset (Fin n) := insert j (S.erase i)
      have hT_mem : T ∈ powersetCard d G := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hjG
          · exact hS_sub (Finset.mem_erase.mp ha').2
        · have hj_not : j ∉ S.erase i := fun h => hjS (Finset.mem_erase.mp h).2
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi, hS_card]
          omega
      have hle := hS_max T hT_mem
      have hsumT : ∑ a ∈ T, u a = u j + (∑ a ∈ S, u a - u i) := by
        have hj_not : j ∉ S.erase i := fun h => hjS (Finset.mem_erase.mp h).2
        rw [Finset.sum_insert hj_not, Finset.sum_erase_eq_sub hi]
      linarith
    -- Let t = min_{i ∈ S} u i; then u j ≤ t ≤ u i for all j ∈ G \ S, i ∈ S
    let t : ℝ := S.inf' hS_ne u
    have ht_le : ∀ i ∈ S, t ≤ u i := fun i hi => Finset.inf'_le u hi
    have hle_t : ∀ j ∈ G \ S, u j ≤ t := by
      intro j hj
      exact Finset.le_inf' hS_ne u (fun i hi => hswap i hi j hj)
    have hsplit : ∑ i ∈ G, u i * x i = (∑ i ∈ S, u i * x i) + ∑ j ∈ G \ S, u j * x j := by
      rw [← Finset.sum_sdiff hS_sub, add_comm]
    have hsplit_x : ∑ i ∈ G, x i = (∑ i ∈ S, x i) + ∑ j ∈ G \ S, x j := by
      rw [← Finset.sum_sdiff hS_sub, add_comm]
    have h1 : 0 ≤ ∑ i ∈ S, (u i - t) * (1 - x i) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (sub_nonneg.mpr (ht_le i hi)) (sub_nonneg.mpr (hx i (hS_sub hi)).2)
    have h2 : 0 ≤ ∑ j ∈ G \ S, (t - u j) * x j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (sub_nonneg.mpr (hle_t j hj)) (hx j (Finset.mem_sdiff.mp hj).1).1
    have hident : (∑ i ∈ S, u i) - (∑ i ∈ G, u i * x i) =
        (∑ i ∈ S, (u i - t) * (1 - x i)) + (∑ j ∈ G \ S, (t - u j) * x j) +
        t * ((d : ℝ) - ∑ i ∈ G, x i) := by
      have he1 : ∑ i ∈ S, (u i - t) * (1 - x i) =
          (∑ i ∈ S, u i) - (∑ i ∈ S, u i * x i) - t * (d : ℝ) + t * (∑ i ∈ S, x i) := by
        have hstep : ∀ i ∈ S, (u i - t) * (1 - x i) = u i - u i * x i - t + t * x i := by
          intro i _; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have he2 : ∑ j ∈ G \ S, (t - u j) * x j =
          t * (∑ j ∈ G \ S, x j) - (∑ j ∈ G \ S, u j * x j) := by
        have hstep : ∀ j ∈ G \ S, (t - u j) * x j = t * x j - u j * x j := by intro j _; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [he1, he2, hsplit, hsplit_x]
      ring
    refine ⟨S, hS_sub, hS_card, ?_⟩
    rw [hsum, sub_self, mul_zero, add_zero] at hident
    linarith

private lemma sum_fiberwise_fin {n m : ℕ} (g : Fin n → Fin m) (f : Fin n → ℝ) :
    ∑ j : Fin m, ∑ i ∈ univ.filter (fun i => g i = j), f i = ∑ i : Fin n, f i := by
  simp [Finset.sum_fiberwise_of_maps_to]

theorem goal_true : Goal := by
  intro n m k u g d hdk x hx hq
  rcases hx with ⟨hx_bnd, hx_sum⟩
  -- Since ∑_j d_j = k = ∑_j ∑_{g(i)=j} x_i and each group sum ≥ d_j, every group sum equals d_j
  have hgroup_eq : ∀ j : Fin m, ∑ i ∈ univ.filter (fun i => g i = j), x i = (d j : ℝ) := by
    have htot : ∑ j : Fin m, ((∑ i ∈ univ.filter (fun i => g i = j), x i) - (d j : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_fiberwise_fin, hx_sum, ← Nat.cast_sum, hdk, sub_self]
    have hnn : ∀ j ∈ (univ : Finset (Fin m)),
        0 ≤ (∑ i ∈ univ.filter (fun i => g i = j), x i) - (d j : ℝ) :=
      fun j _ => sub_nonneg.mpr (hq j)
    intro j
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot j (Finset.mem_univ j)
    linarith
  -- Apply within-group dominance to each group j
  have hS_ex : ∀ j : Fin m, ∃ S : Finset (Fin n),
      S ⊆ univ.filter (fun i => g i = j) ∧ S.card = d j ∧
      ∑ i ∈ univ.filter (fun i => g i = j), u i * x i ≤ ∑ i ∈ S, u i := fun j =>
    exists_subset_dominating (univ.filter (fun i => g i = j)) u x (d j)
      (fun i _ => hx_bnd i) (hgroup_eq j)
  choose S hS_sub hS_card hS_dom using hS_ex
  let y : Fin n → ℝ := fun i => if i ∈ S (g i) then 1 else 0
  have hy_group : ∀ j : Fin m,
      ∑ i ∈ univ.filter (fun i => g i = j), y i = (d j : ℝ) := by
    intro j
    have hcongr : ∑ i ∈ univ.filter (fun i => g i = j), y i =
        ∑ i ∈ univ.filter (fun i => g i = j), if i ∈ S j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgi : g i = j := (Finset.mem_filter.mp hi).2
      simp [y, hgi]
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : (univ.filter (fun i => g i = j)).filter (fun i => i ∈ S j) = S j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun hi => ⟨(Finset.mem_filter.mp (hS_sub j hi)).2, hi⟩⟩
    rw [hfilt, Finset.sum_const, hS_card j, nsmul_eq_mul, mul_one]
  have hy_util_group : ∀ j : Fin m,
      ∑ i ∈ univ.filter (fun i => g i = j), u i * y i = ∑ i ∈ S j, u i := by
    intro j
    have hcongr : ∑ i ∈ univ.filter (fun i => g i = j), u i * y i =
        ∑ i ∈ univ.filter (fun i => g i = j), if i ∈ S j then u i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgi : g i = j := (Finset.mem_filter.mp hi).2
      simp only [y, hgi]
      split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : (univ.filter (fun i => g i = j)).filter (fun i => i ∈ S j) = S j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun hi => ⟨(Finset.mem_filter.mp (hS_sub j hi)).2, hi⟩⟩
    rw [hfilt]
  refine ⟨y, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [y]
    split_ifs <;> simp
  · rw [← sum_fiberwise_fin g y]
    simp_rw [hy_group]
    rw [← Nat.cast_sum, hdk]
  · intro j
    rw [hy_group j]
  · unfold utility
    rw [← sum_fiberwise_fin g (fun i => u i * x i), ← sum_fiberwise_fin g (fun i => u i * y i)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hy_util_group j]
    exact hS_dom j

end Boundless.Problems.Fair.ValueOfRandomizationStructured

theorem BR.solution : Boundless.Problems.Fair.ValueOfRandomizationStructured.Goal :=
  Boundless.Problems.Fair.ValueOfRandomizationStructured.goal_true

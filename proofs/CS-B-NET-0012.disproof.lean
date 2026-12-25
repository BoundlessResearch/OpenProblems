import Boundless.Problems.Zip.DirectedObliviousRoutingRatio
import Mathlib.Tactic.LinearCombination

open Finset
open Boundless.Problems.Zip.DirectedObliviousRoutingRatio

private noncomputable def edgeFlow {n : ℕ} (a b : Fin n) (x : ℝ) : Fin n → Fin n → ℝ :=
  fun u v => if u = a ∧ v = b then x else 0

private lemma isFlow_edge {n : ℕ} {c : Cap n} {a b : Fin n} {x : ℝ} (hx : 0 ≤ x)
    (hxc : x ≤ c a b) : IsFlow c a b x (edgeFlow a b x) := by
  refine ⟨fun u v => ?_, fun u v huv => ?_, fun w => ?_⟩
  · unfold edgeFlow
    split_ifs
    · exact hx
    · exact le_rfl
  · unfold edgeFlow
    split_ifs with h
    · rw [h.1, h.2] at huv
      linarith
    · rfl
  · have hout : ∑ v, edgeFlow a b x w v = if w = a then x else 0 := by
      simp [edgeFlow, ite_and]
    have hin : ∑ u, edgeFlow a b x u w = if w = b then x else 0 := by
      simp [edgeFlow, ite_and]
    rw [hout, hin]
    split_ifs <;> ring

private lemma isFlow_trans {n : ℕ} {c : Cap n} {a b d : Fin n} {x : ℝ}
    {f g : Fin n → Fin n → ℝ} (hf : IsFlow c a b x f) (hg : IsFlow c b d x g) :
    IsFlow c a d x (fun u v => f u v + g u v) := by
  refine ⟨fun u v => add_nonneg (hf.1 u v) (hg.1 u v), fun u v huv => ?_, fun w => ?_⟩
  · simp only [hf.2.1 u v huv, hg.2.1 u v huv, add_zero]
  · simp only [Finset.sum_add_distrib]
    linear_combination hf.2.2 w + hg.2.2 w

private lemma isFlow_zero {n : ℕ} (c : Cap n) (a b : Fin n) :
    IsFlow c a b 0 (fun _ _ => 0) :=
  ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ => by simp⟩

private lemma isFlow_from_eq_zero {n : ℕ} {c : Cap n} {a b w : Fin n} {x : ℝ}
    {f : Fin n → Fin n → ℝ} (hf : IsFlow c a b x f) (ha : w ≠ a) (hb : w ≠ b)
    (hc : ∀ u, c u w = 0) (v : Fin n) : f w v = 0 := by
  have hin : ∑ u, f u w = 0 := Finset.sum_eq_zero fun u _ => hf.2.1 u w (hc u)
  have hsum : ∑ v, f w v = 0 := by simpa [hin, ha, hb] using hf.2.2 w
  exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hf.1 w v).mp hsum v (mem_univ v)

private lemma isFlow_to_eq_zero {n : ℕ} {c : Cap n} {a b w : Fin n} {x : ℝ}
    {f : Fin n → Fin n → ℝ} (hf : IsFlow c a b x f) (ha : w ≠ a) (hb : w ≠ b)
    (hc : ∀ v, c w v = 0) (u : Fin n) : f u w = 0 := by
  have hout : ∑ v, f w v = 0 := Finset.sum_eq_zero fun v _ => hf.2.1 w v (hc v)
  have hsum : ∑ u, f u w = 0 := by simpa [hout, ha, hb] using hf.2.2 w
  exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hf.1 u w).mp hsum u (mem_univ u)

private lemma single_pair_load {n : ℕ} {c : Cap n}
    {R : Fin n → Fin n → Fin n → Fin n → ℝ} {α : ℝ} (hR : Competitive c R α)
    {a b : Fin n} {x : ℝ} {f : Fin n → Fin n → ℝ} (hx : 0 ≤ x) (hf : IsFlow c a b x f)
    (hfc : ∀ u v, f u v ≤ c u v) (u v : Fin n) : x * R a b u v ≤ α * c u v := by
  have hD : ∀ s t : Fin n, 0 ≤ if s = a ∧ t = b then x else 0 := by
    intro s t
    split_ifs
    · exact hx
    · exact le_rfl
  have hF : ∀ s t : Fin n, IsFlow c s t (if s = a ∧ t = b then x else 0)
      (fun u v => if s = a ∧ t = b then f u v else 0) := by
    intro s t
    split_ifs with h
    · rw [h.1, h.2]
      exact hf
    · exact isFlow_zero c s t
  have hC : ∀ u v, (∑ s, ∑ t, if s = a ∧ t = b then f u v else 0) ≤ c u v := by
    intro u v
    simpa [ite_and] using hfc u v
  simpa [load, ite_and] using hR _ _ hD hF hC u v

private lemma direct_load {n : ℕ} {c : Cap n}
    {R : Fin n → Fin n → Fin n → Fin n → ℝ} {α : ℝ} (hR : Competitive c R α)
    {D : Fin n → Fin n → ℝ} (hD : ∀ s t, 0 ≤ D s t) (hDc : ∀ s t, D s t ≤ c s t)
    (u v : Fin n) : load D R u v ≤ α * c u v := by
  refine hR D (fun s t => edgeFlow s t (D s t)) hD
    (fun s t => isFlow_edge (hD s t) (hDc s t)) (fun u v => ?_) u v
  simpa [edgeFlow, ite_and] using hDc u v

private abbrev Node (k : ℕ) : Type := Fin k ⊕ Fin k ⊕ Bool

private abbrev Vtx (k : ℕ) : Type := Fin (2 * k + 2)

private noncomputable def node (k : ℕ) : Node k ≃ Vtx k :=
  Fintype.equivFinOfCardEq <| by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    ring

private noncomputable abbrev srcV (k : ℕ) (i : Fin k) : Vtx k := node k (.inl i)

private noncomputable abbrev dstV (k : ℕ) (j : Fin k) : Vtx k := node k (.inr (.inl j))

private noncomputable abbrev hubS (k : ℕ) : Vtx k := node k (.inr (.inr false))

private noncomputable abbrev hubT (k : ℕ) : Vtx k := node k (.inr (.inr true))

private noncomputable def nodeCap (k : ℕ) : Node k → Node k → ℝ
  | .inl _, .inr (.inl _) => 1
  | .inl _, .inr (.inr false) => k
  | .inr (.inr false), .inr (.inr true) => k
  | .inr (.inr true), .inr (.inl _) => k
  | _, _ => 0

private noncomputable def gadgetCap (k : ℕ) : Cap (2 * k + 2) :=
  fun u v => nodeCap k ((node k).symm u) ((node k).symm v)

private lemma gadgetCap_node (k : ℕ) (a b : Node k) :
    gadgetCap k (node k a) (node k b) = nodeCap k a b := by
  simp only [gadgetCap, Equiv.symm_apply_apply]

private lemma gadgetCap_nonneg (k : ℕ) (u v : Vtx k) : 0 ≤ gadgetCap k u v := by
  unfold gadgetCap nodeCap
  split <;> positivity

private lemma sum_node (k : ℕ) (g : Vtx k → ℝ) :
    ∑ u, g u = ∑ i, g (srcV k i) + (∑ j, g (dstV k j) + (g (hubT k) + g (hubS k))) := by
  rw [← (node k).sum_comp g, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]

private lemma direct_add_bottleneck (k : ℕ) (i j : Fin k) {f : Vtx k → Vtx k → ℝ}
    (hf : IsFlow (gadgetCap k) (srcV k i) (dstV k j) 1 f) :
    f (srcV k i) (dstV k j) + f (hubS k) (hubT k) = 1 := by
  have hz : ∀ a b : Node k, nodeCap k a b = 0 → f (node k a) (node k b) = 0 :=
    fun a b h => hf.2.1 _ _ ((gadgetCap_node k a b).trans h)
  have hsrc : ∀ i', i' ≠ i → ∀ v, f (srcV k i') v = 0 := by
    intro i' hi
    refine isFlow_from_eq_zero hf (by simpa using hi) (by simp) ?_
    refine (node k).surjective.forall.mpr fun u => (gadgetCap_node k _ _).trans ?_
    rcases u with _ | _ | _ | _ <;> rfl
  have hdst : ∀ j', j' ≠ j → ∀ u, f u (dstV k j') = 0 := by
    intro j' hj
    refine isFlow_to_eq_zero hf (by simp) (by simpa using hj) ?_
    refine (node k).surjective.forall.mpr fun v => (gadgetCap_node k _ _).trans ?_
    rcases v with _ | _ | _ | _ <;> rfl
  have hinDst : ∑ u, f u (dstV k j) = f (srcV k i) (dstV k j) + f (hubT k) (dstV k j) := by
    refine Fintype.sum_eq_add _ _ (by simp) ((node k).surjective.forall.mpr ?_)
    rintro (i' | j' | _ | _) ⟨h1, h2⟩
    · exact hsrc i' (by simpa using h1) _
    · exact hz _ _ rfl
    · exact hz _ _ rfl
    · exact absurd rfl h2
  have houtDst : ∑ v, f (dstV k j) v = 0 := by
    refine Fintype.sum_eq_zero _ ((node k).surjective.forall.mpr ?_)
    rintro (_ | _ | _ | _) <;> exact hz _ _ rfl
  have houtHub : ∑ v, f (hubT k) v = f (hubT k) (dstV k j) := by
    refine Fintype.sum_eq_single _ ((node k).surjective.forall.mpr ?_)
    rintro (i' | j' | _ | _) h1
    · exact hz _ _ rfl
    · exact hdst j' (by simpa using h1) _
    · exact hz _ _ rfl
    · exact hz _ _ rfl
  have hinHub : ∑ u, f u (hubT k) = f (hubS k) (hubT k) := by
    refine Fintype.sum_eq_single _ ((node k).surjective.forall.mpr ?_)
    rintro (i' | j' | _ | _) h1
    · exact hz _ _ rfl
    · exact hz _ _ rfl
    · exact absurd rfl h1
    · exact hz _ _ rfl
  have hconsDst := hf.2.2 (dstV k j)
  have hconsHub := hf.2.2 (hubT k)
  rw [houtDst, hinDst] at hconsDst
  rw [houtHub, hinHub] at hconsHub
  simp only [EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inr.injEq, ite_true, ite_false]
    at hconsDst hconsHub
  linarith

private noncomputable def detour (k : ℕ) (i j : Fin k) : Vtx k → Vtx k → ℝ :=
  fun u v => edgeFlow (srcV k i) (hubS k) k u v +
    (edgeFlow (hubS k) (hubT k) k u v + edgeFlow (hubT k) (dstV k j) k u v)

private lemma isFlow_detour (k : ℕ) (i j : Fin k) :
    IsFlow (gadgetCap k) (srcV k i) (dstV k j) k (detour k i j) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact isFlow_trans (isFlow_edge hk (gadgetCap_node k _ _).ge)
    (isFlow_trans (isFlow_edge hk (gadgetCap_node k _ _).ge)
      (isFlow_edge hk (gadgetCap_node k _ _).ge))

private lemma detour_le (k : ℕ) (i j : Fin k) :
    ∀ u v, detour k i j u v ≤ gadgetCap k u v := by
  refine (node k).surjective.forall₂.mpr ?_
  rintro (i' | j' | _ | _) (i'' | j'' | _ | _) <;> rw [gadgetCap_node] <;>
    simp [detour, edgeFlow, nodeCap] <;> split_ifs <;> simp

private noncomputable def nodeDemand (k : ℕ) : Node k → Node k → ℝ
  | .inl _, .inr (.inl _) => 1
  | _, _ => 0

private noncomputable def allPairs (k : ℕ) : Vtx k → Vtx k → ℝ :=
  fun s t => nodeDemand k ((node k).symm s) ((node k).symm t)

private lemma allPairs_node (k : ℕ) (a b : Node k) :
    allPairs k (node k a) (node k b) = nodeDemand k a b := by
  simp only [allPairs, Equiv.symm_apply_apply]

private lemma allPairs_nonneg (k : ℕ) (s t : Vtx k) : 0 ≤ allPairs k s t := by
  unfold allPairs nodeDemand
  split <;> positivity

private lemma allPairs_le (k : ℕ) : ∀ s t, allPairs k s t ≤ gadgetCap k s t := by
  refine (node k).surjective.forall₂.mpr ?_
  rintro (i | j | _ | _) (i' | j' | _ | _) <;> rw [gadgetCap_node, allPairs_node] <;>
    simp [nodeDemand, nodeCap]

private lemma load_allPairs (k : ℕ) (R : Vtx k → Vtx k → Vtx k → Vtx k → ℝ) (u v : Vtx k) :
    load (allPairs k) R u v = ∑ i, ∑ j, R (srcV k i) (dstV k j) u v := by
  simp only [load, sum_node, allPairs_node, nodeDemand, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]

private theorem half_le_ratio (k : ℕ) (hk : 0 < k)
    {R : Vtx k → Vtx k → Vtx k → Vtx k → ℝ} {α : ℝ} (hO : Oblivious (gadgetCap k) R)
    (hR : Competitive (gadgetCap k) R α) : (k : ℝ) / 2 ≤ α := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hunit : ∀ i j, R (srcV k i) (dstV k j) (srcV k i) (dstV k j) +
      R (srcV k i) (dstV k j) (hubS k) (hubT k) = 1 := fun i j =>
    direct_add_bottleneck k i j <| hO _ _
      ⟨_, isFlow_edge zero_le_one (gadgetCap_node k (.inl i) (.inr (.inl j))).ge⟩
  have hsingle : ∀ i j, (k : ℝ) * R (srcV k i) (dstV k j) (srcV k i) (dstV k j) ≤ α := by
    intro i j
    have h := single_pair_load hR hkR.le (isFlow_detour k i j) (detour_le k i j)
      (srcV k i) (dstV k j)
    rwa [gadgetCap_node, nodeCap, mul_one] at h
  have hpairs : ∑ i, ∑ j, R (srcV k i) (dstV k j) (hubS k) (hubT k) ≤ α * k := by
    have h := direct_load hR (allPairs_nonneg k) (allPairs_le k) (hubS k) (hubT k)
    rwa [load_allPairs, gadgetCap_node, nodeCap] at h
  have hlower : (k : ℝ) * (k * (k - α)) ≤
      k * ∑ i, ∑ j, R (srcV k i) (dstV k j) (hubS k) (hubT k) := by
    calc (k : ℝ) * (k * (k - α)) = ∑ _i : Fin k, ∑ _j : Fin k, ((k : ℝ) - α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, ∑ j, (k : ℝ) * R (srcV k i) (dstV k j) (hubS k) (hubT k) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          linear_combination hsingle i j - (k : ℝ) * hunit i j
      _ = k * ∑ i, ∑ j, R (srcV k i) (dstV k j) (hubS k) (hubT k) := by
          simp only [Finset.mul_sum]
  have h1 : (k : ℝ) * (k - α) ≤ α * k := (le_of_mul_le_mul_left hlower hkR).trans hpairs
  have h2 : (k : ℝ) - α ≤ α := le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) hkR
  linarith

theorem BR.solution : ¬ (Boundless.Problems.Zip.DirectedObliviousRoutingRatio.Goal) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * C ^ 2)
  obtain ⟨R, hO, hR⟩ := hC (2 * (m + 1) + 2) (gadgetCap (m + 1)) (gadgetCap_nonneg (m + 1))
  have h := half_le_ratio (m + 1) (Nat.succ_pos m) hO hR
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  push_cast at hsq
  nlinarith [sq_nonneg C, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

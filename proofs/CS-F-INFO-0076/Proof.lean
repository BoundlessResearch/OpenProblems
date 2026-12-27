import Boundless.Problems.Curated.HierarchicalSecureAggregationFullAssociation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Boundless.Problems.Curated.HierarchicalSecureAggregationFullAssociation

theorem BR.solution : Goal := by
  intro K hK F instF instFt L hL C hcor hrel _ hrates
  classical
  obtain ⟨hx, -, hz, -⟩ := hrates
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hpow : ∀ a b : ℕ, Fintype.card F ^ a ≤ Fintype.card F ^ b → a ≤ b :=
    fun a b h => (Nat.pow_le_pow_iff_right hq).1 h
  have hcard : ∀ (n : Fin K → ℕ),
      Fintype.card ((i : Fin K) → Fin (n i) → F) = Fintype.card F ^ ∑ i, n i := by
    intro n
    simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
  have hA : Fintype.card (Fin K → Fin C.lz → F) = Fintype.card F ^ (K * C.lz) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hKpos : 0 < K := by omega
  -- a key of positive probability
  have hS : ∃ z, C.p z ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := C.p_sum
    simp [h] at this
  obtain ⟨z0, hz0⟩ := hS
  -- Step 1: injectivity of each user's encoder for a fixed key
  have hinj : ∀ z, C.p z ≠ 0 → ∀ k, Function.Injective
      (fun (w : Fin L → F) (i : Fin K) => C.userEnc k i w (C.keyGen z k)) := by
    intro z hzp k w w' hww
    have hv : C.serverView (Pi.single k w) z = C.serverView (Pi.single k w') z := by
      funext i
      simp only [Scheme.serverView]
      congr 1
      funext j
      simp only [Scheme.relayView]
      by_cases hj : j = k
      · subst hj
        simp only [Pi.single_eq_same]
        exact congrFun hww i
      · simp only [Pi.single_eq_of_ne hj]
    have h1 := hcor (Pi.single k w) z hzp
    have h2 := hcor (Pi.single k w') z hzp
    rw [hv] at h1
    have := h1.symm.trans h2
    simpa [Finset.sum_pi_single'] using this
  -- Step 2: each user sends exactly L symbols, encoders are bijective
  have hsumx : ∀ k, ∑ i, C.lx k i = L := by
    intro k
    apply le_antisymm (hx k)
    apply hpow
    calc Fintype.card F ^ L = Fintype.card (Fin L → F) := by simp
      _ ≤ Fintype.card ((i : Fin K) → Fin (C.lx k i) → F) :=
          Fintype.card_le_of_injective _ (hinj z0 hz0 k)
      _ = Fintype.card F ^ ∑ i, C.lx k i := hcard (C.lx k)
  have hbij : ∀ z, C.p z ≠ 0 → ∀ k, Function.Bijective
      (fun (w : Fin L → F) (i : Fin K) => C.userEnc k i w (C.keyGen z k)) := by
    intro z hzp k
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj z hzp k, ?_⟩
    rw [hcard (C.lx k), hsumx k]
    simp
  have hcoord : ∀ z, C.p z ≠ 0 → ∀ k i, Function.Surjective
      (fun w : Fin L → F => C.userEnc k i w (C.keyGen z k)) := by
    intro z hzp k i t
    obtain ⟨w, hw⟩ := (hbij z hzp k).2
      (Function.update (fun j (_ : Fin (C.lx k j)) => (0 : F)) i t)
    refine ⟨w, ?_⟩
    have := congrFun hw i
    simpa using this
  -- Step 3: support transfer from relay security
  have hsupp : ∀ (i : Fin K) (W W' : Fin K → Fin L → F) obs,
      (∃ z, C.p z ≠ 0 ∧ C.relayView W' z i = obs) →
        ∃ z, C.p z ≠ 0 ∧ C.relayView W z i = obs := by
    intro i W W' obs ⟨z, hzp, hzo⟩
    have key := hrel i W W' obs
    by_contra hne
    simp only [not_exists, not_and] at hne
    rw [Finset.sum_eq_zero] at key
    · exact (ne_of_lt (Finset.sum_pos' (fun z _ => C.p_nonneg z)
        ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzo⟩,
          lt_of_le_of_ne (C.p_nonneg z) (Ne.symm hzp)⟩)) key
    · intro z' hz'm
      rw [Finset.mem_filter] at hz'm
      by_contra hpz
      exact hne z' hpz hz'm.2
  -- Step 4: every observation of every relay is reachable for every input
  have hall : ∀ i (W : Fin K → Fin L → F) (obs : (k : Fin K) → Fin (C.lx k i) → F),
      ∃ z, C.p z ≠ 0 ∧ C.relayView W z i = obs := by
    intro i W obs
    choose g hg using fun k => hcoord z0 hz0 k i (obs k)
    exact hsupp i W g obs ⟨z0, hz0, funext fun k => hg k⟩
  have hm : ∀ i, ∑ k, C.lx k i ≤ K * C.lz := by
    intro i
    apply hpow
    have hs : Function.Surjective (fun (c : Fin K → Fin C.lz → F) (k : Fin K) =>
        C.userEnc k i ((0 : Fin K → Fin L → F) k) (c k)) := by
      intro obs
      obtain ⟨z, -, hzo⟩ := hall i 0 obs
      exact ⟨C.keyGen z, hzo⟩
    calc Fintype.card F ^ ∑ k, C.lx k i
        = Fintype.card ((k : Fin K) → Fin (C.lx k i) → F) := (hcard (fun k => C.lx k i)).symm
      _ ≤ Fintype.card (Fin K → Fin C.lz → F) := Fintype.card_le_of_surjective _ hs
      _ = Fintype.card F ^ (K * C.lz) := hA
  -- Step 5: counting
  have hsumm : ∑ i, ∑ k, C.lx k i = K * L := by
    rw [Finset.sum_comm]
    simp [hsumx]
  have hall_eq : ∀ i, ∑ k, C.lx k i = K * C.lz := by
    intro i
    by_contra hne
    have hlt : ∑ i, ∑ k, C.lx k i < ∑ _i : Fin K, K * C.lz :=
      Finset.sum_lt_sum (fun j _ => hm j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hm i) hne⟩
    rw [hsumm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    exact absurd hlt (not_lt.2 (Nat.mul_le_mul_left K hz))
  have hLle : K * L ≤ K * (K * C.lz) := by
    rw [← hsumm]
    calc ∑ i, ∑ k, C.lx k i ≤ ∑ _i : Fin K, K * C.lz := Finset.sum_le_sum (fun j _ => hm j)
      _ = K * (K * C.lz) := by simp
  have hKL : K * C.lz = L := le_antisymm hz (Nat.le_of_mul_le_mul_left hLle hKpos)
  have hlz : 0 < C.lz := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hKL
    omega)
  -- Step 6: at a fixed relay the key-to-view map is bijective
  obtain ⟨i0, -⟩ : ∃ i0 : Fin K, True := ⟨⟨0, hKpos⟩, trivial⟩
  have hpsi : ∀ W : Fin K → Fin L → F, Function.Injective
      (fun (c : Fin K → Fin C.lz → F) (k : Fin K) => C.userEnc k i0 (W k) (c k)) := by
    intro W
    have hs : Function.Surjective
        (fun (c : Fin K → Fin C.lz → F) (k : Fin K) => C.userEnc k i0 (W k) (c k)) := by
      intro obs
      obtain ⟨z, -, hzo⟩ := hall i0 W obs
      exact ⟨C.keyGen z, hzo⟩
    have hc : Fintype.card (Fin K → Fin C.lz → F) =
        Fintype.card ((k : Fin K) → Fin (C.lx k i0) → F) := by
      rw [hA, ← hall_eq i0]
      exact (hcard (fun k => C.lx k i0)).symm
    exact ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs, hc⟩).1
  have hkeys : ∀ c : Fin K → Fin C.lz → F, ∃ z, C.p z ≠ 0 ∧ C.keyGen z = c := by
    intro c
    obtain ⟨z, hzp, hzo⟩ :=
      hall i0 0 (fun k => C.userEnc k i0 ((0 : Fin K → Fin L → F) k) (c k))
    exact ⟨z, hzp, @hpsi 0 (C.keyGen z) c hzo⟩
  -- Step 7: collision
  obtain ⟨k0, -⟩ : ∃ k0 : Fin K, True := ⟨⟨0, hKpos⟩, trivial⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin C.lz → F, a ≠ C.keyGen z0 k0 := by
    refine ⟨Function.update (C.keyGen z0 k0) ⟨0, hlz⟩ (C.keyGen z0 k0 ⟨0, hlz⟩ + 1),
      fun h => ?_⟩
    have := congrFun h ⟨0, hlz⟩
    simp at this
  obtain ⟨z', hz'p, hz'k⟩ := hkeys (Function.update (C.keyGen z0) k0 a)
  have hkey' : C.keyGen z' k0 = a := by
    rw [hz'k, Function.update_self]
  obtain ⟨w', hw'⟩ := (hbij z' hz'p k0).2
    (fun i => C.userEnc k0 i ((0 : Fin K → Fin L → F) k0) (C.keyGen z0 k0))
  have hview : C.serverView (Function.update (0 : Fin K → Fin L → F) k0 w') z' =
      C.serverView 0 z0 := by
    funext i
    simp only [Scheme.serverView]
    congr 1
    funext k
    simp only [Scheme.relayView]
    by_cases hk : k = k0
    · subst hk
      simp only [Function.update_self]
      exact congrFun hw' i
    · rw [Function.update_of_ne hk, hz'k, Function.update_of_ne hk]
  have h1 := hcor (Function.update (0 : Fin K → Fin L → F) k0 w') z' hz'p
  have h2 := hcor 0 z0 hz0
  rw [hview, h2] at h1
  have hw0 : w' = 0 := by
    simp [Finset.sum_update_of_mem] at h1
    exact h1.symm
  subst hw0
  apply ha
  have heq := @hpsi 0 (Function.update (C.keyGen z0) k0 a) (C.keyGen z0) (by
    funext k
    by_cases hk : k = k0
    · subst hk
      simp only [Function.update_self]
      rw [← hkey']
      exact congrFun hw' i0
    · simp only [Function.update_of_ne hk])
  have := congrFun heq k0
  simpa using this

import Boundless.Problems.OL.SwapRegretHiddenArm
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.Pi

open scoped ENNReal
open Boundless.Problems.OL.SwapRegretHiddenArm

private lemma history_support_finite_and_len {n : ℕ} (L : Learner n) (ℓ : ℕ → Fin n → ℝ) :
    ∀ t : ℕ, (history L ℓ t).support.Finite ∧ ∀ h ∈ (history L ℓ t).support, h.length = t := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [history, PMF.support_pure]
      exact Set.finite_singleton []
    · intro h hh
      simp only [history, PMF.support_pure, Set.mem_singleton_iff] at hh
      simp [hh]
  | succ t ih =>
    rcases ih with ⟨hfin, hlen⟩
    have hsub : (history L ℓ (t + 1)).support ⊆
        ⋃ h ∈ (history L ℓ t).support, Set.range (fun a : Fin n => h ++ [(a, ℓ t a)]) := by
      intro h' hh'
      simp only [history, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hh'
      rcases hh' with ⟨h, hh, a, _, rfl⟩
      exact Set.mem_biUnion hh ⟨a, rfl⟩
    refine ⟨(hfin.biUnion fun h _ => Set.finite_range _).subset hsub, ?_⟩
    intro h' hh'
    simp only [history, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hh'
    rcases hh' with ⟨h, hh, a, _, rfl⟩
    simp [hlen h hh]

private lemma sum_toReal_history_eq_one {n : ℕ} (L : Learner n) (ℓ : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ h ∈ (history_support_finite_and_len L ℓ T).1.toFinset, ((history L ℓ T) h).toReal = 1 := by
  let S : Finset (List (Fin n × ℝ)) := (history_support_finite_and_len L ℓ T).1.toFinset
  have hsum_enn : ∑ h ∈ S, (history L ℓ T) h = 1 := by
    rw [← PMF.tsum_coe (history L ℓ T)]
    symm
    exact tsum_eq_sum fun h hh => by
      by_contra hne
      apply hh
      exact (Set.Finite.mem_toFinset _).mpr ((PMF.mem_support_iff _ _).mpr hne)
  have hto := congrArg ENNReal.toReal hsum_enn
  rw [ENNReal.toReal_sum (fun h _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
  exact hto

/-! ### Section 2: Hidden-Arm Loss Family & Exact Avoidance Coupling -/

/-- Hidden-arm loss: arm `aStar` has loss 0, all other arms have loss 1. -/
private def lossStar {n : ℕ} (aStar : Fin n) : ℕ → Fin n → ℝ :=
  fun _ a => if a = aStar then 0 else 1

/-- All-ones reference loss sequence. -/
private def lossOne {n : ℕ} : ℕ → Fin n → ℝ :=
  fun _ _ => 1

private lemma bounded_lossStar {n : ℕ} (aStar : Fin n) : Bounded (lossStar aStar) := by
  intro _ a
  unfold lossStar
  split_ifs <;> norm_num

/-- Predicate that history `h` never played arm `aStar`. -/
private def Avoids {n : ℕ} (aStar : Fin n) (h : List (Fin n × ℝ)) : Prop :=
  ∀ p ∈ h, p.1 ≠ aStar

/-- Exact coupling: any history avoiding `aStar` has identical probability under `lossStar aStar`
and under the all-ones reference loss `lossOne`. -/
private lemma history_eq_of_avoids {n : ℕ} (L : Learner n) (aStar : Fin n) :
    ∀ (t : ℕ) (h : List (Fin n × ℝ)), Avoids aStar h →
      history L (lossStar aStar) t h = history L lossOne t h := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro h hav
    simp only [history, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun h0 => ?_
    by_cases h0av : Avoids aStar h0
    · rw [ih h0 h0av]
      congr 1
      refine tsum_congr fun a => ?_
      by_cases ha : a = aStar
      · have hne1 : h ≠ h0 ++ [(a, lossStar aStar t a)] := by
          intro heq
          exact hav (a, lossStar aStar t a) (by rw [heq]; simp) ha
        have hne2 : h ≠ h0 ++ [(a, lossOne t a)] := by
          intro heq
          exact hav (a, lossOne t a) (by rw [heq]; simp) ha
        simp only [hne1, hne2, ↓reduceIte]
      · have hloss : lossStar aStar t a = lossOne t a := by
          simp [lossStar, lossOne, ha]
        rw [hloss]
    · have hne1 : ∀ a : Fin n, h ≠ h0 ++ [(a, lossStar aStar t a)] := by
        intro a heq
        apply h0av
        intro p hp
        exact hav p (by rw [heq]; exact List.mem_append_left _ hp)
      have hne2 : ∀ a : Fin n, h ≠ h0 ++ [(a, lossOne t a)] := by
        intro a heq
        apply h0av
        intro p hp
        exact hav p (by rw [heq]; exact List.mem_append_left _ hp)
      simp only [hne1, hne2, ↓reduceIte]

/-! ### Section 3: Swap-Gap Evaluation for the Constant Swap Map `φ ≡ aStar` -/

private lemma foldr_indicator_nonneg {n : ℕ} (aStar : Fin n) (l : List (ℕ × (Fin n × ℝ))) :
    0 ≤ l.foldr (fun p acc => acc + (lossStar aStar p.1 p.2.1 - lossStar aStar p.1 aStar)) 0 := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldr_cons]
    have hstep : 0 ≤ lossStar aStar p.1 p.2.1 - lossStar aStar p.1 aStar := by
      simp only [lossStar, ↓reduceIte, sub_zero]
      split_ifs <;> norm_num
    linarith

private lemma foldr_indicator_of_avoids {n : ℕ} (aStar : Fin n) (l : List (ℕ × (Fin n × ℝ)))
    (hl : ∀ p ∈ l, p.2.1 ≠ aStar) :
    l.foldr (fun p acc => acc + (lossStar aStar p.1 p.2.1 - lossStar aStar p.1 aStar)) 0 = (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hp : p.2.1 ≠ aStar := hl p (by simp)
    have hps : ∀ q ∈ ps, q.2.1 ≠ aStar := fun q hq => hl q (by simp [hq])
    rw [List.foldr_cons, ih hps]
    simp only [lossStar, hp, ↓reduceIte, sub_zero, List.length_cons, Nat.cast_succ]

private lemma swapGap_const_nonneg {n : ℕ} (aStar : Fin n) (h : List (Fin n × ℝ)) :
    0 ≤ swapGap (lossStar aStar) (fun _ => aStar) h :=
  foldr_indicator_nonneg aStar ((List.range h.length).zip h)

private lemma swapGap_const_of_avoids {n : ℕ} (aStar : Fin n) (h : List (Fin n × ℝ))
    (hav : Avoids aStar h) :
    swapGap (lossStar aStar) (fun _ => aStar) h = (h.length : ℝ) := by
  unfold swapGap
  rw [foldr_indicator_of_avoids aStar]
  · simp
  · intro p hp
    exact hav p.2 (List.of_mem_zip hp).2

/-! ### Section 4: Counting Avoided Arms & Proof of `Lower` -/

private lemma card_avoided_ge {n T : ℕ} (h : List (Fin n × ℝ)) (hlen : h.length = T)
    [DecidablePred (fun aStar : Fin n => Avoids aStar h)] :
    n - T ≤ (Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card := by
  let visited : Finset (Fin n) := (h.map Prod.fst).toFinset
  have hvis_le : visited.card ≤ T := by
    calc visited.card ≤ (h.map Prod.fst).length := List.toFinset_card_le _
      _ = h.length := List.length_map _
      _ = T := hlen
  have hfilter_eq : Finset.univ.filter (fun aStar : Fin n => Avoids aStar h) =
      Finset.univ \ visited := by
    ext aStar
    rw [Finset.mem_filter, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, visited, List.mem_toFinset, List.mem_map, not_exists,
      not_and, Avoids]
    exact ⟨fun hav p hp hpa => hav p hp hpa, fun hnot p hp hpa => hnot p hp hpa⟩
  rw [hfilter_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  omega

theorem lower_true : Lower := by
  classical
  intro n T hTn L
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le T) hTn
  let S1 : Finset (List (Fin n × ℝ)) := (history_support_finite_and_len L lossOne T).1.toFinset
  -- Step 1: Lower-bound swapRegret L (lossStar aStar) T by T * P_{lossOne}[Avoids aStar]
  have hsr_ge : ∀ aStar : Fin n,
      (T : ℝ) * ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal ≤
        swapRegret L (lossStar aStar) T := by
    intro aStar
    let Sa : Finset (List (Fin n × ℝ)) :=
      (history_support_finite_and_len L (lossStar aStar) T).1.toFinset
    have hci : (∑' h, ((history L (lossStar aStar) T) h).toReal *
        swapGap (lossStar aStar) (fun _ => aStar) h) ≤ swapRegret L (lossStar aStar) T := by
      unfold swapRegret
      exact le_ciSup
        (Set.finite_range (fun φ : Fin n → Fin n =>
          ∑' h, ((history L (lossStar aStar) T) h).toReal * swapGap (lossStar aStar) φ h)).bddAbove
        (fun _ : Fin n => aStar)
    have htsum_eq : (∑' h, ((history L (lossStar aStar) T) h).toReal *
        swapGap (lossStar aStar) (fun _ => aStar) h) =
        ∑ h ∈ Sa, ((history L (lossStar aStar) T) h).toReal *
          swapGap (lossStar aStar) (fun _ => aStar) h := by
      refine tsum_eq_sum fun h hh => ?_
      have h0 : (history L (lossStar aStar) T) h = 0 := by
        by_contra hne
        apply hh
        exact (Set.Finite.mem_toFinset _).mpr ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]
    have hsub : S1.filter (Avoids aStar) ⊆ Sa := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hS1, hav⟩
      have hmem1 : h ∈ (history L lossOne T).support := (Set.Finite.mem_toFinset _).mp hS1
      have hne1 : (history L lossOne T) h ≠ 0 := (PMF.mem_support_iff _ _).mp hmem1
      have hnea : (history L (lossStar aStar) T) h ≠ 0 := by
        rw [history_eq_of_avoids L aStar T h hav]
        exact hne1
      exact (Set.Finite.mem_toFinset _).mpr ((PMF.mem_support_iff _ _).mpr hnea)
    have hsum_ge : ∑ h ∈ S1.filter (Avoids aStar),
          ((history L (lossStar aStar) T) h).toReal * swapGap (lossStar aStar) (fun _ => aStar) h ≤
        ∑ h ∈ Sa, ((history L (lossStar aStar) T) h).toReal *
          swapGap (lossStar aStar) (fun _ => aStar) h := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => ?_
      exact mul_nonneg ENNReal.toReal_nonneg (swapGap_const_nonneg aStar h)
    have hterm_eq : ∑ h ∈ S1.filter (Avoids aStar),
          ((history L (lossStar aStar) T) h).toReal * swapGap (lossStar aStar) (fun _ => aStar) h =
        (T : ℝ) * ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rcases Finset.mem_filter.mp hh with ⟨hS1, hav⟩
      have hmem1 : h ∈ (history L lossOne T).support := (Set.Finite.mem_toFinset _).mp hS1
      have hlen : h.length = T := (history_support_finite_and_len L lossOne T).2 h hmem1
      rw [history_eq_of_avoids L aStar T h hav, swapGap_const_of_avoids aStar h hav, hlen, mul_comm]
    linarith
  -- Step 2: Sum over all hidden arms aStar ∈ Fin n and swap the double sum
  have hsum_all : (T : ℝ) * ((n : ℝ) - (T : ℝ)) ≤
      ∑ aStar : Fin n, swapRegret L (lossStar aStar) T := by
    have h1 : (T : ℝ) * ∑ aStar : Fin n, ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal ≤
        ∑ aStar : Fin n, swapRegret L (lossStar aStar) T := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun aStar _ => hsr_ge aStar
    have hswap : ∑ aStar : Fin n, ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal =
        ∑ h ∈ S1, ((history L lossOne T) h).toReal *
          ((Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card : ℝ) := by
      have h1' : ∀ aStar : Fin n,
          ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal =
          ∑ h ∈ S1, if Avoids aStar h then ((history L lossOne T) h).toReal else 0 := by
        intro aStar; rw [Finset.sum_filter]
      simp_rw [h1']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hinner : ((n : ℝ) - (T : ℝ)) ≤
        ∑ h ∈ S1, ((history L lossOne T) h).toReal *
          ((Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card : ℝ) := by
      have hle_each : ∑ h ∈ S1, ((history L lossOne T) h).toReal * ((n : ℝ) - (T : ℝ)) ≤
          ∑ h ∈ S1, ((history L lossOne T) h).toReal *
            ((Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card : ℝ) := by
        refine Finset.sum_le_sum fun h hS1 => ?_
        have hlen : h.length = T :=
          (history_support_finite_and_len L lossOne T).2 h ((Set.Finite.mem_toFinset _).mp hS1)
        have hcard : ((n : ℝ) - (T : ℝ)) ≤
            ((Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card : ℝ) := by
          have hc := card_avoided_ge h hlen
          have hcast : ((n - T : ℕ) : ℝ) ≤
              ((Finset.univ.filter (fun aStar : Fin n => Avoids aStar h)).card : ℝ) := by
            exact_mod_cast hc
          rwa [Nat.cast_sub hTn.le] at hcast
        exact mul_le_mul_of_nonneg_left hcard ENNReal.toReal_nonneg
      rw [← Finset.sum_mul, sum_toReal_history_eq_one L lossOne T, one_mul] at hle_each
      exact hle_each
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have h2 : (T : ℝ) * ((n : ℝ) - (T : ℝ)) ≤
        (T : ℝ) * ∑ aStar : Fin n, ∑ h ∈ S1.filter (Avoids aStar), ((history L lossOne T) h).toReal := by
      rw [hswap]
      exact mul_le_mul_of_nonneg_left hinner hT_nn
    exact h2.trans h1
  -- Step 3: Averaging / pigeonhole over the n arms
  by_contra hnot
  push Not at hnot
  have hlt_each : ∀ aStar : Fin n,
      swapRegret L (lossStar aStar) T < (T : ℝ) * ((n : ℝ) - (T : ℝ)) / (n : ℝ) := fun aStar =>
    hnot (lossStar aStar) (bounded_lossStar aStar)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ aStar : Fin n, swapRegret L (lossStar aStar) T <
      ∑ _aStar : Fin n, ((T : ℝ) * ((n : ℝ) - (T : ℝ)) / (n : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne_univ (fun aStar _ => hlt_each aStar)
  have hsum_const : ∑ _aStar : Fin n, ((T : ℝ) * ((n : ℝ) - (T : ℝ)) / (n : ℝ)) =
      (T : ℝ) * ((n : ℝ) - (T : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    field_simp [hn_ne]
  linarith

theorem BR.solution : Boundless.Problems.OL.SwapRegretHiddenArm.Lower := lower_true

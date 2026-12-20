import Boundless.Problems.OL.SwitchBudgetOblivious

namespace BR

open Classical Finset Boundless.Problems.OL.SwitchBudgetOblivious

private noncomputable def histFinset {K : ℕ} (x : ℕ → Fin K → ℝ) :
    ℕ → Finset (List (Fin K × ℝ))
  | 0 => {[]}
  | t + 1 => (histFinset x t).biUnion fun h =>
      Finset.univ.image fun a : Fin K => h ++ [(a, x t a)]

private lemma history_eq_zero_of_not_mem {K : ℕ} (π : Learner K) (x : ℕ → Fin K → ℝ) :
    ∀ t h, h ∉ histFinset x t → history π x t h = 0
  | 0, h, hh => by
    have hne : h ≠ [] := by simpa [histFinset] using hh
    simp [history, PMF.pure_apply, hne]
  | t + 1, h, hh => by
    simp only [history, PMF.bind_apply, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun h₀ => ?_
    by_cases hm : h₀ ∈ histFinset x t
    · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => ?_)
      have hne : h ≠ h₀ ++ [(a, x t a)] := by
        intro heq
        apply hh
        rw [heq]
        exact Finset.mem_biUnion.mpr ⟨h₀, hm, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
      simp [hne]
    · exact mul_eq_zero_of_left (history_eq_zero_of_not_mem π x t h₀ hm) _

private lemma mem_histFinset_length {K : ℕ} (x : ℕ → Fin K → ℝ) :
    ∀ t h, h ∈ histFinset x t → h.length = t
  | 0, h, hh => by
    have heq : h = [] := by simpa [histFinset] using hh
    simp [heq]
  | t + 1, h, hh => by
    rcases Finset.mem_biUnion.mp hh with ⟨h₀, hm₀, ha⟩
    rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
    simp [mem_histFinset_length x t h₀ hm₀]

private lemma tsum_history_eq_sum {K : ℕ} (π : Learner K) (x : ℕ → Fin K → ℝ) (t : ℕ)
    (g : List (Fin K × ℝ) → ℝ) :
    ∑' h, (history π x t h).toReal * g h =
      ∑ h ∈ histFinset x t, (history π x t h).toReal * g h := by
  apply tsum_eq_sum
  intro h hh
  rw [history_eq_zero_of_not_mem π x t h hh]
  simp

private lemma history_sum_toReal_eq_one {K : ℕ} (π : Learner K) (x : ℕ → Fin K → ℝ) (t : ℕ) :
    ∑ h ∈ histFinset x t, (history π x t h).toReal = 1 := by
  have h1 : ∑' h, history π x t h = 1 := (history π x t).tsum_coe
  have hts : ∑' h, history π x t h = ∑ h ∈ histFinset x t, history π x t h :=
    tsum_eq_sum fun h hh => history_eq_zero_of_not_mem π x t h hh
  have h2 : ∑ h ∈ histFinset x t, history π x t h = 1 := hts.symm.trans h1
  have hne : ∀ h ∈ histFinset x t, history π x t h ≠ ⊤ := fun h _ => PMF.apply_ne_top _ h
  have := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at this
  exact this

private lemma pmf_sum_toReal_eq_one {K : ℕ} (p : PMF (Fin K)) :
    ∑ a : Fin K, (p a).toReal = 1 := by
  have hts : ∑' a : Fin K, p a = ∑ a : Fin K, p a := tsum_fintype _
  have h1 : ∑ a : Fin K, p a = 1 := hts.symm.trans p.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset (Fin K)), p a ≠ ⊤ := fun a _ => PMF.apply_ne_top p a
  have := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at this
  exact this

private lemma sum_pmf_pure_toReal {K : ℕ} (a0 : Fin K) (f : Fin K → ℝ) :
    ∑ a : Fin K, (PMF.pure a0 a).toReal * f a = f a0 := by
  rw [Finset.sum_eq_single a0]
  · simp [PMF.pure_apply]
  · intro a _ hne
    simp [PMF.pure_apply, hne]
  · intro hnot
    exact absurd (Finset.mem_univ a0) hnot

private lemma hist_expect_step {K : ℕ} (π : Learner K) (x : ℕ → Fin K → ℝ) (t : ℕ)
    (g : List (Fin K × ℝ) → ℝ) :
    ∑ h ∈ histFinset x (t + 1), (history π x (t + 1) h).toReal * g h =
      ∑ h ∈ histFinset x t, (history π x t h).toReal *
        ∑ a : Fin K, (π h a).toReal * g (h ++ [(a, x t a)]) := by
  have hval : ∀ h' : List (Fin K × ℝ),
      (history π x (t + 1) h').toReal =
        ∑ h ∈ histFinset x t, (history π x t h).toReal *
          ∑ a : Fin K, (π h a).toReal * (if h' = h ++ [(a, x t a)] then (1 : ℝ) else 0) := by
    intro h'
    have hdef : history π x (t + 1) h' =
        ∑ h ∈ histFinset x t, history π x t h *
          ∑ a : Fin K, if h' = h ++ [(a, x t a)] then π h a else 0 := by
      simp only [history, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_sum (s := histFinset x t)]
      · apply Finset.sum_congr rfl
        intro h _
        rw [tsum_fintype]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        by_cases hc : h' = h ++ [(a, x t a)] <;> simp [hc]
      · intro h hh
        exact mul_eq_zero_of_left (history_eq_zero_of_not_mem π x t h hh) _
    rw [hdef, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro h _
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
      · congr 1
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
      · intro a _
        split_ifs
        · exact PMF.apply_ne_top _ a
        · simp
    · intro h _
      refine ENNReal.mul_ne_top (PMF.apply_ne_top _ h) ?_
      refine ENNReal.sum_ne_top.mpr fun a _ => ?_
      split_ifs
      · exact PMF.apply_ne_top _ a
      · simp
  calc
    ∑ h' ∈ histFinset x (t + 1), (history π x (t + 1) h').toReal * g h'
        = ∑ h' ∈ histFinset x (t + 1),
            (∑ h ∈ histFinset x t, (history π x t h).toReal *
              ∑ a : Fin K, (π h a).toReal * (if h' = h ++ [(a, x t a)] then (1 : ℝ) else 0)) * g h' := by
            apply Finset.sum_congr rfl; intro h' _; rw [hval h']
    _ = ∑ h' ∈ histFinset x (t + 1), ∑ h ∈ histFinset x t,
          (history π x t h).toReal *
            ∑ a : Fin K, (π h a).toReal * ((if h' = h ++ [(a, x t a)] then (1 : ℝ) else 0) * g h') := by
            apply Finset.sum_congr rfl; intro h' _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro h _
            rw [mul_assoc, Finset.sum_mul]
            congr 1; apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ h ∈ histFinset x t, (history π x t h).toReal *
          ∑ a : Fin K, (π h a).toReal *
            ∑ h' ∈ histFinset x (t + 1), (if h' = h ++ [(a, x t a)] then (1 : ℝ) else 0) * g h' := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h _
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [← Finset.mul_sum]
    _ = ∑ h ∈ histFinset x t, (history π x t h).toReal *
          ∑ a : Fin K, (π h a).toReal * g (h ++ [(a, x t a)]) := by
            apply Finset.sum_congr rfl; intro h hh
            congr 1; apply Finset.sum_congr rfl; intro a _
            congr 1
            have hmem : h ++ [(a, x t a)] ∈ histFinset x (t + 1) :=
              Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
            rw [Finset.sum_eq_single (h ++ [(a, x t a)])]
            · simp
            · intro h' _ hne; simp [hne]
            · intro hnot; exact absurd hmem hnot

private lemma expRegret_eq_sub {K : ℕ} (π : Learner K) (x : ℕ → Fin K → ℝ) (n : ℕ) :
    expRegret π x n =
      (⨆ a : Fin K, ∑ t ∈ range n, x t a) -
        ∑ h ∈ histFinset x n, (history π x n h).toReal * (h.map Prod.snd).sum := by
  unfold expRegret pathRegret
  rw [tsum_history_eq_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, history_sum_toReal_eq_one, one_mul]

private lemma mem_histFinset_sum_bounds {K : ℕ} (x : ℕ → Fin K → ℝ)
    (hx : ∀ t a, 0 ≤ x t a ∧ x t a ≤ 1) :
    ∀ t h, h ∈ histFinset x t → 0 ≤ (h.map Prod.snd).sum ∧ (h.map Prod.snd).sum ≤ t
  | 0, h, hh => by
    have heq : h = [] := by simpa [histFinset] using hh
    simp [heq]
  | t + 1, h, hh => by
    rcases Finset.mem_biUnion.mp hh with ⟨h₀, hm₀, ha⟩
    rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
    have ih := mem_histFinset_sum_bounds x hx t h₀ hm₀
    have hxa := hx t a
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

private lemma zero_hist_sum_eq_zero {K : ℕ} :
    ∀ t h, h ∈ histFinset (fun _ (_ : Fin K) => (0 : ℝ)) t → (h.map Prod.snd).sum = 0
  | 0, h, hh => by
    have : h = [] := by simpa [histFinset] using hh
    simp [this]
  | t + 1, h, hh => by
    rcases Finset.mem_biUnion.mp hh with ⟨h₀, hm₀, ha⟩
    rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
    simp [zero_hist_sum_eq_zero t h₀ hm₀]

private lemma expRegret_bddAbove {K : ℕ} (hK : 2 ≤ K) (π : Learner K) (n r : ℕ) :
    BddAbove (Set.range fun x : Adv n K r => expRegret π x.1 n) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [expRegret_eq_sub]
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hsup : (⨆ a : Fin K, ∑ t ∈ range n, x.1 t a) ≤ n := by
    apply ciSup_le
    intro a
    calc
      ∑ t ∈ range n, x.1 t a ≤ ∑ _t ∈ range n, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => (x.2.1 t a).2
      _ = n := by simp
  have hsum_nonneg : 0 ≤ ∑ h ∈ histFinset x.1 n, (history π x.1 n h).toReal * (h.map Prod.snd).sum :=
    Finset.sum_nonneg fun h hh =>
      mul_nonneg ENNReal.toReal_nonneg (mem_histFinset_sum_bounds x.1 x.2.1 n h hh).1
  linarith

private lemma expRegret_bddBelow {K : ℕ} (hK : 2 ≤ K) (n r : ℕ) :
    BddBelow (Set.range fun π : Learner K => ⨆ x : Adv n K r, expRegret π x.1 n) := by
  refine ⟨-(n : ℝ), ?_⟩
  rintro _ ⟨π, rfl⟩
  dsimp only
  have hz : (fun _ (_ : Fin K) => (0 : ℝ)) ∈ Adv n K r := by
    refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [sw]
  have hle : expRegret π (fun _ _ => 0) n ≤ ⨆ x : Adv n K r, expRegret π x.1 n :=
    le_ciSup (expRegret_bddAbove hK π n r) ⟨fun _ _ => 0, hz⟩
  have hval : expRegret π (fun _ _ => 0) n = 0 := by
    have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    rw [expRegret_eq_sub]
    have h1 : (⨆ a : Fin K, ∑ _t ∈ range n, (0 : ℝ)) = 0 := by simp
    have h2 : ∑ h ∈ histFinset (fun _ (_ : Fin K) => (0 : ℝ)) n,
        (history π (fun _ _ => 0) n h).toReal * (h.map Prod.snd).sum = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      rw [zero_hist_sum_eq_zero n h hh, mul_zero]
    rw [h1, h2, sub_zero]
  linarith

private lemma sum_range_add_one_real (n : ℕ) :
    ∑ t ∈ range n, ((t + 1 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

-- ==================== LOWER BOUND ====================

private def spike {K : ℕ} (aStar : Fin K) : ℕ → Fin K → ℝ :=
  fun _ a => if a = aStar then 1 else 0

private def zeroPay {K : ℕ} : ℕ → Fin K → ℝ := fun _ _ => 0

private lemma spike_mem_Adv {K : ℕ} (aStar : Fin K) (n : ℕ) : spike aStar ∈ Adv n K 0 := by
  refine ⟨fun _ a => ?_, ?_⟩
  · unfold spike; split_ifs <;> norm_num
  · simp only [sw, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _
    simp only [not_not]
    rfl

private lemma zeroPay_mem_Adv {K : ℕ} (n : ℕ) : (zeroPay (K := K)) ∈ Adv n K 0 := by
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp only [sw, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _
  simp only [not_not]
  rfl

private lemma history_spike_eq_zeroPay_of_not_mem {K : ℕ} (π : Learner K) (aStar : Fin K) :
    ∀ t h, aStar ∉ h.map Prod.fst →
      history π (spike aStar) t h = history π zeroPay t h
  | 0, h, _ => rfl
  | t + 1, h', hh' => by
    simp only [history, PMF.bind_apply, PMF.map_apply]
    apply tsum_congr
    intro h
    by_cases hmem : aStar ∈ h.map Prod.fst
    · have hzero : ∀ x : ℕ → Fin K → ℝ,
          (∑' a : Fin K, if h' = h ++ [(a, x t a)] then π h a else 0) = 0 := by
        intro x
        refine tsum_eq_zero_iff.mpr fun a => ?_
        have hne : h' ≠ h ++ [(a, x t a)] := by
          intro heq
          apply hh'
          rw [heq, List.map_append]
          exact List.mem_append_left _ hmem
        simp [hne]
      have h1 : history π (spike aStar) t h *
          (∑' a : Fin K, if h' = h ++ [(a, spike aStar t a)] then π h a else 0) = 0 :=
        mul_eq_zero_of_right _ (hzero (spike aStar))
      have h2 : history π zeroPay t h *
          (∑' a : Fin K, if h' = h ++ [(a, zeroPay t a)] then π h a else 0) = 0 :=
        mul_eq_zero_of_right _ (hzero zeroPay)
      convert h1.trans h2.symm
    · rw [history_spike_eq_zeroPay_of_not_mem π aStar t h hmem]
      congr 1
      apply tsum_congr
      intro a
      by_cases ha : a = aStar
      · subst ha
        have hne1 : h' ≠ h ++ [(a, spike a t a)] := by
          intro heq; apply hh'; rw [heq]; simp
        have hne2 : h' ≠ h ++ [(a, zeroPay t a)] := by
          intro heq; apply hh'; rw [heq]; simp
        simp [hne1, hne2]
      · simp only [spike, zeroPay, ha, ↓reduceIte]
        by_cases hc : h' = h ++ [(a, 0)] <;> simp [hc]

private lemma histFinset_spike_unseen_eq {K : ℕ} (aStar : Fin K) :
    ∀ t h, aStar ∉ h.map Prod.fst →
      (h ∈ histFinset (spike aStar) t ↔ h ∈ histFinset zeroPay t)
  | 0, h, _ => by simp [histFinset]
  | t + 1, h', hh' => by
    constructor <;> intro hm
    · rcases Finset.mem_biUnion.mp hm with ⟨h, hm₀, ha⟩
      rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
      have hnot_h : aStar ∉ h.map Prod.fst := fun hc => hh' (by simp [hc])
      have ha_ne : a ≠ aStar := fun hc => hh' (by simp [hc])
      have h0 : h ∈ histFinset zeroPay t :=
        (histFinset_spike_unseen_eq aStar t h hnot_h).mp hm₀
      have hsp : spike aStar t a = zeroPay t a := by simp [spike, zeroPay, ha_ne]
      rw [hsp]
      exact Finset.mem_biUnion.mpr ⟨h, h0, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    · rcases Finset.mem_biUnion.mp hm with ⟨h, hm₀, ha⟩
      rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
      have hnot_h : aStar ∉ h.map Prod.fst := fun hc => hh' (by simp [hc])
      have ha_ne : a ≠ aStar := fun hc => hh' (by simp [hc])
      have h0 : h ∈ histFinset (spike aStar) t :=
        (histFinset_spike_unseen_eq aStar t h hnot_h).mpr hm₀
      have hsp : zeroPay t a = spike aStar t a := by simp [spike, zeroPay, ha_ne]
      rw [hsp]
      exact Finset.mem_biUnion.mpr ⟨h, h0, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩

private lemma seen_prob_eq {K : ℕ} (π : Learner K) (aStar : Fin K) (t : ℕ) :
    ∑ h ∈ histFinset (spike aStar) t,
      (history π (spike aStar) t h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) =
    ∑ h ∈ histFinset zeroPay t,
      (history π zeroPay t h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) := by
  have hcomp : ∀ x : ℕ → Fin K → ℝ,
      ∑ h ∈ histFinset x t,
        (history π x t h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) =
      1 - ∑ h ∈ (histFinset x t).filter (fun h => aStar ∉ h.map Prod.fst),
        (history π x t h).toReal := by
    intro x
    have hsplit : ∑ h ∈ histFinset x t, (history π x t h).toReal =
        (∑ h ∈ histFinset x t, (history π x t h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) +
        ∑ h ∈ (histFinset x t).filter (fun h => aStar ∉ h.map Prod.fst), (history π x t h).toReal := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      by_cases hc : aStar ∈ h.map Prod.fst <;> simp [hc]
    linarith [history_sum_toReal_eq_one π x t]
  rw [hcomp (spike aStar), hcomp zeroPay]
  congr 1
  have hfilt : (histFinset (spike aStar) t).filter (fun h => aStar ∉ h.map Prod.fst) =
      (histFinset zeroPay t).filter (fun h => aStar ∉ h.map Prod.fst) := by
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hn⟩; exact ⟨(histFinset_spike_unseen_eq aStar t h hn).mp hm, hn⟩
    · rintro ⟨hm, hn⟩; exact ⟨(histFinset_spike_unseen_eq aStar t h hn).mpr hm, hn⟩
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro h hh
  have hn : aStar ∉ h.map Prod.fst := (Finset.mem_filter.mp hh).2
  rw [history_spike_eq_zeroPay_of_not_mem π aStar t h hn]

private lemma spike_payoff_le_sum_seen {K : ℕ} (π : Learner K) (aStar : Fin K) :
    ∀ n : ℕ,
      ∑ h ∈ histFinset (spike aStar) n,
        (history π (spike aStar) n h).toReal * (h.map Prod.snd).sum ≤
      ∑ t ∈ range n, ∑ h ∈ histFinset zeroPay (t + 1),
        (history π zeroPay (t + 1) h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)
  | 0 => by simp [histFinset]
  | t + 1 => by
    rw [Finset.sum_range_succ]
    have hstep : ∑ h ∈ histFinset (spike aStar) (t + 1),
        (history π (spike aStar) (t + 1) h).toReal * (h.map Prod.snd).sum =
      (∑ h ∈ histFinset (spike aStar) t,
        (history π (spike aStar) t h).toReal * (h.map Prod.snd).sum) +
      (∑ h ∈ histFinset (spike aStar) t,
        (history π (spike aStar) t h).toReal *
          ∑ a : Fin K, (π h a).toReal * spike aStar t a) := by
      rw [hist_expect_step]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, mul_add, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    have hlast : ∑ h ∈ histFinset (spike aStar) t,
        (history π (spike aStar) t h).toReal *
          ∑ a : Fin K, (π h a).toReal * spike aStar t a ≤
        ∑ h ∈ histFinset zeroPay (t + 1),
          (history π zeroPay (t + 1) h).toReal * (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) := by
      rw [← seen_prob_eq π aStar (t + 1), hist_expect_step]
      apply Finset.sum_le_sum
      intro h _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      unfold spike
      by_cases ha : a = aStar
      · subst ha; simp
      · simp [ha]; split_ifs <;> norm_num
    linarith [spike_payoff_le_sum_seen π aStar t]

private lemma lower_bound_goal (n K : ℕ) (hK : 2 ≤ K) :
    (n : ℝ) - n * (n + 1) / (2 * K) ≤ V n K 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have : Nonempty (Learner K) := ⟨fun _ => PMF.pure ⟨0, by omega⟩⟩
  unfold V
  apply le_ciInf
  intro π
  have havg : (K : ℝ) * ((n : ℝ) - n * (n + 1) / (2 * K)) ≤
      ∑ aStar : Fin K, expRegret π (spike aStar) n := by
    have hsup_spike : ∀ aStar : Fin K,
        (⨆ a : Fin K, ∑ t ∈ range n, spike aStar t a) = n := by
      intro aStar
      have : Nonempty (Fin K) := ⟨aStar⟩
      apply le_antisymm
      · apply ciSup_le; intro a
        calc
          ∑ t ∈ range n, spike aStar t a ≤ ∑ _t ∈ range n, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by unfold spike; split_ifs <;> norm_num
          _ = n := by simp
      · have hle := le_ciSup (f := fun a : Fin K => ∑ t ∈ range n, spike aStar t a)
          (Set.finite_range _).bddAbove aStar
        simpa [spike] using hle
    have hsum_reg : ∑ aStar : Fin K, expRegret π (spike aStar) n =
        (K : ℝ) * (n : ℝ) -
          ∑ aStar : Fin K, ∑ h ∈ histFinset (spike aStar) n,
            (history π (spike aStar) n h).toReal * (h.map Prod.snd).sum := by
      simp only [expRegret_eq_sub, hsup_spike, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_pay : ∑ aStar : Fin K, ∑ h ∈ histFinset (spike aStar) n,
          (history π (spike aStar) n h).toReal * (h.map Prod.snd).sum ≤
        (n : ℝ) * (n + 1) / 2 := by
      calc
        ∑ aStar : Fin K, ∑ h ∈ histFinset (spike aStar) n,
            (history π (spike aStar) n h).toReal * (h.map Prod.snd).sum
            ≤ ∑ aStar : Fin K, ∑ t ∈ range n, ∑ h ∈ histFinset zeroPay (t + 1),
                (history π zeroPay (t + 1) h).toReal *
                  (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun aStar _ => spike_payoff_le_sum_seen π aStar n
        _ = ∑ t ∈ range n, ∑ h ∈ histFinset zeroPay (t + 1),
              (history π zeroPay (t + 1) h).toReal *
                ∑ aStar : Fin K, (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro h _
              rw [← Finset.mul_sum]
        _ ≤ ∑ t ∈ range n, ∑ h ∈ histFinset zeroPay (t + 1),
              (history π zeroPay (t + 1) h).toReal * ((t + 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum; intro t _
              apply Finset.sum_le_sum; intro h hh
              apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
              have hcard : ∑ aStar : Fin K, (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) =
                  ((Finset.univ.filter fun aStar : Fin K => aStar ∈ h.map Prod.fst).card : ℝ) := by
                simp [Finset.sum_boole]
              rw [hcard]
              have hsub : (Finset.univ.filter fun aStar : Fin K => aStar ∈ h.map Prod.fst) ⊆
                  (h.map Prod.fst).toFinset := by
                intro a ha
                exact List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2
              have hle_nat : (Finset.univ.filter fun aStar : Fin K => aStar ∈ h.map Prod.fst).card ≤ t + 1 :=
                le_trans (Finset.card_le_card hsub)
                  (le_trans (List.toFinset_card_le _) (by rw [List.length_map, mem_histFinset_length zeroPay (t + 1) h hh]))
              exact_mod_cast hle_nat
        _ = ∑ t ∈ range n, ((t + 1 : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl; intro t _
              rw [← Finset.sum_mul, history_sum_toReal_eq_one, one_mul]
        _ = (n : ℝ) * (n + 1) / 2 := sum_range_add_one_real n
    rw [hsum_reg]
    have hmul : (K : ℝ) * ((n : ℝ) - n * (n + 1) / (2 * K)) =
        (K : ℝ) * n - n * (n + 1) / 2 := by
      field_simp [ne_of_gt hKpos]
    linarith
  have hle_sup : ∑ aStar : Fin K, expRegret π (spike aStar) n ≤
      (K : ℝ) * (⨆ x : Adv n K 0, expRegret π x.1 n) := by
    calc
      ∑ aStar : Fin K, expRegret π (spike aStar) n
          ≤ ∑ _aStar : Fin K, (⨆ x : Adv n K 0, expRegret π x.1 n) :=
            Finset.sum_le_sum fun aStar _ =>
              le_ciSup (expRegret_bddAbove hK π n 0) ⟨spike aStar, spike_mem_Adv aStar n⟩
      _ = (K : ℝ) * (⨆ x : Adv n K 0, expRegret π x.1 n) := by simp
  nlinarith

-- ==================== UPPER BOUND ====================

private lemma static_of_sw_zero {K : ℕ} (x : ℕ → Fin K → ℝ) (n : ℕ) (hsw : sw x n = 0) :
    ∀ t < n, x t = x 0 := by
  intro t ht
  induction t with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := by omega
    have hmem : m + 1 ∈ Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, ht⟩
    have hcard : ((Ico 1 n).filter fun s => x s ≠ x (s - 1)).card = 0 := hsw
    have hnot : m + 1 ∉ (Ico 1 n).filter fun s => x s ≠ x (s - 1) := by
      rw [Finset.card_eq_zero.mp hcard]; simp
    have heq : x (m + 1) = x m := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hmem, hne⟩)
    rw [heq, ih hm]

private lemma hall_of_static {K : ℕ} (x : ℕ → Fin K → ℝ) (n : ℕ) (hx_stat : ∀ t < n, x t = x 0) :
    ∀ t ≤ n, ∀ h ∈ histFinset x t, ∀ p ∈ h, p.2 = x 0 p.1
  | 0, _, h, hh, p, hp => by
    have : h = [] := by simpa [histFinset] using hh
    subst this; simp at hp
  | t + 1, ht, h, hh, p, hp => by
    rcases Finset.mem_biUnion.mp hh with ⟨h₀, hm₀, ha⟩
    rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩
    rcases List.mem_append.mp hp with hp₀ | hp1
    · exact hall_of_static x n hx_stat t (by omega) h₀ hm₀ p hp₀
    · rcases List.mem_singleton.mp hp1 with rfl
      exact congrFun (hx_stat t (by omega)) a

private noncomputable def maxPay {K : ℕ} : List (Fin K × ℝ) → ℝ
  | [] => 0
  | (_, y) :: tl => max y (maxPay tl)

private noncomputable def bestArm {K : ℕ} (hK : 0 < K) : List (Fin K × ℝ) → Fin K
  | [] => ⟨0, hK⟩
  | (a, y) :: tl => if y ≥ maxPay tl then a else bestArm hK tl

private lemma bestArm_spec {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) (hv0 : ∀ a, 0 ≤ v a) :
    ∀ h : List (Fin K × ℝ), (∀ p ∈ h, p.2 = v p.1) →
      (h ≠ [] → v (bestArm hK h) = maxPay h) ∧
      (∀ p ∈ h, p.2 ≤ maxPay h) ∧
      maxPay h ≤ (h.map Prod.snd).sum
  | [], _ => by simp [maxPay]
  | (a, y) :: tl, hall => by
    have ha : y = v a := hall (a, y) (by simp)
    have htl : ∀ p ∈ tl, p.2 = v p.1 := fun p hp => hall p (by simp [hp])
    have ih := bestArm_spec hK v hv0 tl htl
    have hy0 : 0 ≤ y := ha ▸ hv0 a
    have htl_sum_nonneg : 0 ≤ (tl.map Prod.snd).sum := by
      apply List.sum_nonneg
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      rw [htl p hp]; exact hv0 p.1
    refine ⟨?_, ?_, ?_⟩
    · intro _
      simp only [bestArm, maxPay]
      split_ifs with hge
      · rw [← ha, max_eq_left hge]
      · cases tl with
        | nil =>
          simp only [maxPay] at hge
          linarith
        | cons p rest =>
          rw [ih.1 (by simp), max_eq_right (le_of_not_ge hge)]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact le_max_left _ _
      · exact le_trans (ih.2.1 p hp') (le_max_right _ _)
    · simp only [maxPay, List.map_cons, List.sum_cons]
      exact max_le (by linarith) (by linarith [ih.2.2])

private noncomputable def unpulled {K : ℕ} (h : List (Fin K × ℝ)) : Finset (Fin K) :=
  Finset.univ \ (h.map Prod.fst).toFinset

private noncomputable def unifFinset {K : ℕ} (s : Finset (Fin K)) (hs : s.Nonempty) : PMF (Fin K) :=
  PMF.ofFintype (fun a => if a ∈ s then (s.card : ENNReal)⁻¹ else 0) (by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hne : (s.card : ENNReal) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _))

private lemma unifFinset_apply {K : ℕ} (s : Finset (Fin K)) (hs : s.Nonempty) (a : Fin K) :
    unifFinset s hs a = if a ∈ s then (s.card : ENNReal)⁻¹ else 0 := rfl

private noncomputable def exploreReplayPolicy (n K : ℕ) (hK : 2 ≤ K) : Learner K := fun h =>
  let k := (n + 1) / 2
  if h.length < k ∨ (Even n ∧ h.length = k ∧ maxPay h < 1 / 2) then
    if hne : (unpulled h).Nonempty then
      unifFinset (unpulled h) hne
    else
      PMF.pure ⟨0, by omega⟩
  else
    PMF.pure (bestArm (by omega) h)

private lemma explore_phase_invariant (n K : ℕ) (hK : 2 ≤ K) (hn1 : 1 ≤ n) (hnK : n + 1 < K)
    (x : ℕ → Fin K → ℝ) (aStar : Fin K) :
    ∀ t ≤ (n + 1) / 2,
      (∀ h ∈ histFinset x t, history (exploreReplayPolicy n K hK) x t h ≠ 0 →
        (h.map Prod.fst).Nodup) ∧
      (∑ h ∈ histFinset x t,
        (history (exploreReplayPolicy n K hK) x t h).toReal *
          (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) = (t : ℝ) / (K : ℝ)
  | 0, _ => by
    refine ⟨fun h hh _ => ?_, ?_⟩
    · have : h = [] := by simpa [histFinset] using hh
      simp [this]
    · simp [histFinset]
  | t + 1, ht => by
    have ht_le : t ≤ (n + 1) / 2 := by omega
    have ht_lt : t < (n + 1) / 2 := by omega
    have htK : t < K := by omega
    have ih := explore_phase_invariant n K hK hn1 hnK x aStar t ht_le
    have hstep_pol : ∀ h ∈ histFinset x t,
        history (exploreReplayPolicy n K hK) x t h ≠ 0 →
        (unpulled h).card = K - t ∧
        ∃ hne : (unpulled h).Nonempty,
          exploreReplayPolicy n K hK h = unifFinset (unpulled h) hne := by
      intro h hh hnz
      have hlen : h.length = t := mem_histFinset_length x t h hh
      have hnd : (h.map Prod.fst).Nodup := ih.1 h hh hnz
      have hcard_to : (h.map Prod.fst).toFinset.card = t := by
        rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
      have hcard_un : (unpulled h).card = K - t := by
        unfold unpulled
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_to]
      have hne : (unpulled h).Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨hcard_un, hne, ?_⟩
      unfold exploreReplayPolicy
      simp [hlen, ht_lt, hne]
    constructor
    · intro h' hh' hnz'
      have hex : ∃ h ∈ histFinset x t, ∃ a : Fin K,
          history (exploreReplayPolicy n K hK) x t h ≠ 0 ∧
          exploreReplayPolicy n K hK h a ≠ 0 ∧
          h' = h ++ [(a, x t a)] := by
        by_contra hno
        push Not at hno
        apply hnz'
        simp only [history, PMF.bind_apply, PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun h => ?_
        by_cases hm : h ∈ histFinset x t
        · by_cases hnz : history (exploreReplayPolicy n K hK) x t h = 0
          · exact mul_eq_zero_of_left hnz _
          · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => ?_)
            by_cases ha0 : exploreReplayPolicy n K hK h a = 0
            · simp [ha0]
            · have hne := hno h hm a hnz ha0
              simp [hne]
        · exact mul_eq_zero_of_left (history_eq_zero_of_not_mem _ x t h hm) _
      rcases hex with ⟨h, hm, a, hnz, ha0, rfl⟩
      rcases hstep_pol h hm hnz with ⟨_, hne, hpol⟩
      rw [hpol, unifFinset_apply] at ha0
      have ha_mem : a ∈ unpulled h := by
        by_contra hnot; exact ha0 (by simp [hnot])
      have ha_not : a ∉ h.map Prod.fst := by
        have := (Finset.mem_sdiff.mp ha_mem).2
        simpa [List.mem_toFinset] using this
      rw [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨ih.1 h hm hnz, List.nodup_singleton a,
        fun b hb c hc hbc => by
          rw [List.mem_singleton.mp hc] at hbc
          rw [hbc] at hb
          exact ha_not hb⟩
    · rw [hist_expect_step]
      have hterm : ∀ h ∈ histFinset x t,
          (history (exploreReplayPolicy n K hK) x t h).toReal *
            ∑ a : Fin K, (exploreReplayPolicy n K hK h a).toReal *
              (if aStar ∈ (h ++ [(a, x t a)]).map Prod.fst then (1 : ℝ) else 0) =
          (history (exploreReplayPolicy n K hK) x t h).toReal *
            (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 1 / ((K - t : ℕ) : ℝ)) := by
        intro h hm
        by_cases hnz : history (exploreReplayPolicy n K hK) x t h = 0
        · simp [hnz]
        · congr 1
          rcases hstep_pol h hm hnz with ⟨hcard_un, hne, hpol⟩
          by_cases hin : aStar ∈ h.map Prod.fst
          · simp only [hin, ↓reduceIte, List.map_append, List.mem_append, true_or, mul_one]
            exact pmf_sum_toReal_eq_one _
          · simp only [hin, ↓reduceIte]
            have hsimp : ∀ a : Fin K,
                (if aStar ∈ (h ++ [(a, x t a)]).map Prod.fst then (1 : ℝ) else 0) =
                (if a = aStar then 1 else 0) := by
              intro a
              simp [hin, eq_comm]
            simp only [hsimp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte, hpol, unifFinset_apply]
            have ha_un : aStar ∈ unpulled h := by
              unfold unpulled
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [List.mem_toFinset] using hin⟩
            simp only [ha_un, ↓reduceIte, hcard_un, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              one_div]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ h ∈ histFinset x t,
          (history (exploreReplayPolicy n K hK) x t h).toReal *
            (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 1 / ((K - t : ℕ) : ℝ)) =
          (∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
            (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) +
          (1 - ∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
            (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) * (1 / ((K - t : ℕ) : ℝ)) := by
        have h1 := history_sum_toReal_eq_one (exploreReplayPolicy n K hK) x t
        have hcomb : ∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
              (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 1 / ((K - t : ℕ) : ℝ)) =
            (∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
              (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) +
            (∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
              (if aStar ∈ h.map Prod.fst then (0 : ℝ) else 1)) * (1 / ((K - t : ℕ) : ℝ)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro h _
          by_cases hc : aStar ∈ h.map Prod.fst <;> simp [hc]
        rw [hcomb]
        congr 2
        have hsum1 : (∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
              (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) +
            (∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
              (if aStar ∈ h.map Prod.fst then (0 : ℝ) else 1)) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            _ = ∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal := by
                  apply Finset.sum_congr rfl; intro h _
                  by_cases hc : aStar ∈ h.map Prod.fst <;> simp [hc]
            _ = 1 := h1
        linarith
      rw [hsplit, ih.2]
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      have hKt_cast : ((K - t : ℕ) : ℝ) = (K : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htK)
      have hKt_ne : (K : ℝ) - (t : ℝ) ≠ 0 := by
        have : (t : ℝ) < (K : ℝ) := by exact_mod_cast htK
        linarith
      rw [hKt_cast]
      push_cast
      field_simp [hK_ne, hKt_ne]

private lemma replay_step_lower {K : ℕ} (n : ℕ) (hK : 2 ≤ K) (x : ℕ → Fin K → ℝ)
    (hx_stat : ∀ t < n, x t = x 0) (hx0 : ∀ a, 0 ≤ x 0 a)
    (t : ℕ) (ht_ge : (n + 1) / 2 ≤ t) (ht_lt : t < n)
    (ht_cond : Even n → t ≠ (n + 1) / 2) :
    ∀ h ∈ histFinset x t,
      (h.map Prod.snd).sum + ((n - t : ℕ) : ℝ) * maxPay h ≤
      ∑ a : Fin K, (exploreReplayPolicy n K hK h a).toReal *
        (((h ++ [(a, x t a)]).map Prod.snd).sum + ((n - (t + 1) : ℕ) : ℝ) * maxPay (h ++ [(a, x t a)])) := by
  intro h hh
  have hlen : h.length = t := mem_histFinset_length x t h hh
  have hpol : exploreReplayPolicy n K hK h = PMF.pure (bestArm (by omega) h) := by
    unfold exploreReplayPolicy
    have h1 : ¬ h.length < (n + 1) / 2 := by omega
    have h2 : ¬ (Even n ∧ h.length = (n + 1) / 2 ∧ maxPay h < 1 / 2) := by
      rintro ⟨hev, heq, _⟩
      exact ht_cond hev (hlen.symm.trans heq)
    have hcond : ¬ (h.length < (n + 1) / 2 ∨ (Even n ∧ h.length = (n + 1) / 2 ∧ maxPay h < 1 / 2)) :=
      not_or.mpr ⟨h1, h2⟩
    simp only [hcond, ↓reduceIte]
  rw [hpol, sum_pmf_pure_toReal]
  have hall : ∀ p ∈ h, p.2 = x 0 p.1 := hall_of_static x n hx_stat t (le_of_lt ht_lt) h hh
  have hspec := bestArm_spec (by omega) (x 0) hx0 h hall
  have hne : h ≠ [] := by
    intro hemp
    have : t = 0 := by rw [← hlen, hemp]; rfl
    omega
  have hpay_eq : x t (bestArm (by omega) h) = maxPay h := by
    rw [congrFun (hx_stat t ht_lt), hspec.1 hne]
  have hmax_le : maxPay h ≤ maxPay (h ++ [(bestArm (by omega) h, x t (bestArm (by omega) h))]) := by
    have hall' : ∀ p ∈ h ++ [(bestArm (by omega) h, x t (bestArm (by omega) h))], p.2 = x 0 p.1 := by
      intro p hp
      rcases List.mem_append.mp hp with hp₀ | hp1
      · exact hall p hp₀
      · rcases List.mem_singleton.mp hp1 with rfl
        exact congrFun (hx_stat t ht_lt) _
    have hspec' := bestArm_spec (by omega) (x 0) hx0 _ hall'
    exact le_trans (le_of_eq hpay_eq.symm)
      (hspec'.2.1 (bestArm (by omega) h, x t (bestArm (by omega) h)) (by simp))
  have hcast : ((n - t : ℕ) : ℝ) = ((n - (t + 1) : ℕ) : ℝ) + 1 := by
    have : n - t = (n - (t + 1)) + 1 := by omega
    rw [this]; push_cast; ring
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hnonneg : (0 : ℝ) ≤ ((n - (t + 1) : ℕ) : ℝ) := by positivity
  have hprod : ((n - (t + 1) : ℕ) : ℝ) * maxPay h ≤
      ((n - (t + 1) : ℕ) : ℝ) * maxPay (h ++ [(bestArm (by omega) h, x t (bestArm (by omega) h))]) :=
    mul_le_mul_of_nonneg_left hmax_le hnonneg
  rw [hcast]
  linarith

private lemma replay_tail_lower {K : ℕ} (n : ℕ) (hK : 2 ≤ K) (x : ℕ → Fin K → ℝ)
    (hx_stat : ∀ t < n, x t = x 0) (hx0 : ∀ a, 0 ≤ x 0 a) :
    ∀ t ≤ n, (n + 1) / 2 ≤ t → (Even n → (n + 1) / 2 < t) →
      ∑ h ∈ histFinset x t, (history (exploreReplayPolicy n K hK) x t h).toReal *
        ((h.map Prod.snd).sum + ((n - t : ℕ) : ℝ) * maxPay h) ≤
      ∑ h ∈ histFinset x n, (history (exploreReplayPolicy n K hK) x n h).toReal *
        (h.map Prod.snd).sum := by
  intro t ht_le ht_ge ht_ev
  induction hdiff : n - t generalizing t with
  | zero =>
    have htn : t = n := by omega
    subst htn
    simp
  | succ d ih =>
    have ht_lt : t < n := by omega
    have hstep := ih (t + 1) (by omega) (by omega) (fun hev => by have := ht_ev hev; omega) (by omega)
    refine le_trans ?_ hstep
    rw [hist_expect_step]
    apply Finset.sum_le_sum
    intro h hh
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have h1 : n - t = d + 1 := hdiff
    have h2 : n - (t + 1) = d := by omega
    rw [← h1, ← h2]
    exact replay_step_lower n hK x hx_stat hx0 t ht_ge ht_lt (fun hev => by have := ht_ev hev; omega) h hh

private lemma upper_bound_goal (n K : ℕ) (hK : 2 ≤ K) (hn1 : 1 ≤ n) (hnK : n + 1 < K) :
    V n K 0 ≤ (n : ℝ) - (n + 1) ^ 2 / (4 * K) := by
  have : Nonempty (Adv n K 0) := ⟨⟨zeroPay, zeroPay_mem_Adv n⟩⟩
  unfold V
  refine le_trans (ciInf_le (expRegret_bddBelow hK n 0) (exploreReplayPolicy n K hK)) ?_
  apply ciSup_le
  rintro ⟨x, hx_bnd, hsw⟩
  have hsw0 : sw x n = 0 := Nat.eq_zero_of_le_zero hsw
  have hx_stat : ∀ t < n, x t = x 0 := static_of_sw_zero x n hsw0
  have hx0 : ∀ a, 0 ≤ x 0 a := fun a => (hx_bnd 0 a).1
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  obtain ⟨aStar, haStar⟩ := Finite.exists_max (x 0)
  set vStar : ℝ := x 0 aStar
  have hvStar_nonneg : 0 ≤ vStar := (hx_bnd 0 aStar).1
  have hvStar_le1 : vStar ≤ 1 := (hx_bnd 0 aStar).2
  have hsup_eq : (⨆ a : Fin K, ∑ t ∈ range n, x t a) = (n : ℝ) * vStar := by
    apply le_antisymm
    · apply ciSup_le; intro a
      calc
        ∑ t ∈ range n, x t a = ∑ _t ∈ range n, x 0 a :=
          Finset.sum_congr rfl fun t ht => congrFun (hx_stat t (Finset.mem_range.mp ht)) a
        _ = (n : ℝ) * x 0 a := by simp
        _ ≤ (n : ℝ) * vStar := mul_le_mul_of_nonneg_left (haStar a) (by positivity)
    · have hle := le_ciSup (f := fun a : Fin K => ∑ t ∈ range n, x t a)
        (Set.finite_range _).bddAbove aStar
      have heq : ∑ t ∈ range n, x t aStar = (n : ℝ) * vStar := by
        calc
          ∑ t ∈ range n, x t aStar = ∑ _t ∈ range n, vStar :=
            Finset.sum_congr rfl fun t ht => congrFun (hx_stat t (Finset.mem_range.mp ht)) aStar
          _ = (n : ℝ) * vStar := by simp
      linarith
  rw [expRegret_eq_sub, hsup_eq]
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hquad_le_n : ((n : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) + 1 < (K : ℝ) := by exact_mod_cast hnK
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hall_hist : ∀ t ≤ n, ∀ h ∈ histFinset x t, ∀ p ∈ h, p.2 = x 0 p.1 :=
    hall_of_static x n hx_stat
  set k : ℕ := (n + 1) / 2
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le_n : k ≤ n := by omega
  have hinv := explore_phase_invariant n K hK hn1 hnK x aStar k le_rfl
  by_cases hpar : Even n
  · -- Even n = 2k
    have hn_eq : n = 2 * k := by
      rcases hpar with ⟨m, hm⟩; omega
    by_cases hv_small : vStar ≤ 1 / 2
    · have hpay_nonneg : 0 ≤ ∑ h ∈ histFinset x n,
          (history (exploreReplayPolicy n K hK) x n h).toReal * (h.map Prod.snd).sum :=
        Finset.sum_nonneg fun h hh =>
          mul_nonneg ENNReal.toReal_nonneg (mem_histFinset_sum_bounds x hx_bnd n h hh).1
      have hhalf : ((n : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) ≤ (n : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (n : ℝ) + 1 < (K : ℝ) := by exact_mod_cast hnK
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        nlinarith
      nlinarith
    · push Not at hv_small
      have htail : ∑ h ∈ histFinset x (k + 1),
            (history (exploreReplayPolicy n K hK) x (k + 1) h).toReal *
              ((h.map Prod.snd).sum + ((n - (k + 1) : ℕ) : ℝ) * maxPay h) ≤
          ∑ h ∈ histFinset x n,
            (history (exploreReplayPolicy n K hK) x n h).toReal * (h.map Prod.snd).sum :=
        replay_tail_lower n hK x hx_stat hx0 (k + 1) (by omega) (by omega) (fun _ => by omega)
      have hstep_k : ∑ h ∈ histFinset x k,
            (history (exploreReplayPolicy n K hK) x k h).toReal *
              (if aStar ∈ h.map Prod.fst then ((k + 1 : ℕ) : ℝ) * vStar
               else ((k : ℝ) / ((K - k : ℕ) : ℝ)) * vStar) ≤
          ∑ h ∈ histFinset x (k + 1),
            (history (exploreReplayPolicy n K hK) x (k + 1) h).toReal *
              ((h.map Prod.snd).sum + ((n - (k + 1) : ℕ) : ℝ) * maxPay h) := by
        rw [hist_expect_step]
        apply Finset.sum_le_sum
        intro h hh
        by_cases hnz : history (exploreReplayPolicy n K hK) x k h = 0
        · simp [hnz]
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        have hlen : h.length = k := mem_histFinset_length x k h hh
        have hall_h : ∀ p ∈ h, p.2 = x 0 p.1 := hall_hist k hk_le_n h hh
        have hspec_h := bestArm_spec (by omega) (x 0) hx0 h hall_h
        have hne_h : h ≠ [] := by intro hemp; rw [hemp, List.length_nil] at hlen; omega
        by_cases hin : aStar ∈ h.map Prod.fst
        · simp only [hin, ↓reduceIte]
          have hmax_vStar : maxPay h = vStar := by
            rcases List.mem_map.mp hin with ⟨p, hp, rfl⟩
            have hle1 : vStar ≤ maxPay h := by
              have := hspec_h.2.1 p hp
              rwa [hall_h p hp] at this
            have hle2 : maxPay h ≤ vStar := by
              rw [← hspec_h.1 hne_h]; exact haStar _
            linarith
          have hnot_lt : ¬ maxPay h < 1 / 2 := by linarith
          have hpol : exploreReplayPolicy n K hK h = PMF.pure (bestArm (by omega) h) := by
            unfold exploreReplayPolicy
            have hcond : ¬ (h.length < (n + 1) / 2 ∨ (Even n ∧ h.length = (n + 1) / 2 ∧ maxPay h < 1 / 2)) := by
              push Not; exact ⟨by omega, fun _ _ => le_of_not_gt hnot_lt⟩
            simp only [hcond, ↓reduceIte]
          rw [hpol, sum_pmf_pure_toReal]
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          have hpay_eq : x k (bestArm (by omega) h) = vStar := by
            rw [congrFun (hx_stat k (by omega)), hspec_h.1 hne_h, hmax_vStar]
          have hm1 : h ++ [(bestArm (by omega) h, x k (bestArm (by omega) h))] ∈ histFinset x (k + 1) :=
            Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
          have hmax_ge : vStar ≤ maxPay (h ++ [(bestArm (by omega) h, x k (bestArm (by omega) h))]) :=
            le_trans (le_of_eq hpay_eq.symm)
              ((bestArm_spec (by omega) (x 0) hx0 _ (hall_hist (k + 1) (by omega) _ hm1)).2.1
                (bestArm (by omega) h, x k (bestArm (by omega) h)) (by simp))
          have hnk : ((n - (k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have : n - (k + 1) = k - 1 := by omega
            rw [this, Nat.cast_sub hk_ge1, Nat.cast_one]
          rw [hnk]
          have hsum_ge : vStar ≤ (h.map Prod.snd).sum := by linarith [hspec_h.2.2]
          have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            linarith
          push_cast; nlinarith
        · simp only [hin, ↓reduceIte]
          by_cases hlt : maxPay h < 1 / 2
          · -- Explore one more arm at round k
            have hnd : (h.map Prod.fst).Nodup := hinv.1 h hh hnz
            have hcard_un : (unpulled h).card = K - k := by
              unfold unpulled
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                List.toFinset_card_of_nodup hnd, List.length_map, hlen]
            have hne_un : (unpulled h).Nonempty := Finset.card_pos.mp (by omega)
            have hpol : exploreReplayPolicy n K hK h = unifFinset (unpulled h) hne_un := by
              unfold exploreReplayPolicy
              have hcond : h.length < (n + 1) / 2 ∨ (Even n ∧ h.length = (n + 1) / 2 ∧ maxPay h < 1 / 2) :=
                Or.inr ⟨hpar, hlen, hlt⟩
              simp only [hcond, ↓reduceIte, hne_un, ↓reduceDIte]
            rw [hpol]
            have ha_un : aStar ∈ unpulled h := by
              unfold unpulled
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [List.mem_toFinset] using hin⟩
            have hsingle : (unifFinset (unpulled h) hne_un aStar).toReal *
                (((h ++ [(aStar, x k aStar)]).map Prod.snd).sum +
                  ((n - (k + 1) : ℕ) : ℝ) * maxPay (h ++ [(aStar, x k aStar)])) ≤
                ∑ a : Fin K, (unifFinset (unpulled h) hne_un a).toReal *
                  (((h ++ [(a, x k a)]).map Prod.snd).sum +
                    ((n - (k + 1) : ℕ) : ℝ) * maxPay (h ++ [(a, x k a)])) := by
              apply Finset.single_le_sum (f := fun a : Fin K =>
                (unifFinset (unpulled h) hne_un a).toReal *
                  (((h ++ [(a, x k a)]).map Prod.snd).sum +
                    ((n - (k + 1) : ℕ) : ℝ) * maxPay (h ++ [(a, x k a)])))
              · intro a _
                apply mul_nonneg ENNReal.toReal_nonneg
                have hm1 : h ++ [(a, x k a)] ∈ histFinset x (k + 1) :=
                  Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
                have hs1 := (mem_histFinset_sum_bounds x hx_bnd (k + 1) _ hm1).1
                have hall' := hall_hist (k + 1) (by omega) _ hm1
                have hm_ge : 0 ≤ maxPay (h ++ [(a, x k a)]) := by
                  have := (bestArm_spec (by omega) (x 0) hx0 _ hall').2.1 (a, x k a) (by simp)
                  have hxka : 0 ≤ x k a := (hx_bnd k a).1
                  linarith
                positivity
              · exact Finset.mem_univ aStar
            refine le_trans ?_ hsingle
            rw [unifFinset_apply]
            simp only [ha_un, ↓reduceIte, hcard_un, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            have hpay_aStar : x k aStar = vStar := congrFun (hx_stat k (by omega)) aStar
            have hsum_h0 : 0 ≤ (h.map Prod.snd).sum :=
              (mem_histFinset_sum_bounds x hx_bnd k h hh).1
            have hm1 : h ++ [(aStar, x k aStar)] ∈ histFinset x (k + 1) :=
              Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨aStar, Finset.mem_univ _, rfl⟩⟩
            have hmax_ge : vStar ≤ maxPay (h ++ [(aStar, x k aStar)]) :=
              le_trans (le_of_eq hpay_aStar.symm)
                ((bestArm_spec (by omega) (x 0) hx0 _ (hall_hist (k + 1) (by omega) _ hm1)).2.1
                  (aStar, x k aStar) (by simp))
            have hnk : ((n - (k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
              have : n - (k + 1) = k - 1 := by omega
              rw [this, Nat.cast_sub hk_ge1, Nat.cast_one]
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            rw [hnk]
            have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
              linarith
            have hinner : (k : ℝ) * vStar ≤
                (h.map Prod.snd).sum + x k aStar + ((k : ℝ) - 1) * maxPay (h ++ [(aStar, x k aStar)]) := by
              nlinarith
            rw [div_eq_inv_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
          · -- maxPay h ≥ 1/2: exploit bestArm h
            have hpol : exploreReplayPolicy n K hK h = PMF.pure (bestArm (by omega) h) := by
              unfold exploreReplayPolicy
              have hcond : ¬ (h.length < (n + 1) / 2 ∨ (Even n ∧ h.length = (n + 1) / 2 ∧ maxPay h < 1 / 2)) := by
                push Not; exact ⟨by omega, fun _ _ => le_of_not_gt hlt⟩
              simp only [hcond, ↓reduceIte]
            rw [hpol, sum_pmf_pure_toReal]
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            have hpay_eq : x k (bestArm (by omega) h) = maxPay h := by
              rw [congrFun (hx_stat k (by omega)), hspec_h.1 hne_h]
            have hm1 : h ++ [(bestArm (by omega) h, x k (bestArm (by omega) h))] ∈ histFinset x (k + 1) :=
              Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
            have hmax_ge : maxPay h ≤ maxPay (h ++ [(bestArm (by omega) h, x k (bestArm (by omega) h))]) :=
              le_trans (le_of_eq hpay_eq.symm)
                ((bestArm_spec (by omega) (x 0) hx0 _ (hall_hist (k + 1) (by omega) _ hm1)).2.1
                  (bestArm (by omega) h, x k (bestArm (by omega) h)) (by simp))
            have hnk : ((n - (k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
              have : n - (k + 1) = k - 1 := by omega
              rw [this, Nat.cast_sub hk_ge1, Nat.cast_one]
            rw [hnk]
            have hsum_ge : maxPay h ≤ (h.map Prod.snd).sum := hspec_h.2.2
            have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
              linarith
            have hge_half : (1 / 2 : ℝ) ≤ maxPay h := le_of_not_gt hlt
            have hKk_pos : (0 : ℝ) < ((K - k : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < K - k)
            have hfrac_le : (k : ℝ) / ((K - k : ℕ) : ℝ) ≤ 1 := by
              rw [div_le_one hKk_pos]
              have : k ≤ K - k := by omega
              exact_mod_cast this
            have hge1 : ((k : ℝ) / ((K - k : ℕ) : ℝ)) * vStar ≤ ((k : ℝ) + 1) / 2 := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
              nlinarith
            nlinarith
      have hpay_ge : ((n : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) * vStar ≤
          ∑ h ∈ histFinset x n,
            (history (exploreReplayPolicy n K hK) x n h).toReal * (h.map Prod.snd).sum := by
        refine le_trans ?_ (le_trans hstep_k htail)
        have hsum_eval : ∑ h ∈ histFinset x k,
            (history (exploreReplayPolicy n K hK) x k h).toReal *
              (if aStar ∈ h.map Prod.fst then ((k + 1 : ℕ) : ℝ) * vStar
               else ((k : ℝ) / ((K - k : ℕ) : ℝ)) * vStar) =
            (((k : ℝ) / (K : ℝ)) * ((k + 1 : ℕ) : ℝ) +
             (1 - (k : ℝ) / (K : ℝ)) * ((k : ℝ) / ((K - k : ℕ) : ℝ))) * vStar := by
          have h1 := history_sum_toReal_eq_one (exploreReplayPolicy n K hK) x k
          have h2 := hinv.2
          have hrew : ∑ h ∈ histFinset x k,
              (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then ((k + 1 : ℕ) : ℝ) * vStar
                 else ((k : ℝ) / ((K - k : ℕ) : ℝ)) * vStar) =
              ((∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) * ((k + 1 : ℕ) : ℝ) +
               (∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (0 : ℝ) else 1)) * ((k : ℝ) / ((K - k : ℕ) : ℝ))) * vStar := by
            rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro h _
            by_cases hc : aStar ∈ h.map Prod.fst <;> simp [hc]
          rw [hrew, h2]
          have hsum1 : (∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) +
              (∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (0 : ℝ) else 1)) = 1 := by
            rw [← Finset.sum_add_distrib]
            calc
              _ = ∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal := by
                    apply Finset.sum_congr rfl; intro h _
                    by_cases hc : aStar ∈ h.map Prod.fst <;> simp [hc]
              _ = 1 := h1
          have hcomp_eq : (∑ h ∈ histFinset x k, (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (0 : ℝ) else 1)) = 1 - (k : ℝ) / (K : ℝ) := by
            linarith
          rw [hcomp_eq]
        rw [hsum_eval]
        apply mul_le_mul_of_nonneg_right _ hvStar_nonneg
        have hKk_cast : ((K - k : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hKk_ne : (K : ℝ) - (k : ℝ) ≠ 0 := by
          have : (k : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : k < K)
          linarith
        have hsimpl : ((k : ℝ) / (K : ℝ)) * ((k + 1 : ℕ) : ℝ) +
            (1 - (k : ℝ) / (K : ℝ)) * ((k : ℝ) / ((K - k : ℕ) : ℝ)) =
            ((k : ℝ) ^ 2 + 2 * (k : ℝ)) / (K : ℝ) := by
          rw [hKk_cast]; push_cast
          field_simp [ne_of_gt hKpos, hKk_ne]; ring
        rw [hsimpl, hn_eq]
        push_cast
        rw [div_le_div_iff₀ (by positivity) hKpos]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith
      nlinarith
  · -- Odd n = 2k - 1
    have hn_eq : n + 1 = 2 * k := by
      have hodd : Odd n := Nat.not_even_iff_odd.mp hpar
      rcases hodd with ⟨m, hm⟩; omega
    have htail : ∑ h ∈ histFinset x k,
          (history (exploreReplayPolicy n K hK) x k h).toReal *
            ((h.map Prod.snd).sum + ((n - k : ℕ) : ℝ) * maxPay h) ≤
        ∑ h ∈ histFinset x n,
          (history (exploreReplayPolicy n K hK) x n h).toReal * (h.map Prod.snd).sum :=
      replay_tail_lower n hK x hx_stat hx0 k hk_le_n le_rfl (fun hev => absurd hev hpar)
    have hpay_ge : ((n : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) * vStar ≤
        ∑ h ∈ histFinset x n,
          (history (exploreReplayPolicy n K hK) x n h).toReal * (h.map Prod.snd).sum := by
      refine le_trans ?_ htail
      have h1 : ∑ h ∈ histFinset x k,
          (history (exploreReplayPolicy n K hK) x k h).toReal *
            ((if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) * ((k : ℝ) * vStar)) ≤
          ∑ h ∈ histFinset x k,
            (history (exploreReplayPolicy n K hK) x k h).toReal *
              ((h.map Prod.snd).sum + ((n - k : ℕ) : ℝ) * maxPay h) := by
        apply Finset.sum_le_sum
        intro h hh
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        have hall_h : ∀ p ∈ h, p.2 = x 0 p.1 := hall_hist k hk_le_n h hh
        have hspec_h := bestArm_spec (by omega) (x 0) hx0 h hall_h
        have hsum_nonneg : 0 ≤ (h.map Prod.snd).sum :=
          (mem_histFinset_sum_bounds x hx_bnd k h hh).1
        have hmax_nonneg : 0 ≤ maxPay h := by
          have hlen : h.length = k := mem_histFinset_length x k h hh
          have hne_h : h ≠ [] := by intro hemp; rw [hemp, List.length_nil] at hlen; omega
          rw [← hspec_h.1 hne_h]; exact hx0 _
        by_cases hin : aStar ∈ h.map Prod.fst
        · simp only [hin, ↓reduceIte, one_mul]
          rcases List.mem_map.mp hin with ⟨p, hp, rfl⟩
          have hle1 : vStar ≤ maxPay h := by
            have := hspec_h.2.1 p hp
            rwa [hall_h p hp] at this
          have hnk : ((n - k : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have : n - k = k - 1 := by omega
            rw [this, Nat.cast_sub hk_ge1, Nat.cast_one]
          rw [hnk]
          have hsum_ge : maxPay h ≤ (h.map Prod.snd).sum := hspec_h.2.2
          have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            linarith
          nlinarith
        · simp only [hin, ↓reduceIte, zero_mul]
          positivity
      refine le_trans ?_ h1
      have hlhs : ∑ h ∈ histFinset x k,
          (history (exploreReplayPolicy n K hK) x k h).toReal *
            ((if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) * ((k : ℝ) * vStar)) =
          ((k : ℝ) / (K : ℝ)) * ((k : ℝ) * vStar) := by
        have hrew : ∑ h ∈ histFinset x k,
            (history (exploreReplayPolicy n K hK) x k h).toReal *
              ((if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0) * ((k : ℝ) * vStar)) =
            (∑ h ∈ histFinset x k,
              (history (exploreReplayPolicy n K hK) x k h).toReal *
                (if aStar ∈ h.map Prod.fst then (1 : ℝ) else 0)) * ((k : ℝ) * vStar) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro h _; ring
        rw [hrew, hinv.2]
      rw [hlhs]
      have hcast : (n : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hn_eq
      rw [hcast]
      have : (2 * (k : ℝ)) ^ 2 / (4 * (K : ℝ)) * vStar = ((k : ℝ) / (K : ℝ)) * ((k : ℝ) * vStar) := by
        field_simp [ne_of_gt hKpos]; ring
      linarith
    nlinarith

theorem solution : Boundless.Problems.OL.SwitchBudgetOblivious.Goal :=
  fun n K hK hn1 hnK => ⟨lower_bound_goal n K hK, upper_bound_goal n K hK hn1 hnK⟩

end BR

import Boundless.Problems.Curated.ProportionalClusteringCore
import Mathlib.Data.Finset.Lattice.Fold

namespace CsJFair0034Upper

open Boundless.Problems.Curated.ProportionalClusteringCore

private def dist {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (i : Fin n) (y : Fin m) : ℝ :=
  d (Sum.inl i) (Sum.inr y)

private noncomputable def captured {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (X : Finset (Fin m)) (r : ℝ) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun i => ∃ c ∈ X, dist d i c ≤ r)

private noncomputable def ballNew {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (X : Finset (Fin m)) (y : Fin m) (r : ℝ) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun i => dist d i y ≤ r ∧ ∀ c ∈ X, r < dist d i c)

private noncomputable def allRadii {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) :
    Finset ℝ :=
  by
    classical
    exact insert 0 (Finset.univ.image (fun p : Fin n × Fin m => dist d p.1 p.2))

private noncomputable def maxDist {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (fun i => dist d i y)

private lemma maxDist_mem_allRadii {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty) :
    maxDist d y S hS ∈ allRadii d := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hS (fun j => dist d j y)
  unfold maxDist allRadii
  rw [hi]
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i, y), Finset.mem_univ (i, y), rfl⟩)

private lemma le_maxDist {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    dist d i y ≤ maxDist d y S hS :=
  Finset.le_sup' (fun j => dist d j y) hi

private lemma maxDist_nonneg {n m : ℕ} (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (hd : IsPseudometric d) (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty) :
    0 ≤ maxDist d y S hS := by
  have ⟨i, hi⟩ := hS
  exact le_trans (hd.1 (Sum.inl i) (Sum.inr y)) (le_maxDist d y S hS hi)

private lemma alpha_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by
  have h : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

private lemma alpha_sq :
    (1 + Real.sqrt 2) * (1 + Real.sqrt 2) = 2 * (1 + Real.sqrt 2) + 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    (1 + Real.sqrt 2) * (1 + Real.sqrt 2)
        = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2 := by ring
    _ = 1 + 2 * Real.sqrt 2 + 2 := by rw [h2]
    _ = 2 * (1 + Real.sqrt 2) + 1 := by ring

private lemma no_blocker_of_captured {n m : ℕ}
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) (hd : IsPseudometric d)
    (X : Finset (Fin m)) (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty)
    {i0 : Fin n} (hi0 : i0 ∈ S) {c : Fin m} (hcX : c ∈ X)
    (hc : dist d i0 c ≤ maxDist d y S hS)
    (hblk : ∀ i ∈ S, ∀ c' ∈ X, (1 + Real.sqrt 2) * dist d i y < dist d i c') :
    False := by
  obtain ⟨imax, himax, hrmax⟩ := Finset.exists_mem_eq_sup' hS (fun j => dist d j y)
  have hrmax' : maxDist d y S hS = dist d imax y := hrmax
  rw [hrmax'] at hc
  set α : ℝ := 1 + Real.sqrt 2
  have hα : 0 < α := alpha_pos
  have hsq : α * α = 2 * α + 1 := alpha_sq
  have h1 : α * dist d i0 y < dist d i0 c := hblk i0 hi0 c hcX
  have h2 : α * dist d imax y < dist d imax c := hblk imax himax c hcX
  have hsym : d (Sum.inr y) (Sum.inl i0) = dist d i0 y := hd.2.2.1 _ _
  have htri1 : d (Sum.inl imax) (Sum.inr c) ≤
      d (Sum.inl imax) (Sum.inr y) + d (Sum.inr y) (Sum.inr c) :=
    hd.2.2.2 _ _ _
  have htri2 : d (Sum.inr y) (Sum.inr c) ≤
      d (Sum.inr y) (Sum.inl i0) + d (Sum.inl i0) (Sum.inr c) :=
    hd.2.2.2 _ _ _
  have htri : dist d imax c ≤ dist d imax y + dist d i0 y + dist d i0 c := by
    dsimp only [dist] at hsym ⊢
    rw [← hsym]
    linarith
  have hmul1 : α * (α * dist d imax y) < α * dist d imax c :=
    mul_lt_mul_of_pos_left h2 hα
  have hmul2 : α * dist d imax c ≤ α * (dist d imax y + dist d i0 y + dist d i0 c) :=
    mul_le_mul_of_nonneg_left htri hα.le
  have hmul3 : α * dist d i0 c ≤ α * dist d imax y :=
    mul_le_mul_of_nonneg_left hc hα.le
  have hcomb : α * (dist d imax y + dist d i0 y + dist d i0 c) <
      (2 * α + 1) * dist d imax y := by
    have hexp : α * (dist d imax y + dist d i0 y + dist d i0 c) =
        α * dist d imax y + α * dist d i0 y + α * dist d i0 c := by ring
    have hrhs : (2 * α + 1) * dist d imax y =
        α * dist d imax y + dist d imax y + α * dist d imax y := by ring
    rw [hexp, hrhs]
    have hlt : α * dist d i0 y < dist d imax y := lt_of_lt_of_le h1 hc
    linarith
  have hbad : (2 * α + 1) * dist d imax y < (2 * α + 1) * dist d imax y := by
    calc
      (2 * α + 1) * dist d imax y = α * (α * dist d imax y) := by
        rw [← mul_assoc, hsq]
      _ < α * dist d imax c := hmul1
      _ ≤ α * (dist d imax y + dist d i0 y + dist d i0 c) := hmul2
      _ < (2 * α + 1) * dist d imax y := hcomb
  exact lt_irrefl _ hbad

private structure GreedyState (m : ℕ) where
  X : Finset (Fin m)
  r : ℝ
  stopped : Bool

private noncomputable def candRadii {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) (X : Finset (Fin m)) (r : ℝ) :
    Finset ℝ :=
  by
    classical
    exact (allRadii d).filter
      (fun r' => r ≤ r' ∧ ∃ y : Fin m, n ≤ k * (ballNew d X y r').card)

private noncomputable def greedyStep {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) (st : GreedyState m) :
    GreedyState m :=
  by
    classical
    exact if st.stopped then st
      else
        if h : (candRadii k d st.X st.r).Nonempty then
          let r' := (candRadii k d st.X st.r).min' h
          let hr' := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.2
          let y := Classical.choose hr'
          ⟨insert y st.X, r', false⟩
        else
          ⟨st.X, st.r, true⟩

private noncomputable def greedyRun {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) : ℕ → GreedyState m
  | 0 => ⟨∅, 0, false⟩
  | t + 1 => greedyStep k d (greedyRun k d t)

private lemma captured_union_ballNew_le {n m : ℕ}
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ)
    (X : Finset (Fin m)) (y : Fin m) {r r' : ℝ} (hrr' : r ≤ r') :
    (captured d X r).card + (ballNew d X y r').card ≤
      (captured d (insert y X) r').card := by
  classical
  have hdisj : Disjoint (captured d X r) (ballNew d X y r') := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [captured, Finset.mem_filter] at hi1
    rw [ballNew, Finset.mem_filter] at hi2
    rcases hi1.2 with ⟨c, hcX, hdic⟩
    have hlt := hi2.2.2 c hcX
    exact absurd (le_trans hdic hrr') (not_le_of_gt hlt)
  have hsub : captured d X r ∪ ballNew d X y r' ⊆ captured d (insert y X) r' := by
    intro i hi
    rw [captured, Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · rw [captured, Finset.mem_filter] at hi1
      rcases hi1.2 with ⟨c, hcX, hdic⟩
      exact ⟨c, Finset.mem_insert_of_mem hcX, le_trans hdic hrr'⟩
    · rw [ballNew, Finset.mem_filter] at hi2
      exact ⟨y, Finset.mem_insert_self y X, hi2.2.1⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

private lemma maxDist_mem_candRadii_of_blocker {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) (hd : IsPseudometric d)
    (X : Finset (Fin m)) (r : ℝ) (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hcard : n ≤ k * S.card) (hr : r ≤ maxDist d y S hS)
    (hblk : ∀ i ∈ S, ∀ c ∈ X, (1 + Real.sqrt 2) * dist d i y < dist d i c) :
    maxDist d y S hS ∈ candRadii k d X r := by
  classical
  set rS := maxDist d y S hS
  by_cases hcap : ∃ i ∈ S, ∃ c ∈ X, dist d i c ≤ rS
  · rcases hcap with ⟨i0, hi0, c, hcX, hdic⟩
    exact False.elim (no_blocker_of_captured d hd X y S hS hi0 hcX hdic hblk)
  · push Not at hcap
    rw [candRadii, Finset.mem_filter]
    refine ⟨maxDist_mem_allRadii d y S hS, hr, y, ?_⟩
    have hSsub : S ⊆ ballNew d X y rS := by
      intro i hi
      rw [ballNew, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, le_maxDist d y S hS hi, fun c hcX => hcap i hi c hcX⟩
    exact le_trans hcard (Nat.mul_le_mul_left k (Finset.card_le_card hSsub))

private lemma greedyRun_card_le {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) :
    ∀ t : ℕ, (greedyRun k d t).X.card ≤ t
  | 0 => by simp [greedyRun]
  | t + 1 => by
      have ih := greedyRun_card_le k d t
      dsimp only [greedyRun, greedyStep]
      by_cases hs : (greedyRun k d t).stopped = true
      · simp only [hs, ↓reduceIte]
        exact Nat.le_succ_of_le ih
      · by_cases hc : (candRadii k d (greedyRun k d t).X (greedyRun k d t).r).Nonempty
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
          exact Nat.le_succ_of_le ih

private lemma greedyRun_captured_lb {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) :
    ∀ t : ℕ, (greedyRun k d t).stopped = false →
      t * n ≤ k * (captured d (greedyRun k d t).X (greedyRun k d t).r).card
  | 0, _ => by simp
  | t + 1, hst => by
      dsimp only [greedyRun, greedyStep] at hst ⊢
      by_cases hs : (greedyRun k d t).stopped = true
      · simp [hs] at hst
      · have hprev : (greedyRun k d t).stopped = false := Bool.eq_false_iff.mpr hs
        by_cases hc : (candRadii k d (greedyRun k d t).X (greedyRun k d t).r).Nonempty
        · simp only [hprev, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
          have ih := greedyRun_captured_lb k d t hprev
          set cands := candRadii k d (greedyRun k d t).X (greedyRun k d t).r
          set r' := cands.min' hc
          have hmem := Finset.mem_filter.mp (Finset.min'_mem cands hc)
          have hrr' : (greedyRun k d t).r ≤ r' := hmem.2.1
          have hy := Classical.choose_spec hmem.2.2
          have hcap := captured_union_ballNew_le d (greedyRun k d t).X
            (Classical.choose hmem.2.2) hrr'
          calc
            (t + 1) * n = t * n + n := by ring
            _ ≤ k * (captured d (greedyRun k d t).X (greedyRun k d t).r).card +
                k * (ballNew d (greedyRun k d t).X
                  (Classical.choose hmem.2.2) r').card :=
              Nat.add_le_add ih hy
            _ = k * ((captured d (greedyRun k d t).X (greedyRun k d t).r).card +
                (ballNew d (greedyRun k d t).X
                  (Classical.choose hmem.2.2) r').card) := by
              rw [Nat.mul_add]
            _ ≤ k * (captured d (insert (Classical.choose hmem.2.2)
                (greedyRun k d t).X) r').card :=
              Nat.mul_le_mul_left k hcap
        · simp [hprev, hc] at hst

private lemma greedyRun_no_early_blocker {n m : ℕ} (k : ℕ)
    (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ) (hd : IsPseudometric d) :
    ∀ t : ℕ, ∀ (y : Fin m) (S : Finset (Fin n)) (hS : S.Nonempty),
      n ≤ k * S.card →
      (∀ i ∈ S, ∀ c ∈ (greedyRun k d t).X,
        (1 + Real.sqrt 2) * dist d i y < dist d i c) →
      (greedyRun k d t).stopped = false ∧ (greedyRun k d t).r ≤ maxDist d y S hS
  | 0, y, S, hS, _, _ => by
      exact ⟨rfl, maxDist_nonneg d hd y S hS⟩
  | t + 1, y, S, hS, hcard, hblk => by
      dsimp only [greedyRun, greedyStep] at hblk ⊢
      by_cases hs : (greedyRun k d t).stopped = true
      · simp only [hs, ↓reduceIte] at hblk ⊢
        have hprev := greedyRun_no_early_blocker k d hd t y S hS hcard hblk
        simp [hs] at hprev
      · have hstf : (greedyRun k d t).stopped = false := Bool.eq_false_iff.mpr hs
        by_cases hc : (candRadii k d (greedyRun k d t).X (greedyRun k d t).r).Nonempty
        · simp only [hstf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte] at hblk ⊢
          have hsub : (greedyRun k d t).X ⊆ insert
              (Classical.choose (Finset.mem_filter.mp (Finset.min'_mem _ hc)).2.2)
              (greedyRun k d t).X :=
            Finset.subset_insert _ _
          have hblk0 : ∀ i ∈ S, ∀ c ∈ (greedyRun k d t).X,
              (1 + Real.sqrt 2) * dist d i y < dist d i c :=
            fun i hi c hcX => hblk i hi c (hsub hcX)
          have hprev := greedyRun_no_early_blocker k d hd t y S hS hcard hblk0
          refine ⟨trivial, ?_⟩
          exact Finset.min'_le _ (maxDist d y S hS)
            (maxDist_mem_candRadii_of_blocker k d hd (greedyRun k d t).X
              (greedyRun k d t).r y S hS hcard hprev.2 hblk0)
        · simp only [hstf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte] at hblk ⊢
          have hprev := greedyRun_no_early_blocker k d hd t y S hS hcard hblk
          have hrS_mem := maxDist_mem_candRadii_of_blocker k d hd (greedyRun k d t).X
            (greedyRun k d t).r y S hS hcard hprev.2 hblk
          exact False.elim (hc ⟨maxDist d y S hS, hrS_mem⟩)

end CsJFair0034Upper

theorem BR.solution : Boundless.Problems.Curated.ProportionalClusteringCore.Upper := by
  intro n m k d hd hn hk hkm
  let st := CsJFair0034Upper.greedyRun k d k
  have hcard_le : st.X.card ≤ k := CsJFair0034Upper.greedyRun_card_le k d k
  have hm_univ : k ≤ Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hkm
  obtain ⟨X, hsub, hcard⟩ := Finset.exists_superset_card_eq hcard_le hm_univ
  refine ⟨X, hcard, ?_⟩
  intro hblk
  rcases hblk with ⟨y, S, hScard, hSblk⟩
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hmt
    rw [hmt, Finset.card_empty, Nat.mul_zero] at hScard
    omega
  have hblk_st : ∀ i ∈ S, ∀ c ∈ st.X,
      (1 + Real.sqrt 2) * CsJFair0034Upper.dist d i y <
        CsJFair0034Upper.dist d i c :=
    fun i hi c hcX => hSblk i hi c (hsub hcX)
  have hno := CsJFair0034Upper.greedyRun_no_early_blocker k d hd k y S hSne hScard hblk_st
  have hcap_lb := CsJFair0034Upper.greedyRun_captured_lb k d k hno.1
  have hle_n : n ≤ (CsJFair0034Upper.captured d st.X st.r).card :=
    Nat.le_of_mul_le_mul_left hcap_lb (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hle_univ : (Finset.univ : Finset (Fin n)).card ≤
      (CsJFair0034Upper.captured d st.X st.r).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hle_n
  have heq : CsJFair0034Upper.captured d st.X st.r = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle_univ
  have ⟨i0, hi0⟩ := hSne
  have hi0_cap : i0 ∈ CsJFair0034Upper.captured d st.X st.r := by
    rw [heq]
    exact Finset.mem_univ i0
  classical
  rw [CsJFair0034Upper.captured, Finset.mem_filter] at hi0_cap
  rcases hi0_cap.2 with ⟨c, hcX, hdic⟩
  exact CsJFair0034Upper.no_blocker_of_captured d hd st.X y S hSne hi0 hcX
    (le_trans hdic hno.2) hblk_st

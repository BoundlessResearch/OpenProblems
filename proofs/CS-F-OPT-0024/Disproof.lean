import Boundless.Problems.Curated.VoronoiGameLineFacilityAdvantage
import Mathlib

open Boundless.Problems.Curated.VoronoiGameLineFacilityAdvantage

namespace VGRefute

theorem geo (x : ℝ) (s v : ℕ) (hsv : s ≤ v) (h : x < 2 ^ s ∨ 2 ^ (v + 1) ≤ x) :
    |(2:ℝ) ^ v - 2 ^ s| < |(2:ℝ) ^ v - x| := by
  have h1 : (2:ℝ) ^ s ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hsv
  have h2 : (0:ℝ) < 2 ^ s := by positivity
  rw [abs_of_nonneg (by linarith)]
  rcases h with h | h
  · rw [abs_of_pos (by linarith)]; linarith
  · have h3 : (2:ℝ) ^ (v + 1) = 2 * 2 ^ v := by ring
    rw [abs_of_neg (by linarith)]; linarith

theorem block (x : ℝ) : ∃ c : ℕ, c ≤ 26 ∧ (∀ j, j < c → (2:ℝ) ^ j ≤ x) ∧ (c < 26 → x < 2 ^ c) := by
  classical
  have hex : ∃ j : ℕ, j = 26 ∨ x < 2 ^ j := ⟨26, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), ?_, ?_⟩
  · intro j hj
    have := Nat.find_min hex hj
    simp only [not_or, not_lt] at this
    exact this.2
  · intro hc
    rcases Nat.find_spec hex with h | h
    · omega
    · exact h

theorem block_use (x : ℝ) (c s v : ℕ) (_hc : c ≤ 26) (h1 : ∀ j, j < c → (2:ℝ) ^ j ≤ x)
    (h2 : c < 26 → x < 2 ^ c) (hs : s ≤ 24) (_hv : v ≤ 24) (h : c ≤ s ∨ v + 2 ≤ c) :
    x < 2 ^ s ∨ 2 ^ (v + 1) ≤ x := by
  rcases h with h | h
  · left
    have : (2:ℝ) ^ c ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) h
    have := h2 (by omega)
    linarith
  · right
    exact h1 _ (by omega)

/-- covered indices -/
def Cov (c : Fin 4 → ℕ) (s : Fin 3 → ℕ) (v : ℕ) : Prop :=
  ∃ t, s t ≤ v ∧ ∀ i, c i ≤ s t ∨ v + 2 ≤ c i

open Classical in
theorem three_runs (c : Fin 4 → ℕ) (a0 b0 a1 b1 a2 b2 : ℕ)
    (o1 : b0 ≤ a1) (o2 : b1 ≤ a2) (o3 : b2 ≤ 25) (o4 : b0 ≤ 25) (o5 : b1 ≤ 25)
    (o6 : b0 ≤ a2)
    (h0 : ∀ v, a0 ≤ v → v < b0 → ∀ i, c i ≤ a0 ∨ v + 2 ≤ c i)
    (h1 : ∀ v, a1 ≤ v → v < b1 → ∀ i, c i ≤ a1 ∨ v + 2 ≤ c i)
    (h2 : ∀ v, a2 ≤ v → v < b2 → ∀ i, c i ≤ a2 ∨ v + 2 ≤ c i)
    (hsum : 13 ≤ (b0 - a0) + (b1 - a1) + (b2 - a2)) :
    ∃ s : Fin 3 → ℕ, 13 ≤ ((Finset.range 25).filter (fun v => Cov c s v)).card := by
  classical
  refine ⟨![a0, a1, a2], ?_⟩
  have hsub : (Finset.Ico a0 b0 ∪ Finset.Ico a1 b1) ∪ Finset.Ico a2 b2 ⊆
      (Finset.range 25).filter (fun v => Cov c ![a0, a1, a2] v) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_Ico] at hv
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hv with (hv | hv) | hv
    · exact ⟨by omega, 0, by simp; omega, by simpa using h0 v hv.1 hv.2⟩
    · exact ⟨by omega, 1, by simp; omega, by simpa using h1 v hv.1 hv.2⟩
    · exact ⟨by omega, 2, by simp; omega, by simpa using h2 v hv.1 hv.2⟩
  have hd1 : Disjoint (Finset.Ico a0 b0) (Finset.Ico a1 b1) := by
    rw [Finset.disjoint_left]; intro v h h'; simp only [Finset.mem_Ico] at h h'; omega
  have hd2 : Disjoint (Finset.Ico a0 b0 ∪ Finset.Ico a1 b1) (Finset.Ico a2 b2) := by
    rw [Finset.disjoint_left]; intro v h h'
    simp only [Finset.mem_union, Finset.mem_Ico] at h h'; omega
  have := Finset.card_le_card hsub
  have e2 := Finset.card_union_add_card_inter (Finset.Ico a0 b0 ∪ Finset.Ico a1 b1) (Finset.Ico a2 b2)
  have e1 := Finset.card_union_add_card_inter (Finset.Ico a0 b0) (Finset.Ico a1 b1)
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd2, Finset.card_empty] at e2
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd1, Finset.card_empty] at e1
  simp only [Nat.card_Ico] at this e1 e2
  omega

open Classical in
theorem comb_sorted (c : Fin 4 → ℕ) (e0 e1 e2 e3 : ℕ) (m1 : e0 ≤ e1) (m2 : e1 ≤ e2) (m3 : e2 ≤ e3)
    (m4 : e3 ≤ 26) (hc : ∀ i, c i = e0 ∨ c i = e1 ∨ c i = e2 ∨ c i = e3) :
    ∃ s : Fin 3 → ℕ, 13 ≤ ((Finset.range 25).filter (fun v => Cov c s v)).card := by
  have R0 : ∀ v, 0 ≤ v → v < e0 - 1 → ∀ i, c i ≤ 0 ∨ v + 2 ≤ c i := by
    intro v _ hv i; rcases hc i with h | h | h | h <;> omega
  have R1 : ∀ v, e0 ≤ v → v < e1 - 1 → ∀ i, c i ≤ e0 ∨ v + 2 ≤ c i := by
    intro v _ hv i; rcases hc i with h | h | h | h <;> omega
  have R2 : ∀ v, e1 ≤ v → v < e2 - 1 → ∀ i, c i ≤ e1 ∨ v + 2 ≤ c i := by
    intro v _ hv i; rcases hc i with h | h | h | h <;> omega
  have R3 : ∀ v, e2 ≤ v → v < e3 - 1 → ∀ i, c i ≤ e2 ∨ v + 2 ≤ c i := by
    intro v _ hv i; rcases hc i with h | h | h | h <;> omega
  have R4 : ∀ v, e3 ≤ v → v < 25 → ∀ i, c i ≤ e3 ∨ v + 2 ≤ c i := by
    intro v _ hv i; rcases hc i with h | h | h | h <;> omega
  have key : 13 ≤ (e0 - 1 - 0) + (e1 - 1 - e0) + (e2 - 1 - e1) ∨
      13 ≤ (e0 - 1 - 0) + (e1 - 1 - e0) + (e3 - 1 - e2) ∨
      13 ≤ (e0 - 1 - 0) + (e1 - 1 - e0) + (25 - e3) ∨
      13 ≤ (e0 - 1 - 0) + (e2 - 1 - e1) + (e3 - 1 - e2) ∨
      13 ≤ (e0 - 1 - 0) + (e2 - 1 - e1) + (25 - e3) ∨
      13 ≤ (e0 - 1 - 0) + (e3 - 1 - e2) + (25 - e3) ∨
      13 ≤ (e1 - 1 - e0) + (e2 - 1 - e1) + (e3 - 1 - e2) ∨
      13 ≤ (e1 - 1 - e0) + (e2 - 1 - e1) + (25 - e3) ∨
      13 ≤ (e1 - 1 - e0) + (e3 - 1 - e2) + (25 - e3) ∨
      13 ≤ (e2 - 1 - e1) + (e3 - 1 - e2) + (25 - e3) := by omega
  rcases key with h | h | h | h | h | h | h | h | h | h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R1 R2 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R1 R3 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R1 R4 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R2 R3 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R2 R4 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R0 R3 R4 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R1 R2 R3 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R1 R2 R4 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R1 R3 R4 h
  · exact three_runs c _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) R2 R3 R4 h

open Classical in
theorem comb (c : Fin 4 → ℕ) (hc : ∀ i, c i ≤ 26) :
    ∃ s : Fin 3 → ℕ, 13 ≤ ((Finset.range 25).filter (fun v => Cov c s v)).card := by
  set σ := Tuple.sort c
  have hm := Tuple.monotone_sort c
  have m1 : c (σ 0) ≤ c (σ 1) := hm (by decide)
  have m2 : c (σ 1) ≤ c (σ 2) := hm (by decide)
  have m3 : c (σ 2) ≤ c (σ 3) := hm (by decide)
  apply comb_sorted c _ _ _ _ m1 m2 m3 (hc _)
  intro i
  have hi : i = σ (σ.symm i) := (Equiv.apply_symm_apply σ i).symm
  generalize σ.symm i = j at hi
  subst hi
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl <;> simp

theorem bridge (p : ℕ → Bool) : ∀ n : ℕ,
    ((List.range n).filter p).length = ((Finset.range n).filter (fun v => p v = true)).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, bridge p n, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : p n = true
    · simp [h]
    · simp [h]

def V : List ℝ := (List.range 25).map (fun j => (2:ℝ) ^ j)

theorem not_suff : ¬ KSuffices 4 3 := by
  classical
  intro hK
  obtain ⟨P, hP⟩ := hK V (by simp [V])
  choose c hc26 hc1 hc2 using fun i => block (P i)
  obtain ⟨s, hs⟩ := comb c hc26
  have hP' := hP (fun t => (2:ℝ) ^ s t)
  unfold PWins at hP'
  simp only [V, List.filter_map, List.length_map, List.length_range] at hP'
  rw [bridge] at hP'
  -- covered voters are not won by P
  have hnot : ∀ v, v < 25 → Cov c s v → ¬ WonByP P (fun t => (2:ℝ) ^ s t) ((2:ℝ) ^ v) := by
    rintro v hv ⟨t, hst, hcov⟩ ⟨i, hi⟩
    have hs24 : s t ≤ 24 := by omega
    have h1 := geo (P i) (s t) v hst
      (block_use (P i) (c i) (s t) v (hc26 i) (hc1 i) (hc2 i) hs24 (by omega) (hcov i))
    have h2 := hi t
    dsimp only at h2
    linarith
  set A := (Finset.range 25).filter (fun v =>
      ((fun v => @decide (WonByP P (fun t => (2:ℝ) ^ s t) v) (Classical.dec _)) ∘
        (fun j : ℕ => (2:ℝ) ^ j)) v = true) with hA
  set B := (Finset.range 25).filter (fun v => Cov c s v) with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rw [hA, Finset.mem_filter] at hvA
    rw [hB, Finset.mem_filter] at hvB
    simp only [Function.comp_apply, decide_eq_true_eq] at hvA
    exact hnot v (Finset.mem_range.1 hvA.1) hvB.2 hvA.2
  have hU : A ∪ B ⊆ Finset.range 25 := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 h).1
  have e := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.1 hAB, Finset.card_empty] at e
  have hle := Finset.card_le_card hU
  rw [Finset.card_range] at hle
  omega

end VGRefute

theorem BR.solution : ¬ Goal := by
  intro h
  exact VGRefute.not_suff (h 3 (by norm_num)).1

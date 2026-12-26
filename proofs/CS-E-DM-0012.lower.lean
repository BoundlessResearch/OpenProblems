import Boundless.Problems.Curated.CorrelationClusteringSdpGap
import Mathlib.Tactic

namespace BR

open Boundless.Problems.Curated.CorrelationClusteringSdpGap

private def starGraph : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private noncomputable def starVec (i k : Fin 5) : ℝ :=
  if i = 0 then (if k = 0 then 0 else (1 / 2 : ℝ))
  else (if i = k then (1 : ℝ) else 0)

private lemma starVec_dot (i j : Fin 5) :
    dotProduct (starVec i) (starVec j) =
      if i = j then 1 else if i = 0 ∨ j = 0 then (1 / 2 : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    (simp [dotProduct, Fin.sum_univ_five, starVec]; try norm_num)

private lemma starVec_dist (i j : Fin 5) :
    Boundless.Problems.Curated.CorrelationClusteringSdpGap.dist starVec i j =
      if i = j then 0 else if i = 0 ∨ j = 0 then (1 / 2 : ℝ) else 1 := by
  unfold Boundless.Problems.Curated.CorrelationClusteringSdpGap.dist
  rw [starVec_dot]
  split_ifs <;> norm_num

private lemma starVec_feasible : Feasible starVec := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [starVec_dot]
    simp
  · intro i j
    rw [starVec_dot]
    split_ifs <;> norm_num
  · intro i j k
    rw [starVec_dist, starVec_dist, starVec_dist]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

private lemma sdpObj_star : sdpObj starGraph starVec = 2 := by
  unfold sdpObj
  simp only [Fin.sum_univ_five, starGraph, starVec_dist]
  norm_num

private lemma neg_term_ge (f : Fin 5 → Fin 5) (i j : Fin 5) :
    (if f 0 = f i ∧ f 0 = f j then (1 : ℝ) else 0) ≤
      (if f i = f j then (1 : ℝ) else 0) := by
  by_cases h : f 0 = f i ∧ f 0 = f j
  · have hij : f i = f j := h.1.symm.trans h.2
    simp [h, hij]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

private lemma star_bound (p1 p2 p3 p4 : Prop) [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] :
    (3 : ℝ) ≤ (if p1 then 0 else 1) + (if p2 then 0 else 1) +
      (if p3 then 0 else 1) + (if p4 then 0 else 1) +
      (if p1 ∧ p2 then 1 else 0) + (if p1 ∧ p3 then 1 else 0) +
      (if p1 ∧ p4 then 1 else 0) + (if p2 ∧ p3 then 1 else 0) +
      (if p2 ∧ p4 then 1 else 0) + (if p3 ∧ p4 then 1 else 0) := by
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;>
    simp [h1, h2, h3, h4] <;> norm_num

private lemma cost_star_ge_three (f : Fin 5 → Fin 5) : 3 ≤ cost starGraph f := by
  unfold cost
  simp only [Fin.sum_univ_five, starGraph]
  norm_num
  linarith [star_bound (f 0 = f 1) (f 0 = f 2) (f 0 = f 3) (f 0 = f 4),
    neg_term_ge f 1 2, neg_term_ge f 1 3, neg_term_ge f 1 4,
    neg_term_ge f 2 3, neg_term_ge f 2 4, neg_term_ge f 3 4]

theorem solution : Lower := by
  intro c hc
  obtain ⟨f, hf⟩ := hc 5 starGraph starVec starVec_feasible
  rw [sdpObj_star] at hf
  have h3 : (3 : ℝ) ≤ cost starGraph f := cost_star_ge_three f
  linarith

end BR

import Boundless.Problems.Curated.DegreeDiameterThreeSix
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace DegreeDiameterThreeSixUpper

open SimpleGraph Finset
open Boundless.Problems.Curated.DegreeDiameterThreeSix

private noncomputable def ball {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) (k : ℕ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun v => ∃ p : G.Walk v₀ v, p.length ≤ k)

private noncomputable def layer {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) :
    ℕ → Finset (Fin m)
  | 0 => {v₀}
  | k + 1 => ball G v₀ (k + 1) \ ball G v₀ k

private lemma ball_zero_eq {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) :
    ball G v₀ 0 = {v₀} := by
  classical
  ext v
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩

private lemma ball_mono {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : ball G v₀ k₁ ⊆ ball G v₀ k₂ := by
  classical
  intro v hv
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨p, hp⟩ := hv
  exact ⟨p, hp.trans hk⟩

private lemma card_ball_succ {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) (k : ℕ) :
    (ball G v₀ (k + 1)).card = (ball G v₀ k).card + (layer G v₀ (k + 1)).card := by
  have hsub : ball G v₀ k ⊆ ball G v₀ (k + 1) := ball_mono G v₀ (Nat.le_succ k)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simp only [layer]
  omega

private lemma exists_prev_neighbor {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) (k : ℕ)
    {v : Fin m} (hv : v ∈ layer G v₀ (k + 1)) :
    ∃ u ∈ ball G v₀ k, G.Adj u v := by
  classical
  simp only [layer, Finset.mem_sdiff, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨p, hp⟩, hnot⟩ := hv
  have hrev_len : p.reverse.length ≤ k + 1 := by simpa using hp
  cases hq : p.reverse with
  | nil =>
    exact (hnot ⟨SimpleGraph.Walk.nil, Nat.zero_le k⟩).elim
  | @cons _ u _ hvu q =>
    refine ⟨u, ?_, hvu.symm⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hq, SimpleGraph.Walk.length_cons] at hrev_len
    exact ⟨q.reverse, by simpa using Nat.le_of_succ_le_succ hrev_len⟩

private lemma card_layer_one_le {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m)
    (hdeg : (G.neighborSet v₀).ncard ≤ 3) :
    (layer G v₀ 1).card ≤ 3 := by
  classical
  have hsub : layer G v₀ 1 ⊆ (G.neighborSet v₀).toFinset := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := exists_prev_neighbor G v₀ 0 hv
    rw [ball_zero_eq, Finset.mem_singleton] at hu
    subst hu
    simpa [SimpleGraph.mem_neighborSet] using huv
  have h1 : (layer G v₀ 1).card ≤ (G.neighborSet v₀).toFinset.card := Finset.card_le_card hsub
  simpa [Set.ncard_eq_toFinset_card'] using h1.trans (by
    simpa [Set.ncard_eq_toFinset_card'] using hdeg)

private lemma card_layer_succ_succ_le {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) (k : ℕ)
    (hdeg : ∀ v : Fin m, (G.neighborSet v).ncard ≤ 3) :
    (layer G v₀ (k + 2)).card ≤ 2 * (layer G v₀ (k + 1)).card := by
  classical
  have hsub :
      layer G v₀ (k + 2) ⊆
        (layer G v₀ (k + 1)).biUnion (fun u => (G.neighborSet u).toFinset \ ball G v₀ k) := by
    intro v hv
    obtain ⟨u, hu_ball, huv⟩ := exists_prev_neighbor G v₀ (k + 1) hv
    have hu_not_prev : u ∉ ball G v₀ k := by
      intro hu_k
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hu_k
      obtain ⟨p, hp⟩ := hu_k
      have hv_in : v ∈ ball G v₀ (k + 1) := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.concat huv, by simpa using Nat.succ_le_succ hp⟩
      exact (Finset.mem_sdiff.mp hv).2 hv_in
    have hu_layer : u ∈ layer G v₀ (k + 1) := Finset.mem_sdiff.mpr ⟨hu_ball, hu_not_prev⟩
    have hv_not_k : v ∉ ball G v₀ k :=
      fun hvk => (Finset.mem_sdiff.mp hv).2 (ball_mono G v₀ (Nat.le_succ k) hvk)
    refine Finset.mem_biUnion.mpr ⟨u, hu_layer, Finset.mem_sdiff.mpr ⟨?_, hv_not_k⟩⟩
    simpa [SimpleGraph.mem_neighborSet] using huv
  have h1 :
      (layer G v₀ (k + 2)).card ≤
        ∑ u ∈ layer G v₀ (k + 1), ((G.neighborSet u).toFinset \ ball G v₀ k).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 :
      ∀ u ∈ layer G v₀ (k + 1), ((G.neighborSet u).toFinset \ ball G v₀ k).card ≤ 2 := by
    intro u hu
    obtain ⟨w, hw_ball, hwu⟩ := exists_prev_neighbor G v₀ k hu
    have hw_nb : w ∈ (G.neighborSet u).toFinset := by
      simpa [SimpleGraph.mem_neighborSet] using hwu.symm
    have hsdiff_sub :
        (G.neighborSet u).toFinset \ ball G v₀ k ⊆ (G.neighborSet u).toFinset.erase w := by
      intro x hx
      obtain ⟨hxnb, hxnot⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxw => hxnot (hxw ▸ hw_ball), hxnb⟩
    have hcard_le := Finset.card_le_card hsdiff_sub
    rw [Finset.card_erase_of_mem hw_nb] at hcard_le
    have hdu : (G.neighborSet u).toFinset.card ≤ 3 := by
      simpa [Set.ncard_eq_toFinset_card'] using hdeg u
    omega
  calc (layer G v₀ (k + 2)).card
      ≤ ∑ _u ∈ layer G v₀ (k + 1), 2 := h1.trans (Finset.sum_le_sum h2)
    _ = 2 * (layer G v₀ (k + 1)).card := by simp [Nat.mul_comm]

end DegreeDiameterThreeSixUpper

theorem BR.solution : Boundless.Problems.Curated.DegreeDiameterThreeSix.Upper := by
  intro m hm ⟨G, hdeg, hdiam⟩
  let v₀ : Fin m := ⟨0, by omega⟩
  have hb0 : (DegreeDiameterThreeSixUpper.ball G v₀ 0).card = 1 := by
    rw [DegreeDiameterThreeSixUpper.ball_zero_eq, Finset.card_singleton]
  have hl1 : (DegreeDiameterThreeSixUpper.layer G v₀ 1).card ≤ 3 :=
    DegreeDiameterThreeSixUpper.card_layer_one_le G v₀ (hdeg v₀)
  have hl2 : (DegreeDiameterThreeSixUpper.layer G v₀ 2).card ≤ 6 :=
    (DegreeDiameterThreeSixUpper.card_layer_succ_succ_le G v₀ 0 hdeg).trans
      (Nat.mul_le_mul_left 2 hl1)
  have hl3 : (DegreeDiameterThreeSixUpper.layer G v₀ 3).card ≤ 12 :=
    (DegreeDiameterThreeSixUpper.card_layer_succ_succ_le G v₀ 1 hdeg).trans
      (Nat.mul_le_mul_left 2 hl2)
  have hl4 : (DegreeDiameterThreeSixUpper.layer G v₀ 4).card ≤ 24 :=
    (DegreeDiameterThreeSixUpper.card_layer_succ_succ_le G v₀ 2 hdeg).trans
      (Nat.mul_le_mul_left 2 hl3)
  have hl5 : (DegreeDiameterThreeSixUpper.layer G v₀ 5).card ≤ 48 :=
    (DegreeDiameterThreeSixUpper.card_layer_succ_succ_le G v₀ 3 hdeg).trans
      (Nat.mul_le_mul_left 2 hl4)
  have hl6 : (DegreeDiameterThreeSixUpper.layer G v₀ 6).card ≤ 96 :=
    (DegreeDiameterThreeSixUpper.card_layer_succ_succ_le G v₀ 4 hdeg).trans
      (Nat.mul_le_mul_left 2 hl5)
  have hb1 : (DegreeDiameterThreeSixUpper.ball G v₀ 1).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 0).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 1).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 0
  have hb2 : (DegreeDiameterThreeSixUpper.ball G v₀ 2).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 1).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 2).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 1
  have hb3 : (DegreeDiameterThreeSixUpper.ball G v₀ 3).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 2).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 3).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 2
  have hb4 : (DegreeDiameterThreeSixUpper.ball G v₀ 4).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 3).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 4).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 3
  have hb5 : (DegreeDiameterThreeSixUpper.ball G v₀ 5).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 4).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 5).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 4
  have hb6 : (DegreeDiameterThreeSixUpper.ball G v₀ 6).card =
      (DegreeDiameterThreeSixUpper.ball G v₀ 5).card +
      (DegreeDiameterThreeSixUpper.layer G v₀ 6).card :=
    DegreeDiameterThreeSixUpper.card_ball_succ G v₀ 5
  have huniv : DegreeDiameterThreeSixUpper.ball G v₀ 6 = Finset.univ := by
    classical
    ext v
    simp only [DegreeDiameterThreeSixUpper.ball, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hdiam v₀ v
  have hm_eq : (DegreeDiameterThreeSixUpper.ball G v₀ 6).card = m := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  omega

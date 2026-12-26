import Boundless.Problems.Curated.Integral32CompetitiveIncrementalVertexCoverFores
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases

/-
A 17-vertex tree disproving the offline integral 3/2 conjecture.
Only five prefixes are needed. A comparison cover gives an upper budget;
no proof of its optimality is necessary. For a lower bound, (v,v) represents
one already forced vertex, and (u,v) an edge that must be hit. These blocks
are disjoint, so their number bounds the length even after deduplication.
-/
open Boundless.Problems.Curated.IncrementalForestVertexCoverThreeHalves

namespace APSForest

private theorem cut {es : List (Nat × Nat)} {u v : Nat} (side : List Nat)
    (closed : ∀ e ∈ es, e.1 ∈ side ↔ e.2 ∈ side)
    (different : ¬ (u ∈ side ↔ v ∈ side)) : ¬ ForestReach es u v := by
  intro path
  apply different
  clear different
  induction path with
  | refl => exact Iff.rfl
  | step link _ ih =>
    rcases link with h | h
    · exact (closed _ h).trans ih
    · exact (closed _ h).symm.trans ih

private def edges : List (Nat × Nat) :=
  [(11, 12), (0, 11), (12, 14), (8, 9),
   (6, 8), (0, 6), (0, 1), (14, 15),
   (9, 10), (6, 7), (1, 3), (15, 16),
   (12, 13), (3, 4), (4, 5), (1, 2)]

private theorem forest : IsIncrementalForest edges := by
  intro k hk
  have bound : k < 16 := hk
  interval_cases k
  · change 11 < 12 ∧ ¬ ForestReach (edges.take 0) 11 12
    exact ⟨by decide, cut [11] (by decide) (by decide)⟩
  · change 0 < 11 ∧ ¬ ForestReach (edges.take 1) 0 11
    exact ⟨by decide, cut [0] (by decide) (by decide)⟩
  · change 12 < 14 ∧ ¬ ForestReach (edges.take 2) 12 14
    exact ⟨by decide, cut [14] (by decide) (by decide)⟩
  · change 8 < 9 ∧ ¬ ForestReach (edges.take 3) 8 9
    exact ⟨by decide, cut [8] (by decide) (by decide)⟩
  · change 6 < 8 ∧ ¬ ForestReach (edges.take 4) 6 8
    exact ⟨by decide, cut [6] (by decide) (by decide)⟩
  · change 0 < 6 ∧ ¬ ForestReach (edges.take 5) 0 6
    exact ⟨by decide, cut [6, 8, 9] (by decide) (by decide)⟩
  · change 0 < 1 ∧ ¬ ForestReach (edges.take 6) 0 1
    exact ⟨by decide, cut [1] (by decide) (by decide)⟩
  · change 14 < 15 ∧ ¬ ForestReach (edges.take 7) 14 15
    exact ⟨by decide, cut [15] (by decide) (by decide)⟩
  · change 9 < 10 ∧ ¬ ForestReach (edges.take 8) 9 10
    exact ⟨by decide, cut [10] (by decide) (by decide)⟩
  · change 6 < 7 ∧ ¬ ForestReach (edges.take 9) 6 7
    exact ⟨by decide, cut [7] (by decide) (by decide)⟩
  · change 1 < 3 ∧ ¬ ForestReach (edges.take 10) 1 3
    exact ⟨by decide, cut [3] (by decide) (by decide)⟩
  · change 15 < 16 ∧ ¬ ForestReach (edges.take 11) 15 16
    exact ⟨by decide, cut [16] (by decide) (by decide)⟩
  · change 12 < 13 ∧ ¬ ForestReach (edges.take 12) 12 13
    exact ⟨by decide, cut [13] (by decide) (by decide)⟩
  · change 3 < 4 ∧ ¬ ForestReach (edges.take 13) 3 4
    exact ⟨by decide, cut [4] (by decide) (by decide)⟩
  · change 4 < 5 ∧ ¬ ForestReach (edges.take 14) 4 5
    exact ⟨by decide, cut [5] (by decide) (by decide)⟩
  · change 1 < 2 ∧ ¬ ForestReach (edges.take 15) 1 2
    exact ⟨by decide, cut [2] (by decide) (by decide)⟩

private theorem persist {C : Nat → List Nat}
    (inc : ∀ t, 1 ≤ t → t < edges.length → ∀ v ∈ C t, v ∈ C (t+1))
    {s t v : Nat} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ edges.length)
    (hv : v ∈ C s) : v ∈ C t := by
  induction t, hst using Nat.le_induction with
  | base => exact hv
  | succ t h ih =>
    exact inc t (hs.trans h) ht v (ih (Nat.le_of_succ_le ht))

private def pick (C : List Nat) (e : Nat × Nat) : Nat :=
  if e.1 ∈ C then e.1 else e.2

private theorem overflow {C : List Nat} {k : Nat} (budget : 2 * C.eraseDups.length ≤ 3 * k)
    (blocks : List (Nat × Nat))
    (sep : blocks.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2))
    (cost : 3 * k < 2 * blocks.length) (hit : IsVertexCover blocks C) : False := by
  have nd : (blocks.map (pick C)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply sep.imp
    intro a b h
    unfold pick
    split <;> split
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have sub : blocks.map (pick C) ⊆ C.eraseDups := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    apply List.mem_eraseDups.mpr
    unfold pick
    split
    · assumption
    · exact (hit e he).resolve_left (by assumption)
  have lower := nd.length_le_of_subset sub
  rw [List.length_map] at lower
  exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 lower) budget)) cost

private theorem stage2 {C : List Nat} (hit : IsVertexCover (edges.take 2) C)
    (budget : 2 * C.eraseDups.length ≤ 3 * 1) : 11 ∈ C := by
  by_contra miss
  have v12 := (hit (11, 12) (by decide)).resolve_left miss
  have v0 := (hit (0, 11) (by decide)).resolve_right miss
  refine overflow budget
    [(12, 12), (0, 0)]
    (by decide) (by decide) ?_
  simp only [IsVertexCover, List.forall_mem_cons]
  exact ⟨.inl v12, .inl v0, fun _ h => by cases h⟩

private theorem stage7 {C : List Nat} (hit : IsVertexCover (edges.take 7) C)
    (budget : 2 * C.eraseDups.length ≤ 3 * 3)
    (v11 : 11 ∈ C) : 8 ∈ C ∧ 0 ∈ C := by
  have absent : 6 ∉ C := by
    intro v6
    refine overflow budget
      [(11, 11), (6, 6), (12, 14), (8, 9), (0, 1)]
      (by decide) (by decide) ?_
    simp only [IsVertexCover, List.forall_mem_cons]
    exact ⟨.inl v11, .inl v6, hit (12, 14) (by decide),
      hit (8, 9) (by decide), hit (0, 1) (by decide), fun _ h => by cases h⟩
  exact ⟨(hit (6, 8) (by decide)).resolve_left absent, (hit (0, 6) (by decide)).resolve_right absent⟩

private theorem stage11 {C : List Nat} (hit : IsVertexCover (edges.take 11) C)
    (budget : 2 * C.eraseDups.length ≤ 3 * 5)
    (v11 : 11 ∈ C) (v8 : 8 ∈ C) (v0 : 0 ∈ C) : 14 ∈ C := by
  have absent : 15 ∉ C := by
    intro v15
    refine overflow budget
      [(11, 11), (8, 8), (0, 0), (15, 15), (12, 14), (9, 10),
       (6, 7), (1, 3)]
      (by decide) (by decide) ?_
    simp only [IsVertexCover, List.forall_mem_cons]
    exact ⟨.inl v11, .inl v8, .inl v0,
      .inl v15, hit (12, 14) (by decide), hit (9, 10) (by decide),
      hit (6, 7) (by decide), hit (1, 3) (by decide), fun _ h => by cases h⟩
  exact (hit (14, 15) (by decide)).resolve_right absent

private theorem stage14 {C : List Nat} (hit : IsVertexCover (edges.take 14) C)
    (budget : 2 * C.eraseDups.length ≤ 3 * 6)
    (v11 : 11 ∈ C) (v8 : 8 ∈ C) (v0 : 0 ∈ C) (v14 : 14 ∈ C) : 3 ∈ C := by
  have absent : 4 ∉ C := by
    intro v4
    refine overflow budget
      [(11, 11), (8, 8), (0, 0), (14, 14), (4, 4), (9, 10),
       (6, 7), (1, 3), (15, 16), (12, 13)]
      (by decide) (by decide) ?_
    simp only [IsVertexCover, List.forall_mem_cons]
    exact ⟨.inl v11, .inl v8, .inl v0,
      .inl v14, .inl v4, hit (9, 10) (by decide),
      hit (6, 7) (by decide), hit (1, 3) (by decide), hit (15, 16) (by decide),
      hit (12, 13) (by decide), fun _ h => by cases h⟩
  exact (hit (3, 4) (by decide)).resolve_right absent

private theorem stage16 {C : List Nat} (hit : IsVertexCover (edges.take 16) C)
    (budget : 2 * C.eraseDups.length ≤ 3 * 7)
    (v11 : 11 ∈ C) (v8 : 8 ∈ C) (v0 : 0 ∈ C) (v14 : 14 ∈ C) (v3 : 3 ∈ C) : False := by
  refine overflow budget
    [(11, 11), (8, 8), (0, 0), (14, 14), (3, 3), (9, 10),
     (6, 7), (15, 16), (12, 13), (4, 5), (1, 2)]
    (by decide) (by decide) ?_
  simp only [IsVertexCover, List.forall_mem_cons]
  exact ⟨.inl v11, .inl v8, .inl v0,
    .inl v14, .inl v3, hit (9, 10) (by decide),
    hit (6, 7) (by decide), hit (15, 16) (by decide), hit (12, 13) (by decide),
    hit (4, 5) (by decide), hit (1, 2) (by decide), fun _ h => by cases h⟩

end APSForest

open APSForest

theorem BR.solution : ¬ Boundless.Problems.Curated.IncrementalForestVertexCoverThreeHalves.Goal := by
  intro goal
  obtain ⟨C, cov, inc, small⟩ := goal edges forest
  have v11 := stage2 (cov 2 (by decide) (by decide))
    (small 2 (by decide) (by decide) [11] (by unfold IsVertexCover; decide))
  obtain ⟨v8, v0⟩ := stage7 (cov 7 (by decide) (by decide))
    (small 7 (by decide) (by decide) [0, 8, 12] (by unfold IsVertexCover; decide))
    (persist inc (s := 2) (t := 7) (by decide) (by decide) (by decide) v11)
  have v14 := stage11 (cov 11 (by decide) (by decide))
    (small 11 (by decide) (by decide) [1, 6, 9, 11, 14] (by unfold IsVertexCover; decide))
    (persist inc (s := 2) (t := 11) (by decide) (by decide) (by decide) v11)
    (persist inc (s := 7) (t := 11) (by decide) (by decide) (by decide) v8)
    (persist inc (s := 7) (t := 11) (by decide) (by decide) (by decide) v0)
  have v3 := stage14 (cov 14 (by decide) (by decide))
    (small 14 (by decide) (by decide) [0, 3, 6, 9, 12, 15] (by unfold IsVertexCover; decide))
    (persist inc (s := 2) (t := 14) (by decide) (by decide) (by decide) v11)
    (persist inc (s := 7) (t := 14) (by decide) (by decide) (by decide) v8)
    (persist inc (s := 7) (t := 14) (by decide) (by decide) (by decide) v0)
    (persist inc (s := 11) (t := 14) (by decide) (by decide) (by decide) v14)
  exact stage16 (cov 16 (by decide) (by decide))
    (small 16 (by decide) (by decide) [0, 1, 4, 6, 9, 12, 15] (by unfold IsVertexCover; decide))
    (persist inc (s := 2) (t := 16) (by decide) (by decide) (by decide) v11)
    (persist inc (s := 7) (t := 16) (by decide) (by decide) (by decide) v8)
    (persist inc (s := 7) (t := 16) (by decide) (by decide) (by decide) v0)
    (persist inc (s := 11) (t := 16) (by decide) (by decide) (by decide) v14)
    (persist inc (s := 14) (t := 16) (by decide) (by decide) (by decide) v3)

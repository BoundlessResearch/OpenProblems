import Boundless.Problems.Curated.DegreeDiameterFourThree
import Mathlib.Tactic

namespace CS_A_ARCH_0006_Upper

open SimpleGraph
open Boundless.Problems.Curated.DegreeDiameterFourThree

open Classical in
private lemma deg_finset_le {m : ℕ} (G : SimpleGraph (Fin m))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 4) (v : Fin m) :
    (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 4 := by
  have hset : ((Finset.univ.filter (fun w => G.Adj v w) : Finset (Fin m)) : Set (Fin m)) =
      G.neighborSet v := by
    ext w
    simp [SimpleGraph.mem_neighborSet]
  have hcard : (Finset.univ.filter (fun w => G.Adj v w)).card = (G.neighborSet v).ncard := by
    rw [← hset, Set.ncard_coe_finset]
  rw [hcard]
  exact hdeg v

private lemma not_degDiam_4_3 (m : ℕ) (hm : 54 ≤ m) : ¬ DegDiam m 4 3 := by
  classical
  rintro ⟨G, hdeg, hdiam⟩
  let v₀ : Fin m := ⟨0, by omega⟩
  let N : Fin m → Finset (Fin m) := fun v => Finset.univ.filter (fun w => G.Adj v w)
  have hN : ∀ v, (N v).card ≤ 4 := deg_finset_le G hdeg
  let L₀ : Finset (Fin m) := {v₀}
  let L₁ : Finset (Fin m) := N v₀
  let L₂ : Finset (Fin m) := L₁.biUnion (fun u => (N u).erase v₀)
  let step3 : Fin m → Finset (Fin m) := fun w =>
    if h : ∃ u ∈ L₁, G.Adj u w then (N w).erase (Classical.choose h) else ∅
  let L₃ : Finset (Fin m) := L₂.biUnion step3
  have hL₀ : L₀.card = 1 := Finset.card_singleton v₀
  have hL₁ : L₁.card ≤ 4 := hN v₀
  have hL₂ : L₂.card ≤ 12 := by
    calc
      L₂.card ≤ ∑ u ∈ L₁, ((N u).erase v₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ L₁, 3 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hadj : G.Adj u v₀ := (Finset.mem_filter.mp hu).2.symm
            have hv₀ : v₀ ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hadj⟩
            have hcard := Finset.card_erase_of_mem hv₀
            have hle := hN u
            omega
      _ = L₁.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 12 := by omega
  have hL₃ : L₃.card ≤ 36 := by
    calc
      L₃.card ≤ ∑ w ∈ L₂, (step3 w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ L₂, 3 := by
            refine Finset.sum_le_sum fun w hw => ?_
            rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
            have hadj : G.Adj u w := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hwu)).2
            have hex : ∃ u' ∈ L₁, G.Adj u' w := ⟨u, hu, hadj⟩
            dsimp [step3]
            split_ifs
            have hspec := Classical.choose_spec hex
            have hmem : Classical.choose hex ∈ N w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm⟩
            have hcard := Finset.card_erase_of_mem hmem
            have hle := hN w
            omega
      _ = L₂.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 36 := by omega
  have hcover : Finset.univ ⊆ L₀ ∪ L₁ ∪ L₂ ∪ L₃ := by
    intro x _
    rcases hdiam v₀ x with ⟨p, hp⟩
    cases p with
    | nil =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_singleton_self v₀)))
    | @cons _ u _ h₁ p₁ =>
      cases p₁ with
      | nil =>
        have hx1 : x ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₁⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx1))
      | @cons _ w _ h₂ p₂ =>
        cases p₂ with
        | nil =>
          by_cases hxv : x = v₀
          · subst hxv
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_singleton_self v₀)))
          · have hu1 : u ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h₁⟩
            have hx2 : x ∈ L₂ := Finset.mem_biUnion.mpr
              ⟨u, hu1, Finset.mem_erase.mpr ⟨hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₂⟩⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hx2)
        | @cons _ z _ h₃ p₃ =>
          cases p₃ with
          | nil =>
            by_cases hwv : w = v₀
            · subst hwv
              have hx1 : x ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₃⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx1))
            · have hu1 : u ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h₁⟩
              have hw2 : w ∈ L₂ := Finset.mem_biUnion.mpr
                ⟨u, hu1, Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ w, h₂⟩⟩⟩
              have hex : ∃ u' ∈ L₁, G.Adj u' w := ⟨u, hu1, h₂⟩
              by_cases hxu : x = Classical.choose hex
              · rw [hxu]
                have hcu1 : Classical.choose hex ∈ L₁ := (Classical.choose_spec hex).1
                exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_right _ hcu1))
              · have hx3 : x ∈ L₃ := by
                  refine Finset.mem_biUnion.mpr ⟨w, hw2, ?_⟩
                  dsimp [step3]
                  split_ifs
                  exact Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₃⟩⟩
                exact Finset.mem_union_right _ hx3
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
  have htot : m ≤ (L₀ ∪ L₁ ∪ L₂ ∪ L₃).card := by
    have hle := Finset.card_le_card hcover
    simpa using hle
  have hbound : (L₀ ∪ L₁ ∪ L₂ ∪ L₃).card ≤ L₀.card + L₁.card + L₂.card + L₃.card := by
    calc
      (L₀ ∪ L₁ ∪ L₂ ∪ L₃).card
          ≤ (L₀ ∪ L₁ ∪ L₂).card + L₃.card := Finset.card_union_le _ _
      _ ≤ (L₀ ∪ L₁).card + L₂.card + L₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ L₀.card + L₁.card + L₂.card + L₃.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  omega

end CS_A_ARCH_0006_Upper

theorem BR.solution : Boundless.Problems.Curated.DegreeDiameterFourThree.Upper :=
  CS_A_ARCH_0006_Upper.not_degDiam_4_3

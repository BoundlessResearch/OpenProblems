import Boundless.Problems.Curated.KsSatFive
import Mathlib

namespace KsSatFiveUpper

open Boundless.Problems.Curated.KsSatFive

structure PClause (V : ℕ) where
  lits : List (Fin V × Bool)
  nodup : (lits.map Prod.fst).Nodup
  len_le : lits.length ≤ 5

def PClause.hasVar {V : ℕ} (c : PClause V) (v : Fin V) : Bool :=
  c.lits.any fun p => decide (p.1 = v)

def PMaxOcc {V : ℕ} (L : List (PClause V)) : Prop :=
  ∀ v : Fin V, L.countP (fun c => c.hasVar v) ≤ 8

def PUnsat {V : ℕ} (L : List (PClause V)) : Prop :=
  ∀ α : Fin V → Bool, ∃ c ∈ L, ∀ p ∈ c.lits, α p.1 ≠ p.2

def OpenDemands {V : ℕ} (L : List (PClause V)) : List ℕ :=
  L.filterMap fun c => if c.lits.length < 5 then some (5 - c.lits.length) else none

def stepDemands (d₁ d₂ : List ℕ) : List ℕ :=
  (d₁ ++ d₂).filterMap fun k => if k ≤ 1 then none else some (k - 1)

def Buildable (D : List ℕ) : Prop :=
  ∃ (V : ℕ) (L : List (PClause V)), PMaxOcc L ∧ PUnsat L ∧ OpenDemands L = D

lemma openDemands_length_eq_countP {V : ℕ} (L : List (PClause V)) :
    (OpenDemands L).length = L.countP (fun c => decide (c.lits.length < 5)) := by
  induction L with
  | nil => simp [OpenDemands]
  | cons c cs ih =>
    unfold OpenDemands at ih ⊢
    by_cases h : c.lits.length < 5
    · simp [h, ih]
    · simp [h, ih]

lemma buildable_leaf : Buildable [5] := by
  refine ⟨0, [⟨[], by simp, by simp⟩], ?_, ?_, ?_⟩
  · intro v
    exact Fin.elim0 v
  · intro α
    exact ⟨⟨[], by simp, by simp⟩, by simp, by simp⟩
  · rfl

lemma buildable_step {D₁ D₂ : List ℕ} (h₁ : Buildable D₁) (h₂ : Buildable D₂)
    (hlen : D₁.length + D₂.length ≤ 8) : Buildable (stepDemands D₁ D₂) := by
  rcases h₁ with ⟨V₁, L₁, hocc₁, hunsat₁, hd₁⟩
  rcases h₂ with ⟨V₂, L₂, hocc₂, hunsat₂, hd₂⟩
  let V := V₁ + V₂ + 1
  let emb₁ : Fin V₁ → Fin V := fun v => ⟨v.1, by omega⟩
  let emb₂ : Fin V₂ → Fin V := fun v => ⟨V₁ + v.1, by omega⟩
  let x : Fin V := ⟨V₁ + V₂, by omega⟩
  have hemb₁_inj : Function.Injective emb₁ := by
    intro a b hab
    exact Fin.ext (by simpa [emb₁] using congrArg Fin.val hab)
  have hemb₂_inj : Function.Injective emb₂ := by
    intro a b hab
    have : V₁ + a.1 = V₁ + b.1 := by simpa [emb₂] using congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hne₁ : ∀ v : Fin V₁, emb₁ v ≠ x := by
    intro v h
    have := congrArg Fin.val h
    simp [emb₁, x] at this
    omega
  have hne₂ : ∀ v : Fin V₂, emb₂ v ≠ x := by
    intro v h
    have := congrArg Fin.val h
    simp [emb₂, x] at this
    omega
  have hdisj : ∀ (v₁ : Fin V₁) (v₂ : Fin V₂), emb₁ v₁ ≠ emb₂ v₂ := by
    intro v₁ v₂ h
    have := congrArg Fin.val h
    simp [emb₁, emb₂] at this
    omega
  let ext₁ : PClause V₁ → PClause V := fun c =>
    if hlt : c.lits.length < 5 then
      ⟨(x, true) :: c.lits.map (fun p => (emb₁ p.1, p.2)),
        by
          rw [List.map_cons, List.nodup_cons]
          constructor
          · intro hmem
            simp only [List.map_map, List.mem_map, Function.comp_apply] at hmem
            rcases hmem with ⟨p, _, hp⟩
            exact hne₁ p.1 hp
          · rw [List.map_map]
            have hcomp : (Prod.fst ∘ fun p : Fin V₁ × Bool => (emb₁ p.1, p.2)) = emb₁ ∘ Prod.fst := rfl
            rw [hcomp, ← List.map_map]
            exact c.nodup.map hemb₁_inj,
        by simp; omega⟩
    else
      ⟨c.lits.map (fun p => (emb₁ p.1, p.2)),
        by
          rw [List.map_map]
          have hcomp : (Prod.fst ∘ fun p : Fin V₁ × Bool => (emb₁ p.1, p.2)) = emb₁ ∘ Prod.fst := rfl
          rw [hcomp, ← List.map_map]
          exact c.nodup.map hemb₁_inj,
        by simp [c.len_le]⟩
  let ext₂ : PClause V₂ → PClause V := fun c =>
    if hlt : c.lits.length < 5 then
      ⟨(x, false) :: c.lits.map (fun p => (emb₂ p.1, p.2)),
        by
          rw [List.map_cons, List.nodup_cons]
          constructor
          · intro hmem
            simp only [List.map_map, List.mem_map, Function.comp_apply] at hmem
            rcases hmem with ⟨p, _, hp⟩
            exact hne₂ p.1 hp
          · rw [List.map_map]
            have hcomp : (Prod.fst ∘ fun p : Fin V₂ × Bool => (emb₂ p.1, p.2)) = emb₂ ∘ Prod.fst := rfl
            rw [hcomp, ← List.map_map]
            exact c.nodup.map hemb₂_inj,
        by simp; omega⟩
    else
      ⟨c.lits.map (fun p => (emb₂ p.1, p.2)),
        by
          rw [List.map_map]
          have hcomp : (Prod.fst ∘ fun p : Fin V₂ × Bool => (emb₂ p.1, p.2)) = emb₂ ∘ Prod.fst := rfl
          rw [hcomp, ← List.map_map]
          exact c.nodup.map hemb₂_inj,
        by simp [c.len_le]⟩
  refine ⟨V, L₁.map ext₁ ++ L₂.map ext₂, ?_, ?_, ?_⟩
  · intro v
    rw [List.countP_append, List.countP_map, List.countP_map]
    by_cases hv1 : v.1 < V₁
    · let v₁ : Fin V₁ := ⟨v.1, hv1⟩
      have hv_eq : v = emb₁ v₁ := Fin.ext rfl
      have h1 : (fun c => (ext₁ c).hasVar v) = (fun c => c.hasVar v₁) := by
        funext c
        apply Bool.eq_iff_iff.mpr
        by_cases hlt : c.lits.length < 5
        · simp only [ext₁, hlt, dite_true, PClause.hasVar, List.any_cons, List.any_map,
            Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
          constructor
          · rintro (hx | ⟨p, hp, hpv⟩)
            · exfalso; exact hne₁ v₁ (hv_eq.symm.trans hx.symm)
            · exact ⟨p, hp, hemb₁_inj (hpv.trans hv_eq)⟩
          · rintro ⟨p, hp, hpv⟩
            exact Or.inr ⟨p, hp, by rw [hpv, hv_eq]⟩
        · simp only [ext₁, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
            decide_eq_true_eq, List.any_eq_true]
          constructor
          · rintro ⟨p, hp, hpv⟩
            exact ⟨p, hp, hemb₁_inj (hpv.trans hv_eq)⟩
          · rintro ⟨p, hp, hpv⟩
            exact ⟨p, hp, by rw [hpv, hv_eq]⟩
      have h2 : (fun c => (ext₂ c).hasVar v) = (fun _ => false) := by
        funext c
        apply Bool.eq_false_iff.mpr
        intro h
        by_cases hlt : c.lits.length < 5
        · simp only [ext₂, hlt, dite_true, PClause.hasVar, List.any_cons, List.any_map,
            Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
          rcases h with hx | ⟨p, _, hpv⟩
          · exact hne₁ v₁ (hv_eq.symm.trans hx.symm)
          · exact hdisj v₁ p.1 (hv_eq.symm.trans hpv.symm)
        · simp only [ext₂, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
            decide_eq_true_eq, List.any_eq_true] at h
          rcases h with ⟨p, _, hpv⟩
          exact hdisj v₁ p.1 (hv_eq.symm.trans hpv.symm)
      change L₁.countP (fun c => (ext₁ c).hasVar v) + L₂.countP (fun c => (ext₂ c).hasVar v) ≤ 8
      rw [h1, h2, List.countP_false]; simp only [Function.const_apply, Nat.add_zero]
      exact hocc₁ v₁
    · by_cases hv2 : v.1 < V₁ + V₂
      · let v₂ : Fin V₂ := ⟨v.1 - V₁, by omega⟩
        have hv_eq : v = emb₂ v₂ := Fin.ext (by simp [emb₂, v₂]; omega)
        have h1 : (fun c => (ext₁ c).hasVar v) = (fun _ => false) := by
          funext c
          apply Bool.eq_false_iff.mpr
          intro h
          by_cases hlt : c.lits.length < 5
          · simp only [ext₁, hlt, dite_true, PClause.hasVar, List.any_cons, List.any_map,
              Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
            rcases h with hx | ⟨p, _, hpv⟩
            · exact hne₂ v₂ (hv_eq.symm.trans hx.symm)
            · exact hdisj p.1 v₂ (hpv.trans hv_eq)
          · simp only [ext₁, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
              decide_eq_true_eq, List.any_eq_true] at h
            rcases h with ⟨p, _, hpv⟩
            exact hdisj p.1 v₂ (hpv.trans hv_eq)
        have h2 : (fun c => (ext₂ c).hasVar v) = (fun c => c.hasVar v₂) := by
          funext c
          apply Bool.eq_iff_iff.mpr
          by_cases hlt : c.lits.length < 5
          · simp only [ext₂, hlt, dite_true, PClause.hasVar, List.any_cons, List.any_map,
              Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            constructor
            · rintro (hx | ⟨p, hp, hpv⟩)
              · exfalso; exact hne₂ v₂ (hv_eq.symm.trans hx.symm)
              · exact ⟨p, hp, hemb₂_inj (hpv.trans hv_eq)⟩
            · rintro ⟨p, hp, hpv⟩
              exact Or.inr ⟨p, hp, by rw [hpv, hv_eq]⟩
          · simp only [ext₂, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
              decide_eq_true_eq, List.any_eq_true]
            constructor
            · rintro ⟨p, hp, hpv⟩
              exact ⟨p, hp, hemb₂_inj (hpv.trans hv_eq)⟩
            · rintro ⟨p, hp, hpv⟩
              exact ⟨p, hp, by rw [hpv, hv_eq]⟩
        change L₁.countP (fun c => (ext₁ c).hasVar v) + L₂.countP (fun c => (ext₂ c).hasVar v) ≤ 8
        rw [h1, h2, List.countP_false]; simp only [Function.const_apply, Nat.zero_add]
        exact hocc₂ v₂
      · have hv_eq : v = x := Fin.ext (by simp [x]; omega)
        have h1 : (fun c => (ext₁ c).hasVar v) = (fun c => decide (c.lits.length < 5)) := by
          funext c
          apply Bool.eq_iff_iff.mpr
          by_cases hlt : c.lits.length < 5
          · simp [ext₁, hlt, PClause.hasVar, hv_eq]
          · simp only [ext₁, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
              decide_eq_true_eq, List.any_eq_true, decide_false, Bool.false_eq_true, iff_false,
              not_exists, not_and]
            intro p _ hpv
            exact hne₁ p.1 (hpv.trans hv_eq)
        have h2 : (fun c => (ext₂ c).hasVar v) = (fun c => decide (c.lits.length < 5)) := by
          funext c
          apply Bool.eq_iff_iff.mpr
          by_cases hlt : c.lits.length < 5
          · simp [ext₂, hlt, PClause.hasVar, hv_eq]
          · simp only [ext₂, hlt, dite_false, PClause.hasVar, List.any_map, Function.comp_apply,
              decide_eq_true_eq, List.any_eq_true, decide_false, Bool.false_eq_true, iff_false,
              not_exists, not_and]
            intro p _ hpv
            exact hne₂ p.1 (hpv.trans hv_eq)
        change L₁.countP (fun c => (ext₁ c).hasVar v) + L₂.countP (fun c => (ext₂ c).hasVar v) ≤ 8
        rw [h1, h2, ← openDemands_length_eq_countP, ← openDemands_length_eq_countP, hd₁, hd₂]
        exact hlen
  · intro α
    cases hx : α x
    · obtain ⟨c, hcL, hcf⟩ := hunsat₁ (fun v₁ => α (emb₁ v₁))
      refine ⟨ext₁ c, List.mem_append_left _ (List.mem_map_of_mem hcL), ?_⟩
      intro p hp
      by_cases hlt : c.lits.length < 5
      · simp only [ext₁, hlt, dite_true, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · simp [hx]
        · exact hcf q hq
      · simp only [ext₁, hlt, dite_false, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        exact hcf q hq
    · obtain ⟨c, hcL, hcf⟩ := hunsat₂ (fun v₂ => α (emb₂ v₂))
      refine ⟨ext₂ c, List.mem_append_right _ (List.mem_map_of_mem hcL), ?_⟩
      intro p hp
      by_cases hlt : c.lits.length < 5
      · simp only [ext₂, hlt, dite_true, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · simp [hx]
        · exact hcf q hq
      · simp only [ext₂, hlt, dite_false, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        exact hcf q hq
  · rw [← hd₁, ← hd₂]
    unfold OpenDemands stepDemands
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_map, List.filterMap_map,
      List.filterMap_filterMap, List.filterMap_filterMap]
    congr 1
    · refine List.filterMap_congr fun c _ => ?_
      have hle := c.len_le
      by_cases hlt : c.lits.length < 5
      · by_cases hlt4 : c.lits.length < 4
        · have h1 : ¬ (5 - c.lits.length ≤ 1) := by omega
          have h2 : (ext₁ c).lits.length < 5 := by simp [ext₁, hlt]; omega
          have h3 : 5 - (ext₁ c).lits.length = 5 - c.lits.length - 1 := by simp [ext₁, hlt]; omega
          simp [hlt, h1, h2, h3]
        · have h1 : 5 - c.lits.length ≤ 1 := by omega
          have h2 : ¬ ((ext₁ c).lits.length < 5) := by simp [ext₁, hlt]; omega
          simp [hlt, h1, h2]
      · have h2 : ¬ ((ext₁ c).lits.length < 5) := by simp [ext₁, hlt]
        simp [hlt, h2]
    · refine List.filterMap_congr fun c _ => ?_
      have hle := c.len_le
      by_cases hlt : c.lits.length < 5
      · by_cases hlt4 : c.lits.length < 4
        · have h1 : ¬ (5 - c.lits.length ≤ 1) := by omega
          have h2 : (ext₂ c).lits.length < 5 := by simp [ext₂, hlt]; omega
          have h3 : 5 - (ext₂ c).lits.length = 5 - c.lits.length - 1 := by simp [ext₂, hlt]; omega
          simp [hlt, h1, h2, h3]
        · have h1 : 5 - c.lits.length ≤ 1 := by omega
          have h2 : ¬ ((ext₂ c).lits.length < 5) := by simp [ext₂, hlt]; omega
          simp [hlt, h1, h2]
      · have h2 : ¬ ((ext₂ c).lits.length < 5) := by simp [ext₂, hlt]
        simp [hlt, h2]

lemma countP_eq_card_filter_fin {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun j : Fin L.length => p (L.get j) = true)).card = L.countP p := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons]
    have hsplit :
        (Finset.univ.filter (fun j : Fin (a :: l).length => p ((a :: l).get j) = true)).card =
          (if p a = true then 1 else 0) +
          (Finset.univ.filter (fun j : Fin l.length => p (l.get j) = true)).card := by
      let S := Finset.univ.filter (fun j : Fin (a :: l).length => p ((a :: l).get j) = true)
      let T := Finset.univ.filter (fun j : Fin l.length => p (l.get j) = true)
      have himg : (T.image Fin.succ) = S.erase 0 := by
        ext j
        simp only [S, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨Fin.succ_ne_zero k, hk⟩
        · rintro ⟨hj0, hjp⟩
          refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
          have hget : l.get (j.pred hj0) = (a :: l).get j := by
            have h1 : (a :: l).get (Fin.succ (j.pred hj0)) = l.get (j.pred hj0) := rfl
            rw [← h1, Fin.succ_pred]
          rw [hget]
          exact hjp
      have hcard_img : (S.erase 0).card = T.card := by
        rw [← himg, Finset.card_image_of_injective _ (Fin.succ_injective _)]
      change S.card = (if p a = true then 1 else 0) + T.card
      by_cases hpa : p a = true
      · have h0 : (0 : Fin (a :: l).length) ∈ S := by
          simp [S, hpa]
        have h1 := Finset.card_erase_add_one h0
        simp only [hpa, ite_true]
        omega
      · have h0 : (0 : Fin (a :: l).length) ∉ S := by
          simp [S, hpa]
        rw [Finset.erase_eq_of_notMem h0] at hcard_img
        simp [hpa]
        exact hcard_img
    rw [hsplit, ih]
    cases p a <;> simp [Nat.add_comm]

lemma buildable_nil_imp_upper (h : Buildable []) :
    Boundless.Problems.Curated.KsSatFive.Upper := by
  rcases h with ⟨V, L, hocc, hunsat, hopen⟩
  have hall5 : ∀ c ∈ L, c.lits.length = 5 := by
    intro c hc
    have hnotlt : ¬ (c.lits.length < 5) := by
      intro hlt
      have hmem : (5 - c.lits.length) ∈ OpenDemands L := by
        unfold OpenDemands
        rw [List.mem_filterMap]
        exact ⟨c, hc, by simp [hlt]⟩
      rw [hopen] at hmem
      exact List.not_mem_nil hmem
    have := c.len_le
    omega
  let F : Fin L.length → Clause V := fun j =>
    let c := L.get j
    have hc5 : c.lits.length = 5 := hall5 c (List.get_mem L j)
    { var := fun i => (c.lits.get ⟨i.1, by omega⟩).1
      inj := by
        intro i₁ i₂ heq
        have hnd := c.nodup
        rw [List.nodup_iff_injective_get] at hnd
        have hget : (c.lits.map Prod.fst).get ⟨i₁.1, by simp [hc5]⟩ =
            (c.lits.map Prod.fst).get ⟨i₂.1, by simp [hc5]⟩ := by
          simpa using heq
        have hidx := hnd hget
        exact Fin.ext (by simpa using congrArg Fin.val hidx)
      sign := fun i => (c.lits.get ⟨i.1, by omega⟩).2 }
  intro hall
  have hmax : MaxOcc F 8 := by
    intro v
    have hpred :
        (Finset.univ.filter fun j : Fin L.length => ∃ i : Fin 5, (F j).var i = v) =
          (Finset.univ.filter fun j : Fin L.length => (L.get j).hasVar v = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PClause.hasVar, List.any_eq_true,
        decide_eq_true_eq]
      have hc5 : (L.get j).lits.length = 5 := hall5 (L.get j) (List.get_mem L j)
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(L.get j).lits.get ⟨i.1, by omega⟩, List.get_mem _ _, hi⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨⟨k.1, by omega⟩, rfl⟩
    rw [hpred]
    have hcard :
        (Finset.univ.filter fun j : Fin L.length => (L.get j).hasVar v = true).card =
          L.countP (fun c => c.hasVar v) := by
      convert countP_eq_card_filter_fin L (fun c => c.hasVar v)
    rw [hcard]
    exact hocc v
  obtain ⟨α, hα⟩ := hall V L.length F hmax
  obtain ⟨c, hcL, hcf⟩ := hunsat α
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hcL
  obtain ⟨i, hi⟩ := hα j
  have hc5 : (L.get j).lits.length = 5 := hall5 (L.get j) (List.get_mem L j)
  exact hcf ((L.get j).lits.get ⟨i.1, by omega⟩) (List.get_mem _ _) hi

theorem upper_proof : Boundless.Problems.Curated.KsSatFive.Upper := by
  have h0 := buildable_leaf
  have h1 := buildable_step h0 h0 (by decide)
  have h2 := buildable_step h1 h0 (by decide)
  have h3 := buildable_step h2 h1 (by decide)
  have h4 := buildable_step h3 h0 (by decide)
  have h5 := buildable_step h4 h0 (by decide)
  have h6 := buildable_step h1 h1 (by decide)
  have h7 := buildable_step h6 h0 (by decide)
  have h8 := buildable_step h7 h0 (by decide)
  have h9 := buildable_step h8 h0 (by decide)
  have h10 := buildable_step h5 h9 (by decide)
  have h11 := buildable_step h10 h9 (by decide)
  have h12 := buildable_step h11 h0 (by decide)
  have h13 := buildable_step h2 h0 (by decide)
  have h14 := buildable_step h13 h0 (by decide)
  have h15 := buildable_step h14 h0 (by decide)
  have h16 := buildable_step h6 h15 (by decide)
  have h17 := buildable_step h16 h0 (by decide)
  have h18 := buildable_step h17 h0 (by decide)
  have h19 := buildable_step h12 h18 (by decide)
  have h20 := buildable_step h2 h2 (by decide)
  have h21 := buildable_step h20 h0 (by decide)
  have h22 := buildable_step h21 h0 (by decide)
  have h23 := buildable_step h22 h22 (by decide)
  have h24 := buildable_step h13 h1 (by decide)
  have h25 := buildable_step h24 h0 (by decide)
  have h26 := buildable_step h25 h9 (by decide)
  have h27 := buildable_step h26 h0 (by decide)
  have h28 := buildable_step h23 h27 (by decide)
  have h29 := buildable_step h28 h0 (by decide)
  have h30 := buildable_step h19 h29 (by decide)
  have h31 := buildable_step h27 h22 (by decide)
  have h32 := buildable_step h31 h18 (by decide)
  have h33 := buildable_step h7 h1 (by decide)
  have h34 := buildable_step h33 h0 (by decide)
  have h35 := buildable_step h27 h34 (by decide)
  have h36 := buildable_step h35 h0 (by decide)
  have h37 := buildable_step h32 h36 (by decide)
  have h38 := buildable_step h37 h0 (by decide)
  have h39 := buildable_step h30 h38 (by decide)
  have h40 := buildable_step h39 h38 (by decide)
  have h41 := buildable_step h40 h40 (by decide)
  have h42 := buildable_step h41 h41 (by decide)
  have h43 := buildable_step h42 h42 (by decide)
  exact buildable_nil_imp_upper h43

end KsSatFiveUpper

theorem BR.solution : Boundless.Problems.Curated.KsSatFive.Upper :=
  KsSatFiveUpper.upper_proof

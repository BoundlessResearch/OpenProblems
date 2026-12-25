import Boundless.Problems.Curated.UnambiguousAutomatonComplement
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace CS_H_NLP_0022_Upper

open Classical
open Boundless.Problems.Curated.UnambiguousAutomatonComplement

section CliqueCoclique

private def isClique {α : Type*} (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v

private def isIndep {α : Type*} (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ adj u v

private noncomputable def cliques {α : Type*} (adj : α → α → Prop) (V : Finset α) :
    Finset (Finset α) :=
  V.powerset.filter (isClique adj)

private noncomputable def indeps {α : Type*} (adj : α → α → Prop) (V : Finset α) :
    Finset (Finset α) :=
  V.powerset.filter (isIndep adj)

private lemma isClique_subset {α : Type*} {adj : α → α → Prop} {S T : Finset α}
    (h : S ⊆ T) (hT : isClique adj T) : isClique adj S :=
  fun u hu v hv huv => hT u (h hu) v (h hv) huv

private lemma isIndep_subset {α : Type*} {adj : α → α → Prop} {S T : Finset α}
    (h : S ⊆ T) (hT : isIndep adj T) : isIndep adj S :=
  fun u hu v hv huv => hT u (h hu) v (h hv) huv

private lemma card_cliques_le_pow {α : Type*} {adj : α → α → Prop} (V : Finset α) :
    (cliques adj V).card ≤ 2 ^ V.card := by
  calc
    (cliques adj V).card ≤ V.powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ V.card := Finset.card_powerset V

private lemma card_indeps_le_pow {α : Type*} {adj : α → α → Prop} (V : Finset α) :
    (indeps adj V).card ≤ 2 ^ V.card := by
  calc
    (indeps adj V).card ≤ V.powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ V.card := Finset.card_powerset V

private lemma card_cliques_split_le {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (V' N M : Finset α) (hun : N ∪ M = V') :
    (cliques adj V').card ≤ 2 ^ N.card * (cliques adj M).card := by
  have hcard : (cliques adj V').card ≤ (N.powerset ×ˢ cliques adj M).card := by
    refine Finset.card_le_card_of_injOn (fun X => (X ∩ N, X ∩ M)) ?_ ?_
    · intro X hX
      rw [Finset.mem_coe, cliques, Finset.mem_filter, Finset.mem_powerset] at hX
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, cliques, Finset.mem_filter,
        Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right,
        isClique_subset Finset.inter_subset_left hX.2⟩
    · intro X hX Y hY hEq
      rw [Finset.mem_coe, cliques, Finset.mem_filter, Finset.mem_powerset] at hX hY
      have h1 : X ∩ N = Y ∩ N := congrArg Prod.fst hEq
      have h2 : X ∩ M = Y ∩ M := congrArg Prod.snd hEq
      ext x
      have hxX : x ∈ X → x ∈ N ∨ x ∈ M := fun h => by
        have := hX.1 h; rw [← hun, Finset.mem_union] at this; exact this
      have hxY : x ∈ Y → x ∈ N ∨ x ∈ M := fun h => by
        have := hY.1 h; rw [← hun, Finset.mem_union] at this; exact this
      constructor
      · intro hx
        rcases hxX hx with hN | hM
        · have : x ∈ Y ∩ N := h1 ▸ Finset.mem_inter.mpr ⟨hx, hN⟩
          exact (Finset.mem_inter.mp this).1
        · have : x ∈ Y ∩ M := h2 ▸ Finset.mem_inter.mpr ⟨hx, hM⟩
          exact (Finset.mem_inter.mp this).1
      · intro hy
        rcases hxY hy with hN | hM
        · have : x ∈ X ∩ N := h1.symm ▸ Finset.mem_inter.mpr ⟨hy, hN⟩
          exact (Finset.mem_inter.mp this).1
        · have : x ∈ X ∩ M := h2.symm ▸ Finset.mem_inter.mpr ⟨hy, hM⟩
          exact (Finset.mem_inter.mp this).1
  simpa [Finset.card_product, Finset.card_powerset] using hcard

private lemma card_indeps_split_le {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (V' N M : Finset α) (hun : N ∪ M = V') :
    (indeps adj V').card ≤ 2 ^ M.card * (indeps adj N).card := by
  have hcard : (indeps adj V').card ≤ (M.powerset ×ˢ indeps adj N).card := by
    refine Finset.card_le_card_of_injOn (fun Y => (Y ∩ M, Y ∩ N)) ?_ ?_
    · intro Y hY
      rw [Finset.mem_coe, indeps, Finset.mem_filter, Finset.mem_powerset] at hY
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, indeps, Finset.mem_filter,
        Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right,
        isIndep_subset Finset.inter_subset_left hY.2⟩
    · intro X hX Y hY hEq
      rw [Finset.mem_coe, indeps, Finset.mem_filter, Finset.mem_powerset] at hX hY
      have h1 : X ∩ M = Y ∩ M := congrArg Prod.fst hEq
      have h2 : X ∩ N = Y ∩ N := congrArg Prod.snd hEq
      ext x
      have hxX : x ∈ X → x ∈ N ∨ x ∈ M := fun h => by
        have := hX.1 h; rw [← hun, Finset.mem_union] at this; exact this
      have hxY : x ∈ Y → x ∈ N ∨ x ∈ M := fun h => by
        have := hY.1 h; rw [← hun, Finset.mem_union] at this; exact this
      constructor
      · intro hx
        rcases hxX hx with hN | hM
        · have : x ∈ Y ∩ N := h2 ▸ Finset.mem_inter.mpr ⟨hx, hN⟩
          exact (Finset.mem_inter.mp this).1
        · have : x ∈ Y ∩ M := h1 ▸ Finset.mem_inter.mpr ⟨hx, hM⟩
          exact (Finset.mem_inter.mp this).1
      · intro hy
        rcases hxY hy with hN | hM
        · have : x ∈ X ∩ N := h2.symm ▸ Finset.mem_inter.mpr ⟨hy, hN⟩
          exact (Finset.mem_inter.mp this).1
        · have : x ∈ X ∩ M := h1.symm ▸ Finset.mem_inter.mpr ⟨hy, hM⟩
          exact (Finset.mem_inter.mp this).1
  simpa [Finset.card_product, Finset.card_powerset] using hcard

private lemma cliques_mul_indeps_le {α : Type*} [DecidableEq α] (adj : α → α → Prop)
    (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (m : ℕ) (V : Finset α), V.card = m →
      (cliques adj V).card * (indeps adj V).card ≤ (m + 1) * 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro V hV
      rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp only [Finset.card_empty] at hV
        subst hV
        have hc : (cliques adj (∅ : Finset α)).card ≤ 1 := by
          simpa using card_cliques_le_pow (adj := adj) (∅ : Finset α)
        have hi : (indeps adj (∅ : Finset α)).card ≤ 1 := by
          simpa using card_indeps_le_pow (adj := adj) (∅ : Finset α)
        nlinarith
      · let V' : Finset α := V.erase v
        have hV'card : V'.card = m - 1 := by
          rw [Finset.card_erase_of_mem hv, hV]
        have hm1 : 1 ≤ m := by
          rw [← hV]
          exact Finset.card_pos.mpr ⟨v, hv⟩
        let N : Finset α := V'.filter (fun u => adj v u)
        let M : Finset α := V'.filter (fun u => ¬ adj v u)
        have hdisj : Disjoint N M := by
          rw [Finset.disjoint_left]
          intro u huN huM
          exact (Finset.mem_filter.mp huM).2 (Finset.mem_filter.mp huN).2
        have hun : N ∪ M = V' := by
          ext u
          simp only [N, M, Finset.mem_union, Finset.mem_filter]
          tauto
        have hNMcard : N.card + M.card = m - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hun, hV'card]
        have hcl_part : (cliques adj V).card = (cliques adj V').card + (cliques adj N).card := by
          have hsplit : (cliques adj V).card =
              ((cliques adj V).filter (fun X => v ∉ X)).card +
              ((cliques adj V).filter (fun X => v ∈ X)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext X
              simp only [Finset.mem_union, Finset.mem_filter]
              tauto
            · rw [Finset.disjoint_left]
              intro X h1 h2
              exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [hsplit]
          congr 1
          · congr 1
            ext X
            simp only [cliques, Finset.mem_filter, Finset.mem_powerset, V']
            constructor
            · rintro ⟨⟨hXV, hcl⟩, hvX⟩
              exact ⟨Finset.subset_erase.mpr ⟨hXV, hvX⟩, hcl⟩
            · rintro ⟨hXV', hcl⟩
              have hsub := Finset.subset_erase.mp hXV'
              exact ⟨⟨hsub.1, hcl⟩, hsub.2⟩
          · refine Finset.card_bij (fun X _ => X.erase v) ?_ ?_ ?_
            · intro X hX
              simp only [cliques, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
              refine ⟨?_, isClique_subset (Finset.erase_subset v X) hX.1.2⟩
              intro u hu
              have huX : u ∈ X := Finset.mem_of_mem_erase hu
              have huv : u ≠ v := Finset.ne_of_mem_erase hu
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨huv, hX.1.1 huX⟩, hX.1.2 v hX.2 u huX huv.symm⟩
            · intro X hX Y hY hEq
              simp only [Finset.mem_filter] at hX hY
              rw [← Finset.insert_erase hX.2, ← Finset.insert_erase hY.2, hEq]
            · intro X hX
              simp only [cliques, Finset.mem_filter, Finset.mem_powerset] at hX
              have hvX : v ∉ X := fun h =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hX.1 h)).1).1 rfl
              refine ⟨insert v X, ?_, Finset.erase_insert hvX⟩
              simp only [cliques, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v X⟩
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | huX
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hX.1 huX)).1
              · intro u hu w hw huw
                rcases Finset.mem_insert.mp hu with rfl | huX <;>
                rcases Finset.mem_insert.mp hw with rfl | hwX
                · exact (huw rfl).elim
                · exact (Finset.mem_filter.mp (hX.1 hwX)).2
                · exact hsym w u (Finset.mem_filter.mp (hX.1 huX)).2
                · exact hX.2 u huX w hwX huw
        have hin_part : (indeps adj V).card = (indeps adj V').card + (indeps adj M).card := by
          have hsplit : (indeps adj V).card =
              ((indeps adj V).filter (fun X => v ∉ X)).card +
              ((indeps adj V).filter (fun X => v ∈ X)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext X
              simp only [Finset.mem_union, Finset.mem_filter]
              tauto
            · rw [Finset.disjoint_left]
              intro X h1 h2
              exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [hsplit]
          congr 1
          · congr 1
            ext X
            simp only [indeps, Finset.mem_filter, Finset.mem_powerset, V']
            constructor
            · rintro ⟨⟨hXV, hin⟩, hvX⟩
              exact ⟨Finset.subset_erase.mpr ⟨hXV, hvX⟩, hin⟩
            · rintro ⟨hXV', hin⟩
              have hsub := Finset.subset_erase.mp hXV'
              exact ⟨⟨hsub.1, hin⟩, hsub.2⟩
          · refine Finset.card_bij (fun X _ => X.erase v) ?_ ?_ ?_
            · intro X hX
              simp only [indeps, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
              refine ⟨?_, isIndep_subset (Finset.erase_subset v X) hX.1.2⟩
              intro u hu
              have huX : u ∈ X := Finset.mem_of_mem_erase hu
              have huv : u ≠ v := Finset.ne_of_mem_erase hu
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨huv, hX.1.1 huX⟩, hX.1.2 v hX.2 u huX huv.symm⟩
            · intro X hX Y hY hEq
              simp only [Finset.mem_filter] at hX hY
              rw [← Finset.insert_erase hX.2, ← Finset.insert_erase hY.2, hEq]
            · intro X hX
              simp only [indeps, Finset.mem_filter, Finset.mem_powerset] at hX
              have hvX : v ∉ X := fun h =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hX.1 h)).1).1 rfl
              refine ⟨insert v X, ?_, Finset.erase_insert hvX⟩
              simp only [indeps, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v X⟩
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | huX
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hX.1 huX)).1
              · intro u hu w hw huw
                rcases Finset.mem_insert.mp hu with rfl | huX <;>
                rcases Finset.mem_insert.mp hw with rfl | hwX
                · exact (huw rfl).elim
                · exact (Finset.mem_filter.mp (hX.1 hwX)).2
                · intro h; exact (Finset.mem_filter.mp (hX.1 huX)).2 (hsym u w h)
                · exact hX.2 u huX w hwX huw
        have h1 : (cliques adj V').card * (indeps adj V').card ≤ m * 2 ^ (m - 1) := by
          have := ih (m - 1) (by omega) V' hV'card
          have hm0 : m - 1 + 1 = m := by omega
          rwa [hm0] at this
        have h2 : (cliques adj V').card * (indeps adj M).card ≤ (M.card + 1) * 2 ^ (m - 1) := by
          have hsp := card_cliques_split_le (adj := adj) V' N M hun
          have hihM := ih M.card (by omega) M rfl
          calc
            (cliques adj V').card * (indeps adj M).card
                ≤ (2 ^ N.card * (cliques adj M).card) * (indeps adj M).card :=
                  Nat.mul_le_mul_right _ hsp
            _ = 2 ^ N.card * ((cliques adj M).card * (indeps adj M).card) := by ring
            _ ≤ 2 ^ N.card * ((M.card + 1) * 2 ^ M.card) := Nat.mul_le_mul_left _ hihM
            _ = (M.card + 1) * (2 ^ N.card * 2 ^ M.card) := by ring
            _ = (M.card + 1) * 2 ^ (m - 1) := by rw [← pow_add, hNMcard]
        have h3 : (cliques adj N).card * (indeps adj V').card ≤ (N.card + 1) * 2 ^ (m - 1) := by
          have hsp := card_indeps_split_le (adj := adj) V' N M hun
          have hihN := ih N.card (by omega) N rfl
          calc
            (cliques adj N).card * (indeps adj V').card
                ≤ (cliques adj N).card * (2 ^ M.card * (indeps adj N).card) :=
                  Nat.mul_le_mul_left _ hsp
            _ = 2 ^ M.card * ((cliques adj N).card * (indeps adj N).card) := by ring
            _ ≤ 2 ^ M.card * ((N.card + 1) * 2 ^ N.card) := Nat.mul_le_mul_left _ hihN
            _ = (N.card + 1) * (2 ^ N.card * 2 ^ M.card) := by ring
            _ = (N.card + 1) * 2 ^ (m - 1) := by rw [← pow_add, hNMcard]
        have h4 : (cliques adj N).card * (indeps adj M).card ≤ 2 ^ (m - 1) := by
          calc
            (cliques adj N).card * (indeps adj M).card
                ≤ 2 ^ N.card * 2 ^ M.card :=
                  Nat.mul_le_mul (card_cliques_le_pow N) (card_indeps_le_pow M)
            _ = 2 ^ (m - 1) := by rw [← pow_add, hNMcard]
        have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ k => simp [pow_succ, mul_comm]
        rw [hcl_part, hin_part, hpow]
        have hadd : m + (M.card + 1) + (N.card + 1) + 1 = 2 * (m + 1) := by omega
        calc
          ((cliques adj V').card + (cliques adj N).card) *
              ((indeps adj V').card + (indeps adj M).card)
              = (cliques adj V').card * (indeps adj V').card +
                (cliques adj V').card * (indeps adj M).card +
                (cliques adj N).card * (indeps adj V').card +
                (cliques adj N).card * (indeps adj M).card := by ring
          _ ≤ m * 2 ^ (m - 1) + (M.card + 1) * 2 ^ (m - 1) +
                (N.card + 1) * 2 ^ (m - 1) + 2 ^ (m - 1) := by omega
          _ = (m + (M.card + 1) + (N.card + 1) + 1) * 2 ^ (m - 1) := by ring
          _ = (m + 1) * (2 * 2 ^ (m - 1)) := by rw [hadd]; ring

end CliqueCoclique

section NFAComplement

private noncomputable def countPaths {k n : ℕ} (M : NFA (Fin k) (Fin n)) :
    Fin n → Fin n → List (Fin k) → ℕ
  | q, q', [] => if q = q' then 1 else 0
  | q, q', a :: w => ∑ r : Fin n, if r ∈ M.step q a then countPaths M r q' w else 0

private lemma countPaths_pos_iff {k n : ℕ} (M : NFA (Fin k) (Fin n)) :
    ∀ (w : List (Fin k)) (q q' : Fin n),
      0 < countPaths M q q' w ↔ q' ∈ M.evalFrom {q} w
  | [], q, q' => by
      simp only [countPaths, NFA.evalFrom_nil, Set.mem_singleton_iff]
      by_cases h : q = q'
      · subst h; simp
      · simp [h, Ne.symm h]
  | a :: w, q, q' => by
      simp only [countPaths, NFA.evalFrom_cons, NFA.stepSet_singleton]
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨r, _, hr⟩
        by_cases hstep : r ∈ M.step q a
        · simp only [hstep, ↓reduceIte] at hr
          have hmem := (countPaths_pos_iff M w r q').mp hr
          exact NFA.mem_evalFrom_iff_exists.mpr ⟨r, hstep, hmem⟩
        · simp [hstep] at hr
      · intro h
        rcases NFA.mem_evalFrom_iff_exists.mp h with ⟨r, hstep, hr⟩
        refine ⟨r, Finset.mem_univ r, ?_⟩
        simp only [hstep, ↓reduceIte]
        exact (countPaths_pos_iff M w r q').mpr hr

private lemma runs_pos_iff {k n : ℕ} (M : NFA (Fin k) (Fin n)) :
    ∀ (w : List (Fin k)) (q : Fin n),
      0 < runs M q w ↔ ∃ qf ∈ M.accept, qf ∈ M.evalFrom {q} w
  | [], q => by
      simp only [runs, NFA.evalFrom_nil, Set.mem_singleton_iff]
      by_cases h : q ∈ M.accept
      · simp [h]
      · simp only [h, ↓reduceIte, lt_self_iff_false, false_iff, not_exists, not_and]
        intro qf hqf heq; subst heq; exact h hqf
  | a :: w, q => by
      simp only [runs, NFA.evalFrom_cons, NFA.stepSet_singleton]
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨r, _, hr⟩
        by_cases hstep : r ∈ M.step q a
        · simp only [hstep, ↓reduceIte] at hr
          rcases (runs_pos_iff M w r).mp hr with ⟨qf, hqf, hreach⟩
          exact ⟨qf, hqf, NFA.mem_evalFrom_iff_exists.mpr ⟨r, hstep, hreach⟩⟩
        · simp [hstep] at hr
      · rintro ⟨qf, hqf, hreach⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hreach with ⟨r, hstep, hr⟩
        refine ⟨r, Finset.mem_univ r, ?_⟩
        simp only [hstep, ↓reduceIte]
        exact (runs_pos_iff M w r).mpr ⟨qf, hqf, hr⟩

private lemma runs_append {k n : ℕ} (M : NFA (Fin k) (Fin n)) :
    ∀ (w₁ w₂ : List (Fin k)) (q : Fin n),
      runs M q (w₁ ++ w₂) = ∑ q' : Fin n, countPaths M q q' w₁ * runs M q' w₂
  | [], w₂, q => by
      simp only [List.nil_append, countPaths]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ q)).elim
  | a :: w₁, w₂, q => by
      simp only [List.cons_append, runs, countPaths]
      calc
        ∑ r : Fin n, (if r ∈ M.step q a then runs M r (w₁ ++ w₂) else 0)
            = ∑ r : Fin n, (if r ∈ M.step q a then
                ∑ q' : Fin n, countPaths M r q' w₁ * runs M q' w₂ else 0) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> simp [runs_append M w₁ w₂ r]
        _ = ∑ r : Fin n, ∑ q' : Fin n,
              (if r ∈ M.step q a then countPaths M r q' w₁ else 0) * runs M q' w₂ := by
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs
              · rfl
              · simp
        _ = ∑ q' : Fin n, ∑ r : Fin n,
              (if r ∈ M.step q a then countPaths M r q' w₁ else 0) * runs M q' w₂ :=
              Finset.sum_comm
        _ = ∑ q' : Fin n,
              (∑ r : Fin n, if r ∈ M.step q a then countPaths M r q' w₁ else 0) *
                runs M q' w₂ := by
              refine Finset.sum_congr rfl fun q' _ => ?_
              rw [Finset.sum_mul]

private noncomputable def fwdSet {k n : ℕ} (M : NFA (Fin k) (Fin n)) (w : List (Fin k)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun q => q ∈ M.eval w)

private noncomputable def bwdSet {k n : ℕ} (M : NFA (Fin k) (Fin n)) (w : List (Fin k)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun q => 0 < runs M q w)

private lemma fwd_inter_bwd_card_le_one {k n : ℕ} (M : NFA (Fin k) (Fin n))
    (hU : Unambiguous M) (w₁ w₂ : List (Fin k)) :
    (fwdSet M w₁ ∩ bwdSet M w₂).card ≤ 1 := by
  have hsum_eq :
      (∑ q : Fin n, if q ∈ M.start then runs M q (w₁ ++ w₂) else 0) =
      ∑ q' : Fin n, (∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0) *
        runs M q' w₂ := by
    calc
      (∑ q : Fin n, if q ∈ M.start then runs M q (w₁ ++ w₂) else 0)
          = ∑ q : Fin n, ∑ q' : Fin n,
              (if q ∈ M.start then countPaths M q q' w₁ else 0) * runs M q' w₂ := by
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · exact runs_append M w₁ w₂ q
            · simp
      _ = ∑ q' : Fin n, ∑ q : Fin n,
            (if q ∈ M.start then countPaths M q q' w₁ else 0) * runs M q' w₂ :=
            Finset.sum_comm
      _ = ∑ q' : Fin n, (∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0) *
            runs M q' w₂ := by
            refine Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.sum_mul]
  have hle : (fwdSet M w₁ ∩ bwdSet M w₂).card ≤
      ∑ q' : Fin n, (∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0) *
        runs M q' w₂ := by
    calc
      (fwdSet M w₁ ∩ bwdSet M w₂).card
          = ∑ _q' ∈ fwdSet M w₁ ∩ bwdSet M w₂, 1 := by simp
      _ ≤ ∑ q' ∈ fwdSet M w₁ ∩ bwdSet M w₂,
            (∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0) *
              runs M q' w₂ := by
            refine Finset.sum_le_sum fun q' hq' => ?_
            rcases Finset.mem_inter.mp hq' with ⟨hf, hb⟩
            have hq_fwd : q' ∈ M.evalFrom M.start w₁ := (Finset.mem_filter.mp hf).2
            have hq_bwd : 0 < runs M q' w₂ := (Finset.mem_filter.mp hb).2
            rcases NFA.mem_evalFrom_iff_exists.mp hq_fwd with ⟨q0, hq0, hreach⟩
            have hcp : 0 < countPaths M q0 q' w₁ := (countPaths_pos_iff M w₁ q0 q').mpr hreach
            have hsum_pos : 1 ≤ ∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0 := by
              have hle0 : (if q0 ∈ M.start then countPaths M q0 q' w₁ else 0) ≤
                  ∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0 :=
                Finset.single_le_sum (f := fun q => if q ∈ M.start then countPaths M q q' w₁ else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ q0)
              simp only [hq0, ↓reduceIte] at hle0
              omega
            exact Nat.mul_le_mul hsum_pos (Nat.succ_le_of_lt hq_bwd)
      _ ≤ ∑ q' : Fin n,
            (∑ q : Fin n, if q ∈ M.start then countPaths M q q' w₁ else 0) *
              runs M q' w₂ :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [← hsum_eq] at hle
  exact hle.trans (hU (w₁ ++ w₂))

private noncomputable def reindexNFA {α σ τ : Type*} (e : σ ≃ τ) (N : NFA α σ) : NFA α τ where
  step t a := e '' (N.step (e.symm t) a)
  start := e '' N.start
  accept := e '' N.accept

private lemma reindexNFA_evalFrom {α σ τ : Type*} (e : σ ≃ τ) (N : NFA α σ) :
    ∀ (w : List α) (S : Set σ),
      (reindexNFA e N).evalFrom (e '' S) w = e '' (N.evalFrom S w)
  | [], S => by simp [NFA.evalFrom_nil]
  | a :: w, S => by
      simp only [NFA.evalFrom_cons]
      have hstep : (reindexNFA e N).stepSet (e '' S) a = e '' (N.stepSet S a) := by
        ext t
        simp only [NFA.mem_stepSet, reindexNFA, Set.mem_image]
        constructor
        · rintro ⟨s', ⟨s, hs, rfl⟩, r, hr, rfl⟩
          rw [e.symm_apply_apply] at hr
          exact ⟨r, ⟨s, hs, hr⟩, rfl⟩
        · rintro ⟨r, ⟨s, hs, hr⟩, rfl⟩
          exact ⟨e s, ⟨s, hs, rfl⟩, r, by simpa using hr, rfl⟩
      rw [hstep, reindexNFA_evalFrom e N w (N.stepSet S a)]

private lemma reindexNFA_accepts {α σ τ : Type*} (e : σ ≃ τ) (N : NFA α σ) :
    (reindexNFA e N).accepts = N.accepts := by
  ext w
  rw [NFA.mem_accepts, NFA.mem_accepts]
  change (∃ t ∈ e '' N.accept, t ∈ (reindexNFA e N).evalFrom (e '' N.start) w) ↔
    (∃ s ∈ N.accept, s ∈ N.evalFrom N.start w)
  rw [reindexNFA_evalFrom]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, ⟨s', hs', heq⟩⟩
    exact ⟨s, hs, (e.injective heq) ▸ hs'⟩
  · rintro ⟨s, hs, hreach⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, ⟨s, hreach, rfl⟩⟩

private lemma evalFrom_append_singleton {α σ : Type*} (N : NFA α σ)
    (S : Set σ) (w : List α) (a : α) :
    N.evalFrom S (w ++ [a]) = N.stepSet (N.evalFrom S w) a := by
  induction w generalizing S with
  | nil => simp [NFA.evalFrom_nil, NFA.evalFrom_cons]
  | cons b w ih =>
      simp only [List.cons_append, NFA.evalFrom_cons]
      exact ih (N.stepSet S b)

private noncomputable def stepFinset {k n : ℕ} (M : NFA (Fin k) (Fin n))
    (S : Finset (Fin n)) (a : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun q' => q' ∈ M.stepSet (S : Set (Fin n)) a)

private lemma fwdSet_append_singleton {k n : ℕ} (M : NFA (Fin k) (Fin n))
    (w : List (Fin k)) (a : Fin k) :
    fwdSet M (w ++ [a]) = stepFinset M (fwdSet M w) a := by
  have hcoe : (fwdSet M w : Set (Fin n)) = M.evalFrom M.start w := by
    ext q
    rw [Finset.mem_coe, fwdSet, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, NFA.eval]
  ext q'
  rw [fwdSet, stepFinset, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, NFA.eval]
  rw [evalFrom_append_singleton, hcoe]

private noncomputable def preFinset {k n : ℕ} (M : NFA (Fin k) (Fin n))
    (a : Fin k) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => ∃ q' ∈ S, q' ∈ M.step q a)

private lemma bwdSet_cons {k n : ℕ} (M : NFA (Fin k) (Fin n))
    (a : Fin k) (w : List (Fin k)) :
    bwdSet M (a :: w) = preFinset M a (bwdSet M w) := by
  ext q
  unfold bwdSet preFinset
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change 0 < (∑ q' : Fin n, if q' ∈ M.step q a then runs M q' w else 0) ↔
    ∃ q' ∈ Finset.univ.filter (fun q => 0 < runs M q w), q' ∈ M.step q a
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨q', _, hq'⟩
    by_cases hstep : q' ∈ M.step q a
    · simp only [hstep, ↓reduceIte] at hq'
      exact ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'⟩, hstep⟩
    · simp [hstep] at hq'
  · rintro ⟨q', hq', hstep⟩
    have hpos : 0 < runs M q' w := (Finset.mem_filter.mp hq').2
    refine ⟨q', Finset.mem_univ q', ?_⟩
    simp [hstep, hpos]

private lemma ufa_complement_upper : Upper := by
  intro k n M hU
  let FSet : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => ∃ w : List (Fin k), fwdSet M w = S)
  let BSet : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => ∃ w : List (Fin k), bwdSet M w = S)
  let adj : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ∃ S ∈ FSet, u ∈ S ∧ v ∈ S
  have hsym : ∀ u v, adj u v → adj v u := fun u v ⟨hne, S, hS, hu, hv⟩ =>
    ⟨hne.symm, S, hS, hv, hu⟩
  have hF_sub : FSet ⊆ cliques adj Finset.univ := by
    intro S hS
    simp only [cliques, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ S, fun u hu v hv huv => ⟨huv, S, hS, hu, hv⟩⟩
  have hB_sub : BSet ⊆ indeps adj Finset.univ := by
    intro T hT
    simp only [indeps, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ T, fun u hu v hv huv hadj => ?_⟩
    rcases hadj with ⟨_, S, hS, huS, hvS⟩
    rcases (Finset.mem_filter.mp hS).2 with ⟨w₁, rfl⟩
    rcases (Finset.mem_filter.mp hT).2 with ⟨w₂, rfl⟩
    have hcard_ge : 2 ≤ (fwdSet M w₁ ∩ bwdSet M w₂).card := by
      have hpair : ({u, v} : Finset (Fin n)) ⊆ fwdSet M w₁ ∩ bwdSet M w₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨huS, hu⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨hvS, hv⟩
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair huv] at h2
      exact h2
    have hcard_le := fwd_inter_bwd_card_le_one M hU w₁ w₂
    omega
  have hprod_le : FSet.card * BSet.card ≤ (n + 1) * 2 ^ n := by
    calc
      FSet.card * BSet.card
          ≤ (cliques adj Finset.univ).card * (indeps adj Finset.univ).card :=
            Nat.mul_le_mul (Finset.card_le_card hF_sub) (Finset.card_le_card hB_sub)
      _ ≤ (n + 1) * 2 ^ n :=
            cliques_mul_indeps_le adj hsym n Finset.univ (by simp)
  let bound : ℕ := (n + 1) * 2 ^ (n / 2 + 1)
  have hbound_sq : (n + 1) * 2 ^ n ≤ bound * bound := by
    have h1 : n ≤ 2 * (n / 2 + 1) := by omega
    have h2 : 2 ^ n ≤ 2 ^ (n / 2 + 1) * 2 ^ (n / 2 + 1) := by
      rw [← pow_add]
      have h3 : n / 2 + 1 + (n / 2 + 1) = 2 * (n / 2 + 1) := by ring
      rw [h3]
      exact Nat.pow_le_pow_right (by omega) h1
    have h4 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self (n + 1)
    calc
      (n + 1) * 2 ^ n ≤ ((n + 1) * (n + 1)) * (2 ^ (n / 2 + 1) * 2 ^ (n / 2 + 1)) :=
        Nat.mul_le_mul h4 h2
      _ = bound * bound := by simp only [bound]; ring
  have hmin : FSet.card ≤ bound ∨ BSet.card ≤ bound := by
    by_contra h
    push Not at h
    have hgt : bound * bound < FSet.card * BSet.card :=
      Nat.mul_lt_mul_of_lt_of_lt h.1 h.2
    omega
  rcases hmin with hFle | hBle
  · -- Forward complement automaton on FSet
    let σ := { S : Finset (Fin n) // S ∈ FSet }
    have hmem_fwd : ∀ w : List (Fin k), fwdSet M w ∈ FSet := fun w =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩
    let Nf : NFA (Fin k) σ := {
      step := fun s a => { t : σ | t.1 = stepFinset M s.1 a }
      start := { ⟨fwdSet M [], hmem_fwd []⟩ }
      accept := { s : σ | ∀ q ∈ s.1, q ∉ M.accept }
    }
    have heval_Nf : ∀ w : List (Fin k),
        Nf.evalFrom Nf.start w = { ⟨fwdSet M w, hmem_fwd w⟩ } := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp [NFA.evalFrom_nil, Nf]
      | append_singleton w a ih =>
          rw [evalFrom_append_singleton, ih]
          ext t
          simp only [NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left, Nf]
          rw [Subtype.ext_iff]
          change t.1 = stepFinset M (fwdSet M w) a ↔ t.1 = fwdSet M (w ++ [a])
          rw [fwdSet_append_singleton]
    have hacc_Nf : Nf.accepts = (M.accepts)ᶜ := by
      ext w
      change w ∈ Nf.accepts ↔ ¬ (w ∈ M.accepts)
      rw [NFA.mem_accepts, NFA.mem_accepts, heval_Nf]
      simp only [Set.mem_singleton_iff, exists_eq_right]
      change (∀ q ∈ fwdSet M w, q ∉ M.accept) ↔ ¬ ∃ q ∈ M.accept, q ∈ M.evalFrom M.start w
      constructor
      · intro h hall
        rcases hall with ⟨q, hqacc, hqreach⟩
        exact h q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqreach⟩) hqacc
      · intro h q hq hqacc
        exact h ⟨q, hqacc, (Finset.mem_filter.mp hq).2⟩
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    have hcard_eq : Fintype.card σ = FSet.card := Fintype.card_coe FSet
    refine ⟨Fintype.card σ, by omega, reindexNFA e Nf, ?_⟩
    rw [reindexNFA_accepts, hacc_Nf]
  · -- Backward complement automaton on BSet
    let σ := { S : Finset (Fin n) // S ∈ BSet }
    have hmem_bwd : ∀ w : List (Fin k), bwdSet M w ∈ BSet := fun w =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, rfl⟩⟩
    let Nb : NFA (Fin k) σ := {
      step := fun s a => { t : σ | s.1 = preFinset M a t.1 }
      start := { s : σ | ∀ q ∈ s.1, q ∉ M.start }
      accept := { ⟨bwdSet M [], hmem_bwd []⟩ }
    }
    have hreach_Nb : ∀ (w : List (Fin k)) (s : σ),
        (∃ t ∈ Nb.accept, t ∈ Nb.evalFrom {s} w) ↔ s.1 = bwdSet M w := by
      intro w
      induction w with
      | nil =>
          intro s
          simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Nb]
          constructor
          · rintro ⟨t, rfl, hts⟩
            exact (congrArg Subtype.val hts).symm
          · intro hs
            refine ⟨⟨bwdSet M [], hmem_bwd []⟩, rfl, ?_⟩
            exact Subtype.ext hs.symm
      | cons a w ih =>
          intro s
          simp only [NFA.evalFrom_cons, NFA.stepSet_singleton]
          constructor
          · rintro ⟨t, htacc, ht⟩
            rcases NFA.mem_evalFrom_iff_exists.mp ht with ⟨r, hstep, hr⟩
            have hr_eq : r.1 = bwdSet M w := (ih r).mp ⟨t, htacc, hr⟩
            have hs_eq : s.1 = preFinset M a r.1 := hstep
            rw [hs_eq, hr_eq, ← bwdSet_cons]
          · intro hs
            let r : σ := ⟨bwdSet M w, hmem_bwd w⟩
            rcases (ih r).mpr rfl with ⟨t, htacc, hrt⟩
            refine ⟨t, htacc, NFA.mem_evalFrom_iff_exists.mpr ⟨r, ?_, hrt⟩⟩
            change s.1 = preFinset M a r.1
            rw [hs, bwdSet_cons]
    have hacc_Nb : Nb.accepts = (M.accepts)ᶜ := by
      ext w
      change w ∈ Nb.accepts ↔ ¬ (w ∈ M.accepts)
      rw [NFA.mem_accepts, NFA.mem_accepts]
      constructor
      · rintro ⟨t, htacc, hreach⟩ ⟨qf, hqfacc, hqfreach⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hreach with ⟨s, hsstart, hsreach⟩
        have hs_eq : s.1 = bwdSet M w := (hreach_Nb w s).mp ⟨t, htacc, hsreach⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hqfreach with ⟨q0, hq0start, hq0reach⟩
        have hq0_bwd : q0 ∈ bwdSet M w := by
          simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (runs_pos_iff M w q0).mpr ⟨qf, hqfacc, hq0reach⟩
        rw [← hs_eq] at hq0_bwd
        exact hsstart q0 hq0_bwd hq0start
      · intro hnot
        let s : σ := ⟨bwdSet M w, hmem_bwd w⟩
        have hsstart : s ∈ Nb.start := by
          intro q hq hqstart
          have hqpos : 0 < runs M q w := (Finset.mem_filter.mp hq).2
          rcases (runs_pos_iff M w q).mp hqpos with ⟨qf, hqfacc, hqreach⟩
          exact hnot ⟨qf, hqfacc, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hqstart, hqreach⟩⟩
        rcases (hreach_Nb w s).mpr rfl with ⟨t, htacc, hsreach⟩
        exact ⟨t, htacc, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hsstart, hsreach⟩⟩
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    have hcard_eq : Fintype.card σ = BSet.card := Fintype.card_coe BSet
    refine ⟨Fintype.card σ, by omega, reindexNFA e Nb, ?_⟩
    rw [reindexNFA_accepts, hacc_Nb]

end NFAComplement

end CS_H_NLP_0022_Upper

theorem BR.solution : Boundless.Problems.Curated.UnambiguousAutomatonComplement.Upper :=
  CS_H_NLP_0022_Upper.ufa_complement_upper

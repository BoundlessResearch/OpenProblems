import Boundless.Problems.Curated.GallaiRamseyCompleteGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

open Boundless.Problems.Curated.GallaiRamseyCompleteGraphs

private def SymCol {α β : Type} (V : Finset α) (c : α → α → β) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, c u v = c v u

private def HasClique {α β : Type} (V : Finset α) (c : α → α → β) (col : β) (r : ℕ) : Prop :=
  ∃ S : Finset α, S ⊆ V ∧ S.card = r ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = col

private def NoRainbow {α β : Type} (V : Finset α) (c : α → α → β) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → y ≠ z → x ≠ z →
    c x y = c y z ∨ c y z = c x z ∨ c x y = c x z

private lemma hasClique_mono {α β : Type} {U V : Finset α} {c : α → α → β} {col : β} {r : ℕ}
    (hsub : U ⊆ V) (h : HasClique U c col r) : HasClique V c col r := by
  rcases h with ⟨S, hSU, hcard, hcol⟩
  exact ⟨S, Finset.Subset.trans hSU hsub, hcard, hcol⟩

private lemma hasClique_two_iff {α β : Type} {V : Finset α} {c : α → α → β} {col : β}
    (hsym : SymCol V c) :
    HasClique V c col 2 ↔ ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ c u v = col := by
  classical
  constructor
  · rintro ⟨S, hSV, hcard, hcol⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨u, hSV (by simp), v, hSV (by simp), huv, hcol u (by simp) v (by simp) huv⟩
  · rintro ⟨u, hu, v, hv, huv, hc⟩
    refine ⟨{u, v}, ?_, Finset.card_pair huv, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx, hy]; exact hc
      · rw [hx, hy, hsym v hv u hu]; exact hc
      · exact absurd (hx.trans hy.symm) hxy

private lemma hasClique_insert {α β : Type} [DecidableEq α] {V S : Finset α} {c : α → α → β}
    {col : β} {r : ℕ} {u : α} (hsym : SymCol V c) (huV : u ∈ V) (hSV : S ⊆ V)
    (huS : u ∉ S) (hcard : S.card = r) (hcolS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = col)
    (hu_all : ∀ x ∈ S, c u x = col) : HasClique V c col (r + 1) := by
  refine ⟨insert u S, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact huV
    · exact hSV hxS
  · rw [Finset.card_insert_of_notMem huS, hcard]
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx | hxS <;>
      rcases Finset.mem_insert.mp hy with hy | hyS
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx]; exact hu_all y hyS
    · rw [hy, hsym x (hSV hxS) u huV]; exact hu_all x hxS
    · exact hcolS x hxS y hyS hxy

private lemma hasClique_three {α β : Type} [DecidableEq α] {V : Finset α} {c : α → α → β}
    {col : β} (hsym : SymCol V c) {a b d : α} (ha : a ∈ V) (hb : b ∈ V) (hd : d ∈ V)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (hc1 : c a b = col) (hc2 : c b d = col) (hc3 : c a d = col) : HasClique V c col 3 := by
  refine ⟨{a, b, d}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]; exact hc1
    · rw [hx, hy]; exact hc3
    · rw [hx, hy, hsym b hb a ha]; exact hc1
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]; exact hc2
    · rw [hx, hy, hsym d hd a ha]; exact hc3
    · rw [hx, hy, hsym d hd b hb]; exact hc2
    · exact absurd (hx.trans hy.symm) hxy

private lemma hasClique_four {α β : Type} [DecidableEq α] {V : Finset α} {c : α → α → β}
    {col : β} (hsym : SymCol V c) {a b d e : α}
    (ha : a ∈ V) (hb : b ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (h1 : c a b = col) (h2 : c a d = col) (h3 : c a e = col)
    (h4 : c b d = col) (h5 : c b e = col) (h6 : c d e = col) : HasClique V c col 4 := by
  refine ⟨{a, b, d, e}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbd, hbe]), Finset.card_pair hde]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]; exact h1
    · rw [hx, hy]; exact h2
    · rw [hx, hy]; exact h3
    · rw [hx, hy, hsym b hb a ha]; exact h1
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]; exact h4
    · rw [hx, hy]; exact h5
    · rw [hx, hy, hsym d hd a ha]; exact h2
    · rw [hx, hy, hsym d hd b hb]; exact h4
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, hy]; exact h6
    · rw [hx, hy, hsym e he a ha]; exact h3
    · rw [hx, hy, hsym e he b hb]; exact h5
    · rw [hx, hy, hsym e he d hd]; exact h6
    · exact absurd (hx.trans hy.symm) hxy

private lemma hasClique_union {α β : Type} [DecidableEq α] {V A B : Finset α} {c : α → α → β}
    {col : β} {p q : ℕ} (hsym : SymCol V c) (hAV : A ⊆ V) (hBV : B ⊆ V) (hdisj : Disjoint A B)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, c u v = col)
    (hA : HasClique A c col p) (hB : HasClique B c col q) :
    HasClique V c col (p + q) := by
  rcases hA with ⟨SA, hSA, hcA, hcolA⟩
  rcases hB with ⟨SB, hSB, hcB, hcolB⟩
  have hdisjS : Disjoint SA SB := Disjoint.mono hSA hSB hdisj
  refine ⟨SA ∪ SB, Finset.union_subset (hSA.trans hAV) (hSB.trans hBV), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjS, hcA, hcB]
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxA | hxB <;>
      rcases Finset.mem_union.mp hy with hyA | hyB
    · exact hcolA x hxA y hyA hxy
    · exact hAB x (hSA hxA) y (hSB hyB)
    · rw [hsym x (hBV (hSB hxB)) y (hAV (hSA hyA))]
      exact hAB y (hSA hyA) x (hSB hxB)
    · exact hcolB x hxB y hyB hxy

private lemma even_sym_edge_count {α : Type} [DecidableEq α] (V : Finset α) (R : α → α → Prop)
    [DecidableRel R] (hsym : ∀ u ∈ V, ∀ v ∈ V, R u v → R v u) :
    ∃ k : ℕ, (∑ u ∈ V, (V.filter fun v => u ≠ v ∧ R u v).card) = 2 * k := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    have hsymS : ∀ u ∈ S, ∀ v ∈ S, R u v → R v u :=
      fun u hu v hv => hsym u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    obtain ⟨k, hk⟩ := ih hsymS
    let d := (S.filter fun v => R a v).card
    refine ⟨k + d, ?_⟩
    rw [Finset.sum_insert ha]
    have ha_card : ((insert a S).filter fun v => a ≠ v ∧ R a v).card =
        (S.filter fun v => R a v).card := by
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hvS, hne, hR⟩
        · exact absurd rfl hne
        · exact ⟨hvS, hR⟩
      · rintro ⟨hvS, hR⟩
        exact ⟨Or.inr hvS, fun h => ha (h ▸ hvS), hR⟩
    have hS_sum : (∑ u ∈ S, ((insert a S).filter fun v => u ≠ v ∧ R u v).card) =
        (∑ u ∈ S, (S.filter fun v => u ≠ v ∧ R u v).card) + d := by
      have hterm : ∀ u ∈ S, ((insert a S).filter fun v => u ≠ v ∧ R u v).card =
          (S.filter fun v => u ≠ v ∧ R u v).card + (if R a u then 1 else 0) := by
        intro u hu
        have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hRiff : R u a ↔ R a u :=
          ⟨hsym u (Finset.mem_insert_of_mem hu) a (Finset.mem_insert_self a S),
           hsym a (Finset.mem_insert_self a S) u (Finset.mem_insert_of_mem hu)⟩
        by_cases hRa : R a u
        · have hRu : R u a := hRiff.mpr hRa
          have heq : ((insert a S).filter fun v => u ≠ v ∧ R u v) =
              insert a (S.filter fun v => u ≠ v ∧ R u v) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvS, hne, hR⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hvS, hne, hR⟩
            · rintro (rfl | ⟨hvS, hne, hR⟩)
              · exact ⟨Or.inl rfl, hua, hRu⟩
              · exact ⟨Or.inr hvS, hne, hR⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [ha])]
          simp only [hRa, ↓reduceIte]
        · have hRu : ¬ R u a := fun h => hRa (hRiff.mp h)
          have heq : ((insert a S).filter fun v => u ≠ v ∧ R u v) =
              (S.filter fun v => u ≠ v ∧ R u v) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hvS, _, hR⟩
              · exact absurd hR hRu
              · exact ⟨hvS, ‹_›, hR⟩
            · rintro ⟨hvS, hne, hR⟩
              exact ⟨Or.inr hvS, hne, hR⟩
          rw [heq]
          simp only [hRa, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      simp only [d, Finset.card_filter]
    rw [ha_card, hS_sum, hk]
    dsimp only [d]
    omega

private lemma ramsey_two_r {α β : Type} {V : Finset α} {c : α → α → β} {c₁ c₂ : β} {r : ℕ}
    (hsym : SymCol V c) (h2c : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → c u v = c₁ ∨ c u v = c₂)
    (h1 : ¬ HasClique V c c₁ 2) (h2 : ¬ HasClique V c c₂ r) : V.card < r := by
  by_contra hge
  push Not at hge
  obtain ⟨S, hSV, hcard⟩ := Finset.exists_subset_card_eq hge
  apply h2
  refine ⟨S, hSV, hcard, fun u hu v hv huv => ?_⟩
  rcases h2c u (hSV hu) v (hSV hv) huv with h | h
  · exact absurd ((hasClique_two_iff hsym).mpr ⟨u, hSV hu, v, hSV hv, huv, h⟩) h1
  · exact h

private lemma ramsey_three_three {α β : Type} [DecidableEq α] [DecidableEq β]
    {V : Finset α} {c : α → α → β} {c₁ c₂ : β}
    (hsym : SymCol V c) (h2c : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → c u v = c₁ ∨ c u v = c₂)
    (h1 : ¬ HasClique V c c₁ 3) (h2 : ¬ HasClique V c c₂ 3) : V.card ≤ 5 := by
  by_cases hne : V.Nonempty
  · obtain ⟨v, hv⟩ := hne
    let N1 := (V.erase v).filter fun u => c v u = c₁
    let N2 := (V.erase v).filter fun u => c v u ≠ c₁
    have hN1_sub : N1 ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset v V)
    have hN2_sub : N2 ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset v V)
    have hN1_no2 : ¬ HasClique N1 c c₁ 2 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
      exact h1 (hasClique_insert hsym hv (hSN.trans hN1_sub) hvS hcard hcol
        fun x hx => (Finset.mem_filter.mp (hSN hx)).2)
    have hN2_no2 : ¬ HasClique N2 c c₂ 2 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
      refine h2 (hasClique_insert hsym hv (hSN.trans hN2_sub) hvS hcard hcol fun x hx => ?_)
      have hxN := Finset.mem_filter.mp (hSN hx)
      have hxv : v ≠ x := (Finset.mem_erase.mp hxN.1).1.symm
      rcases h2c v hv x (hN2_sub (hSN hx)) hxv with hc1 | hc2
      · exact absurd hc1 hxN.2
      · exact hc2
    have hN1_lt : N1.card < 3 :=
      ramsey_two_r (fun x hx y hy => hsym x (hN1_sub hx) y (hN1_sub hy))
        (fun x hx y hy => h2c x (hN1_sub hx) y (hN1_sub hy)) hN1_no2
        (fun h => h2 (hasClique_mono hN1_sub h))
    have hN2_lt : N2.card < 3 :=
      ramsey_two_r (fun x hx y hy => hsym x (hN2_sub hx) y (hN2_sub hy))
        (fun x hx y hy huv => (h2c x (hN2_sub hx) y (hN2_sub hy) huv).symm) hN2_no2
        (fun h => h1 (hasClique_mono hN2_sub h))
    have hpart : (V.erase v).card = N1.card + N2.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun u => c v u = c₁)]
    have herase : (V.erase v).card + 1 = V.card := Finset.card_erase_add_one hv
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

private lemma ramsey_three_four {α β : Type} [DecidableEq α] [DecidableEq β]
    {V : Finset α} {c : α → α → β} {c₁ c₂ : β}
    (hsym : SymCol V c) (h2c : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → c u v = c₁ ∨ c u v = c₂)
    (h1 : ¬ HasClique V c c₁ 3) (h2 : ¬ HasClique V c c₂ 4) : V.card ≤ 8 := by
  by_contra hgt
  push Not at hgt
  have hdeg : ∀ v ∈ V, (V.filter fun u => v ≠ u ∧ c v u = c₁).card ≤ 3 ∧
      (V.filter fun u => v ≠ u ∧ c v u ≠ c₁).card ≤ 5 := by
    intro v hv
    let N1 := V.filter fun u => v ≠ u ∧ c v u = c₁
    let N2 := V.filter fun u => v ≠ u ∧ c v u ≠ c₁
    have hN1_sub : N1 ⊆ V := Finset.filter_subset _ _
    have hN2_sub : N2 ⊆ V := Finset.filter_subset _ _
    have hN1_no2 : ¬ HasClique N1 c c₁ 2 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_filter.mp (hSN h)).2.1 rfl
      exact h1 (hasClique_insert hsym hv (hSN.trans hN1_sub) hvS hcard hcol
        fun x hx => (Finset.mem_filter.mp (hSN hx)).2.2)
    have hN2_no3 : ¬ HasClique N2 c c₂ 3 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_filter.mp (hSN h)).2.1 rfl
      refine h2 (hasClique_insert hsym hv (hSN.trans hN2_sub) hvS hcard hcol fun x hx => ?_)
      have hxN := Finset.mem_filter.mp (hSN hx)
      rcases h2c v hv x (hN2_sub (hSN hx)) hxN.2.1 with hc1 | hc2
      · exact absurd hc1 hxN.2.2
      · exact hc2
    have hN1_lt : N1.card < 4 :=
      ramsey_two_r (fun x hx y hy => hsym x (hN1_sub hx) y (hN1_sub hy))
        (fun x hx y hy => h2c x (hN1_sub hx) y (hN1_sub hy)) hN1_no2
        (fun h => h2 (hasClique_mono hN1_sub h))
    have hN2_le : N2.card ≤ 5 :=
      ramsey_three_three (fun x hx y hy => hsym x (hN2_sub hx) y (hN2_sub hy))
        (fun x hx y hy => h2c x (hN2_sub hx) y (hN2_sub hy))
        (fun h => h1 (hasClique_mono hN2_sub h)) hN2_no3
    exact ⟨Nat.lt_succ_iff.mp hN1_lt, hN2_le⟩
  have hsum_deg : ∀ v ∈ V, (V.filter fun u => v ≠ u ∧ c v u = c₁).card +
      (V.filter fun u => v ≠ u ∧ c v u ≠ c₁).card + 1 = V.card := by
    intro v hv
    have h1eq : (V.filter fun u => v ≠ u ∧ c v u = c₁) =
        (V.erase v).filter fun u => c v u = c₁ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hu, hne, hc⟩ => ⟨⟨hne.symm, hu⟩, hc⟩,
        fun ⟨⟨hne, hu⟩, hc⟩ => ⟨hu, hne.symm, hc⟩⟩
    have h2eq : (V.filter fun u => v ≠ u ∧ c v u ≠ c₁) =
        (V.erase v).filter fun u => c v u ≠ c₁ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hu, hne, hc⟩ => ⟨⟨hne.symm, hu⟩, hc⟩,
        fun ⟨⟨hne, hu⟩, hc⟩ => ⟨hu, hne.symm, hc⟩⟩
    rw [h1eq, h2eq, Finset.card_filter_add_card_filter_not (fun u => c v u = c₁),
      Finset.card_erase_add_one hv]
  have hcard9 : V.card = 9 := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    have hd := hdeg v hv
    have hs := hsum_deg v hv
    omega
  have hall3 : ∀ v ∈ V, (V.filter fun u => v ≠ u ∧ c v u = c₁).card = 3 := by
    intro v hv
    have hd := hdeg v hv
    have hs := hsum_deg v hv
    omega
  obtain ⟨k, hk⟩ := even_sym_edge_count V (fun u v => c u v = c₁)
    (fun u hu v hv h => by rw [hsym v hv u hu]; exact h)
  have h27 : (∑ u ∈ V, (V.filter fun v => u ≠ v ∧ c u v = c₁).card) = 27 := by
    rw [Finset.sum_congr rfl hall3, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard9]; rfl
  omega

private lemma ramsey_four_four {α β : Type} [DecidableEq α] [DecidableEq β]
    {V : Finset α} {c : α → α → β} {c₁ c₂ : β}
    (hsym : SymCol V c) (h2c : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → c u v = c₁ ∨ c u v = c₂)
    (h1 : ¬ HasClique V c c₁ 4) (h2 : ¬ HasClique V c c₂ 4) : V.card ≤ 17 := by
  by_cases hne : V.Nonempty
  · obtain ⟨v, hv⟩ := hne
    let N1 := (V.erase v).filter fun u => c v u = c₁
    let N2 := (V.erase v).filter fun u => c v u ≠ c₁
    have hN1_sub : N1 ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset v V)
    have hN2_sub : N2 ⊆ V := (Finset.filter_subset _ _).trans (Finset.erase_subset v V)
    have hN1_no3 : ¬ HasClique N1 c c₁ 3 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
      exact h1 (hasClique_insert hsym hv (hSN.trans hN1_sub) hvS hcard hcol
        fun x hx => (Finset.mem_filter.mp (hSN hx)).2)
    have hN2_no3 : ¬ HasClique N2 c c₂ 3 := by
      rintro ⟨S, hSN, hcard, hcol⟩
      have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
      refine h2 (hasClique_insert hsym hv (hSN.trans hN2_sub) hvS hcard hcol fun x hx => ?_)
      have hxN := Finset.mem_filter.mp (hSN hx)
      have hxv : v ≠ x := (Finset.mem_erase.mp hxN.1).1.symm
      rcases h2c v hv x (hN2_sub (hSN hx)) hxv with hc1 | hc2
      · exact absurd hc1 hxN.2
      · exact hc2
    have hN1_le : N1.card ≤ 8 :=
      ramsey_three_four (fun x hx y hy => hsym x (hN1_sub hx) y (hN1_sub hy))
        (fun x hx y hy => h2c x (hN1_sub hx) y (hN1_sub hy)) hN1_no3
        (fun h => h2 (hasClique_mono hN1_sub h))
    have hN2_le : N2.card ≤ 8 :=
      ramsey_three_four (fun x hx y hy => hsym x (hN2_sub hx) y (hN2_sub hy))
        (fun x hx y hy huv => (h2c x (hN2_sub hx) y (hN2_sub hy) huv).symm) hN2_no3
        (fun h => h1 (hasClique_mono hN2_sub h))
    have hpart : (V.erase v).card = N1.card + N2.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun u => c v u = c₁)]
    have herase : (V.erase v).card + 1 = V.card := Finset.card_erase_add_one hv
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

private def c5Col (i j : Fin 5) : Bool :=
  decide ((i.val + 5 - j.val) % 5 = 1 ∨ (i.val + 5 - j.val) % 5 = 4)

private lemma c5Col_sym : IsColouring c5Col := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma c5Col_no_k3 : ¬ HasMonoClique c5Col 3 := by
  rintro ⟨S, hcard, col, hcol⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : c5Col a b = col := hcol a (by simp) b (by simp) hab
  have h2 : c5Col b c = col := hcol b (by simp) c (by simp) hbc
  have h3 : c5Col a c = col := hcol a (by simp) c (by simp) hac
  have hall : ∀ x y z : Fin 5, x ≠ y → y ≠ z → x ≠ z →
      ¬ (c5Col x y = c5Col y z ∧ c5Col y z = c5Col x z) := by decide
  exact hall a b c hab hbc hac ⟨h1.trans h2.symm, h2.trans h3.symm⟩

private lemma ramsey_three : ramsey 3 = 6 := by
  have h6 : 6 ∈ {m : ℕ | ∀ c : Fin m → Fin m → Bool, IsColouring c → HasMonoClique c 3} := by
    intro c hc
    by_contra hno
    have hnoT : ¬ HasClique (Finset.univ : Finset (Fin 6)) c true 3 := by
      rintro ⟨S, _, hcard, hS⟩; exact hno ⟨S, hcard, true, hS⟩
    have hnoF : ¬ HasClique (Finset.univ : Finset (Fin 6)) c false 3 := by
      rintro ⟨S, _, hcard, hS⟩; exact hno ⟨S, hcard, false, hS⟩
    have hle := ramsey_three_three (fun u _ v _ => hc u v)
      (fun u _ v _ _ => by cases c u v <;> simp) hnoT hnoF
    simp at hle
  have hne : {m : ℕ | ∀ c : Fin m → Fin m → Bool, IsColouring c → HasMonoClique c 3}.Nonempty :=
    ⟨6, h6⟩
  apply le_antisymm (Nat.sInf_le h6)
  refine le_csInf hne fun m hm => ?_
  by_contra hlt
  push Not at hlt
  let c' : Fin m → Fin m → Bool := fun i j => c5Col ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc' : IsColouring c' := fun i j => c5Col_sym _ _
  obtain ⟨S, hcard, col, hS⟩ := hm c' hc'
  let f : Fin m ↪ Fin 5 := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
  refine c5Col_no_k3 ⟨S.map f, by rw [Finset.card_map, hcard], col, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hS a ha b hb (fun h => hxy (congrArg f h))

private def paleyQR (x : ℕ) : Bool :=
  match x % 17 with
  | 1 | 2 | 4 | 8 | 9 | 13 | 15 | 16 => true
  | _ => false

private def paley17 (i j : Fin 17) : Bool :=
  paleyQR ((i.val + 17 - j.val) % 17)

private lemma paley17_sym : IsColouring paley17 := by
  intro i j
  have h1 : ∀ d : Fin 17, paleyQR d.val = paleyQR ((17 - d.val) % 17) := by decide
  have hd : ((j.val + 17 - i.val) % 17) = (17 - ((i.val + 17 - j.val) % 17)) % 17 := by omega
  unfold paley17
  rw [hd]
  exact h1 ⟨(i.val + 17 - j.val) % 17, Nat.mod_lt _ (by omega)⟩

private lemma paley_mul3_flip : ∀ d : Fin 17, d.val ≠ 0 →
    paleyQR ((3 * d.val) % 17) = !paleyQR d.val := by decide

private lemma paley_exists_inv : ∀ a : Fin 17, paleyQR a.val = true →
    ∃ inv : Fin 17, (inv.val * a.val) % 17 = 1 ∧
      ∀ d : Fin 17, paleyQR ((inv.val * d.val) % 17) = paleyQR d.val := by decide

private lemma paley_common_nbhd : ∀ x : Fin 17, paleyQR x.val = true →
    paleyQR ((x.val + 16) % 17) = true → x.val = 2 ∨ x.val = 9 ∨ x.val = 16 := by decide

private lemma paley_no_nbhd_edge : ∀ x y : Fin 17,
    (x.val = 2 ∨ x.val = 9 ∨ x.val = 16) → (y.val = 2 ∨ y.val = 9 ∨ y.val = 16) →
    x ≠ y → paleyQR ((x.val + 17 - y.val) % 17) = false := by decide

private lemma paley17_no_k4 : ¬ HasMonoClique paley17 4 := by
  rintro ⟨S, hcard, col, hS⟩
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx0]; omega : 0 < (S.erase x0).card)
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx1, Finset.card_erase_of_mem hx0]; omega :
    0 < ((S.erase x0).erase x1).card)
  obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx2, Finset.card_erase_of_mem hx1, Finset.card_erase_of_mem hx0]
    omega : 0 < (((S.erase x0).erase x1).erase x2).card)
  have hx1S : x1 ∈ S := (Finset.mem_erase.mp hx1).2
  have hx2S : x2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2).2).2
  have hx3S : x3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).2).2
  have h10 : x1 ≠ x0 := (Finset.mem_erase.mp hx1).1
  have h21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2).1
  have h20 : x2 ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2).2).1
  have h32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3).1
  have h31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).1
  have h30 : x3 ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3).2).2).1
  have hdiff_mod : ∀ a b : Fin 17, a ≠ b →
      ((a.val + 17 - x0.val) % 17 + 17 - (b.val + 17 - x0.val) % 17) % 17 =
        (a.val + 17 - b.val) % 17 := by
    intro a b _; omega
  let sh : Fin 17 → Fin 17 := fun a => ⟨(a.val + 17 - x0.val) % 17, Nat.mod_lt _ (by omega)⟩
  have hsh_inj : ∀ a b : Fin 17, sh a = sh b → a = b := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp [sh] at hv
    exact Fin.ext (by omega)
  have hsh_pair : ∀ a b : Fin 17, a ∈ S → b ∈ S → a ≠ b →
      paleyQR (((sh a).val + 17 - (sh b).val) % 17) = col := by
    intro a b ha hb hab
    dsimp [sh]
    rw [hdiff_mod a b hab]
    exact hS a ha b hb hab
  have htrue_case : ∀ y1 y2 y3 : Fin 17,
      y1.val ≠ 0 → y2.val ≠ 0 → y3.val ≠ 0 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      paleyQR y1.val = true → paleyQR y2.val = true → paleyQR y3.val = true →
      paleyQR ((y2.val + 17 - y1.val) % 17) = true →
      paleyQR ((y3.val + 17 - y1.val) % 17) = true →
      paleyQR ((y2.val + 17 - y3.val) % 17) = true → False := by
    intro y1 y2 y3 hy1 hy2 hy3 h12 h13 h23 hq1 hq2 hq3 h21q h31q h23q
    obtain ⟨inv, hinv1, hinv_qr⟩ := paley_exists_inv y1 hq1
    let w2 : Fin 17 := ⟨(inv.val * y2.val) % 17, Nat.mod_lt _ (by omega)⟩
    let w3 : Fin 17 := ⟨(inv.val * y3.val) % 17, Nat.mod_lt _ (by omega)⟩
    have hw2_q : paleyQR w2.val = true := by rw [← hq2]; exact hinv_qr y2
    have hw3_q : paleyQR w3.val = true := by rw [← hq3]; exact hinv_qr y3
    have hmul_sub : ∀ a b : Fin 17,
        (inv.val * ((a.val + 17 - b.val) % 17)) % 17 =
          ((inv.val * a.val) % 17 + 17 - (inv.val * b.val) % 17) % 17 := by
      intro a b
      have h1 : (inv.val * ((a.val + 17 - b.val) % 17)) % 17 =
          (inv.val * (a.val + 17 - b.val)) % 17 := Nat.mul_mod_mod _ _ _
      rw [h1]
      have hinv_lt := inv.isLt
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have heq : (inv.val * (a.val + 17 - b.val) + inv.val * b.val) % 17 =
          (inv.val * a.val) % 17 := by
        have : inv.val * (a.val + 17 - b.val) + inv.val * b.val =
            inv.val * a.val + inv.val * 17 := by
          zify [show b.val ≤ a.val + 17 by omega]; ring
        rw [this, Nat.add_mul_mod_self_right]
      have h2 : (((inv.val * a.val) % 17 + 17 - (inv.val * b.val) % 17) +
          (inv.val * b.val) % 17) % 17 = (inv.val * a.val) % 17 := by omega
      have h3 : (inv.val * (a.val + 17 - b.val) % 17 + (inv.val * b.val) % 17) % 17 =
          (inv.val * a.val) % 17 := by
        rw [← Nat.add_mod, heq]
      omega
    have hw2_1 : paleyQR ((w2.val + 16) % 17) = true := by
      have hm : (w2.val + 16) % 17 =
          (inv.val * ((y2.val + 17 - y1.val) % 17)) % 17 := by
        rw [hmul_sub y2 y1, hinv1]; dsimp [w2]
      rw [hm]
      have := hinv_qr ⟨(y2.val + 17 - y1.val) % 17, Nat.mod_lt _ (by omega)⟩
      simpa [h21q] using this
    have hw3_1 : paleyQR ((w3.val + 16) % 17) = true := by
      have hm : (w3.val + 16) % 17 =
          (inv.val * ((y3.val + 17 - y1.val) % 17)) % 17 := by
        rw [hmul_sub y3 y1, hinv1]; dsimp [w3]
      rw [hm]
      have := hinv_qr ⟨(y3.val + 17 - y1.val) % 17, Nat.mod_lt _ (by omega)⟩
      simpa [h31q] using this
    have hw23_q : paleyQR ((w2.val + 17 - w3.val) % 17) = true := by
      have hm : (w2.val + 17 - w3.val) % 17 =
          (inv.val * ((y2.val + 17 - y3.val) % 17)) % 17 := by
        rw [hmul_sub y2 y3]
      rw [hm]
      have := hinv_qr ⟨(y2.val + 17 - y3.val) % 17, Nat.mod_lt _ (by omega)⟩
      simpa [h23q] using this
    have hw23_ne : w2 ≠ w3 := by
      intro heq
      have h0 : (w2.val + 17 - w3.val) % 17 = 0 := by rw [heq]; omega
      rw [h0] at hw23_q
      simp [paleyQR] at hw23_q
    have hnb2 := paley_common_nbhd w2 hw2_q hw2_1
    have hnb3 := paley_common_nbhd w3 hw3_q hw3_1
    have hf := paley_no_nbhd_edge w2 w3 hnb2 hnb3 hw23_ne
    rw [hw23_q] at hf
    cases hf
  have hsh0 : (sh x0).val = 0 := by dsimp [sh]; omega
  have hy10 : (sh x1).val ≠ 0 := fun h => h10 (hsh_inj x1 x0 (Fin.ext (h.trans hsh0.symm)))
  have hy20 : (sh x2).val ≠ 0 := fun h => h20 (hsh_inj x2 x0 (Fin.ext (h.trans hsh0.symm)))
  have hy30 : (sh x3).val ≠ 0 := fun h => h30 (hsh_inj x3 x0 (Fin.ext (h.trans hsh0.symm)))
  have h12 : sh x1 ≠ sh x2 := fun h => h21 (hsh_inj x1 x2 h).symm
  have h13 : sh x1 ≠ sh x3 := fun h => h31 (hsh_inj x1 x3 h).symm
  have h23 : sh x2 ≠ sh x3 := fun h => h32 (hsh_inj x2 x3 h).symm
  have hq0 : ∀ a ∈ S, a ≠ x0 → paleyQR (sh a).val = col := by
    intro a ha hax0
    have h := hsh_pair a x0 ha hx0 hax0
    rw [hsh0] at h
    have hm : ((sh a).val + 17 - 0) % 17 = (sh a).val := by have := (sh a).isLt; omega
    rwa [hm] at h
  cases col with
  | true =>
    exact htrue_case (sh x1) (sh x2) (sh x3) hy10 hy20 hy30 h12 h13 h23
      (hq0 x1 hx1S h10) (hq0 x2 hx2S h20) (hq0 x3 hx3S h30)
      (hsh_pair x2 x1 hx2S hx1S h21) (hsh_pair x3 x1 hx3S hx1S h31)
      (hsh_pair x2 x3 hx2S hx3S h32.symm)
  | false =>
    let sc : Fin 17 → Fin 17 := fun a => ⟨(3 * a.val) % 17, Nat.mod_lt _ (by omega)⟩
    have hsc_sub : ∀ a b : Fin 17,
        ((sc a).val + 17 - (sc b).val) % 17 = (3 * ((a.val + 17 - b.val) % 17)) % 17 := by
      intro a b
      have ha := a.isLt; have hb := b.isLt
      dsimp [sc]
      omega
    have hsc_nz : ∀ a : Fin 17, a.val ≠ 0 → (sc a).val ≠ 0 := by
      intro a ha; dsimp [sc]; have := a.isLt; omega
    have hsc_inj : ∀ a b : Fin 17, sc a = sc b → a = b := by
      intro a b h
      have hv := congrArg Fin.val h; dsimp [sc] at hv
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (by omega)
    have hflip : ∀ a : Fin 17, a.val ≠ 0 → paleyQR a.val = false →
        paleyQR (sc a).val = true := by
      intro a ha hfa
      dsimp [sc]
      rw [paley_mul3_flip a ha, hfa]
      rfl
    have hflip2 : ∀ a b : Fin 17, a ≠ b → paleyQR ((a.val + 17 - b.val) % 17) = false →
        paleyQR (((sc a).val + 17 - (sc b).val) % 17) = true := by
      intro a b hab hfab
      rw [hsc_sub a b]
      let d : Fin 17 := ⟨(a.val + 17 - b.val) % 17, Nat.mod_lt _ (by omega)⟩
      have hd0 : d.val ≠ 0 := by
        dsimp [d]; have ha := a.isLt; have hb := b.isLt
        intro h; exact hab (Fin.ext (by omega))
      have := paley_mul3_flip d hd0
      dsimp [d] at this
      rw [this, hfab]
      rfl
    exact htrue_case (sc (sh x1)) (sc (sh x2)) (sc (sh x3))
      (hsc_nz _ hy10) (hsc_nz _ hy20) (hsc_nz _ hy30)
      (fun h => h12 (hsc_inj _ _ h)) (fun h => h13 (hsc_inj _ _ h))
      (fun h => h23 (hsc_inj _ _ h))
      (hflip _ hy10 (hq0 x1 hx1S h10)) (hflip _ hy20 (hq0 x2 hx2S h20))
      (hflip _ hy30 (hq0 x3 hx3S h30))
      (hflip2 _ _ h12.symm (hsh_pair x2 x1 hx2S hx1S h21))
      (hflip2 _ _ h13.symm (hsh_pair x3 x1 hx3S hx1S h31))
      (hflip2 _ _ h23 (hsh_pair x2 x3 hx2S hx3S h32.symm))

private lemma ramsey_four : ramsey 4 = 18 := by
  have h18 : 18 ∈ {m : ℕ | ∀ c : Fin m → Fin m → Bool, IsColouring c → HasMonoClique c 4} := by
    intro c hc
    by_contra hno
    have hnoT : ¬ HasClique (Finset.univ : Finset (Fin 18)) c true 4 := by
      rintro ⟨S, _, hcard, hS⟩; exact hno ⟨S, hcard, true, hS⟩
    have hnoF : ¬ HasClique (Finset.univ : Finset (Fin 18)) c false 4 := by
      rintro ⟨S, _, hcard, hS⟩; exact hno ⟨S, hcard, false, hS⟩
    have hle := ramsey_four_four (fun u _ v _ => hc u v)
      (fun u _ v _ _ => by cases c u v <;> simp) hnoT hnoF
    simp at hle
  have hne : {m : ℕ | ∀ c : Fin m → Fin m → Bool, IsColouring c → HasMonoClique c 4}.Nonempty :=
    ⟨18, h18⟩
  apply le_antisymm (Nat.sInf_le h18)
  refine le_csInf hne fun m hm => ?_
  by_contra hlt
  push Not at hlt
  let c' : Fin m → Fin m → Bool := fun i j => paley17 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hc' : IsColouring c' := fun i j => paley17_sym _ _
  obtain ⟨S, hcard, col, hS⟩ := hm c' hc'
  let f : Fin m ↪ Fin 17 := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
  refine paley17_no_k4 ⟨S.map f, by rw [Finset.card_map, hcard], col, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hS a ha b hb (fun h => hxy (congrArg f h))

private def GallaiPart {α β : Type} [DecidableEq α] (V : Finset α) (c : α → α → β)
    (P : Finset (Finset α)) : Prop :=
  2 ≤ P.card ∧
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  P.biUnion id = V ∧
  ∃ c₁ c₂ : β, ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∃ col, (col = c₁ ∨ col = c₂) ∧ ∀ u ∈ A, ∀ v ∈ B, c u v = col

private lemma components_of_two_colors {α β : Type} [DecidableEq α] [DecidableEq β]
    {V : Finset α} {c : α → α → β} (hsym : SymCol V c) (hnr : NoRainbow V c)
    (hV2 : 2 ≤ V.card) {x : α} (hxV : x ∈ V) (d e : β)
    (hx_col : ∀ v ∈ V.erase x, c x v = d ∨ c x v = e) :
    ∃ P : Finset (Finset α), GallaiPart V c P := by
  classical
  let Step : α → α → Prop := fun u v => u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ c u v ≠ d ∧ c u v ≠ e
  let Reach : α → α → Prop := Relation.ReflTransGen Step
  have hStep_sym : ∀ u v, Step u v → Step v u := by
    rintro u v ⟨hu, hv, hne, hd, he⟩
    refine ⟨hv, hu, hne.symm, ?_, ?_⟩
    · rw [hsym v hv u hu]; exact hd
    · rw [hsym v hv u hu]; exact he
  have hReach_sym : ∀ u v, Reach u v → Reach v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hStep_sym _ _ hstep) ih
  let comp : α → Finset α := fun u => V.filter fun v => Reach u v
  let P : Finset (Finset α) := V.image comp
  have hmem_self : ∀ u ∈ V, u ∈ comp u :=
    fun u hu => Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
  have hcomp_eq : ∀ u ∈ V, ∀ v ∈ V, Reach u v → comp u = comp v := by
    intro u _ v _ huv
    ext w
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (hReach_sym u v huv) huw⟩,
      fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩
  have hcomp_x : comp x = {x} := by
    ext v
    simp only [comp, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hrx⟩
      cases hrx with
      | refl => rfl
      | tail hpre hstep =>
        rcases hstep with ⟨ha, hb, hab, hcd, hce⟩
        have hstep0 : ∃ w, Step x w := by
          rcases Relation.ReflTransGen.cases_head hpre with rfl | ⟨w, h0, _⟩
          · exact ⟨v, ha, hb, hab, hcd, hce⟩
          · exact ⟨w, h0⟩
        rcases hstep0 with ⟨w, _, hwV, hxw, hwd, hwe⟩
        rcases hx_col w (Finset.mem_erase.mpr ⟨hxw.symm, hwV⟩) with h | h
        · exact absurd h hwd
        · exact absurd h hwe
    · rintro rfl
      exact ⟨hxV, Relation.ReflTransGen.refl⟩
  have hcardP : 2 ≤ P.card := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxV]; omega :
      0 < (V.erase x).card)
    have hyV : y ∈ V := (Finset.mem_erase.mp hy).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hne_c : comp x ≠ comp y := by
      intro h
      have : y ∈ comp x := h ▸ hmem_self y hyV
      rw [hcomp_x, Finset.mem_singleton] at this
      exact hyx this
    have hsub : ({comp x, comp y} : Finset (Finset α)) ⊆ P := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.mem_image_of_mem comp hxV
      · exact Finset.mem_image_of_mem comp hyV
    calc 2 = ({comp x, comp y} : Finset (Finset α)).card := (Finset.card_pair hne_c).symm
      _ ≤ P.card := Finset.card_le_card hsub
  have hnonempty : ∀ A ∈ P, A.Nonempty := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
    exact ⟨u, hmem_self u hu⟩
  have hdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
    refine Finset.disjoint_left.mpr fun w hwA hwB => ?_
    have huw : Reach u w := (Finset.mem_filter.mp hwA).2
    have hvw : Reach v w := (Finset.mem_filter.mp hwB).2
    exact hAB (hcomp_eq u hu v hv (Relation.ReflTransGen.trans huw (hReach_sym v w hvw)))
  have hbiu : P.biUnion id = V := by
    ext u
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A, hA, huA⟩
      rcases Finset.mem_image.mp hA with ⟨v, _, rfl⟩
      exact (Finset.mem_filter.mp huA).1
    · intro huV
      exact ⟨comp u, Finset.mem_image_of_mem comp huV, hmem_self u huV⟩
  have hnot_reach_col : ∀ u ∈ V, ∀ v ∈ V, ¬ Reach u v → c u v = d ∨ c u v = e := by
    intro u hu v hv hnr_uv
    by_contra h
    push Not at h
    have huv : u ≠ v := fun heq => hnr_uv (heq ▸ Relation.ReflTransGen.refl)
    exact hnr_uv (Relation.ReflTransGen.single ⟨hu, hv, huv, h.1, h.2⟩)
  have hstep_same : ∀ u ∈ V, ∀ w w', ¬ Reach u w → Step w w' → c u w = c u w' := by
    intro u hu w w' hnr_uw ⟨hw, hw', hww', hwd, hwe⟩
    have hnr_uw' : ¬ Reach u w' := fun h =>
      hnr_uw (Relation.ReflTransGen.trans h (Relation.ReflTransGen.single (hStep_sym w w'
        ⟨hw, hw', hww', hwd, hwe⟩)))
    have huw : u ≠ w := fun h => hnr_uw (h ▸ Relation.ReflTransGen.refl)
    have huw' : u ≠ w' := fun h => hnr_uw' (h ▸ Relation.ReflTransGen.refl)
    have h1 := hnot_reach_col u hu w hw hnr_uw
    have h2 := hnot_reach_col u hu w' hw' hnr_uw'
    rcases hnr u hu w hw w' hw' huw hww' huw' with h | h | h
    · rcases h1 with h1 | h1 <;> rw [h1] at h
      · exact absurd h.symm hwd
      · exact absurd h.symm hwe
    · rcases h2 with h2 | h2 <;> rw [h2] at h
      · exact absurd h hwd
      · exact absurd h hwe
    · exact h
  have hreach_same : ∀ u ∈ V, ∀ v ∈ V, ∀ v', ¬ Reach u v → Reach v v' → c u v = c u v' := by
    intro u hu v hv v' hnr_uv hr
    induction hr with
    | refl => rfl
    | @tail w w' hvw hstep ih =>
      have hnr_uw : ¬ Reach u w := fun h =>
        hnr_uv (Relation.ReflTransGen.trans h (hReach_sym v w hvw))
      exact ih.trans (hstep_same u hu w w' hnr_uw hstep)
  refine ⟨P, hcardP, hnonempty, hdisj, hbiu, d, e, ?_⟩
  intro A hA B hB hAB
  rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
  have hnr_uv : ¬ Reach u v := fun h => hAB (hcomp_eq u hu v hv h)
  refine ⟨c u v, hnot_reach_col u hu v hv hnr_uv, fun a ha b hb => ?_⟩
  have haV : a ∈ V := (Finset.mem_filter.mp ha).1
  have hbV : b ∈ V := (Finset.mem_filter.mp hb).1
  have hua : Reach u a := (Finset.mem_filter.mp ha).2
  have hvb : Reach v b := (Finset.mem_filter.mp hb).2
  have hnr_va : ¬ Reach v a := fun h =>
    hnr_uv (Relation.ReflTransGen.trans hua (hReach_sym v a h))
  have hnr_av : ¬ Reach a v := fun h => hnr_va (hReach_sym a v h)
  have h1 : c u v = c a v := by
    rw [hsym u hu v hv, hsym a haV v hv]
    exact hreach_same v hv u hu a (fun h => hnr_uv (hReach_sym v u h)) hua
  have h2 : c a v = c a b := hreach_same a haV v hv b hnr_av hvb
  exact (h1.trans h2).symm

private lemma gallai_partition {α β : Type} [DecidableEq α] [DecidableEq β] :
    ∀ n : ℕ, 2 ≤ n → ∀ V : Finset α, V.card = n → ∀ c : α → α → β,
      SymCol V c → NoRainbow V c → ∃ P : Finset (Finset α), GallaiPart V c P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V hcard c hsym hnr
    obtain ⟨x, hxV⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    let V' := V.erase x
    have hV'sub : V' ⊆ V := Finset.erase_subset x V
    have hV'card : V'.card = n - 1 := by
      dsimp only [V']
      have := Finset.card_erase_add_one hxV; omega
    by_cases hn2 : n = 2
    · obtain ⟨y, hyV'⟩ := Finset.card_pos.mp (by rw [hV'card]; omega : 0 < V'.card)
      have hyV : y ∈ V := hV'sub hyV'
      have hyx : y ≠ x := (Finset.mem_erase.mp hyV').1
      have hVeq : V = {x, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hyx.symm]; omega)).symm
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      refine ⟨{{x}, {y}}, ?_, ?_, ?_, ?_, c x y, c x y, ?_⟩
      · have hne_s : ({x} : Finset α) ≠ {y} := by
          intro h
          have : x ∈ ({y} : Finset α) := h ▸ Finset.mem_singleton_self x
          exact hyx.symm (Finset.mem_singleton.mp this)
        rw [Finset.card_pair hne_s]
      · intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl <;> simp
      · intro A hA B hB hAB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hAB
        · exact Finset.disjoint_singleton.mpr hyx.symm
        · exact Finset.disjoint_singleton.mpr hyx
        · exact absurd rfl hAB
      · rw [hVeq]; ext z; simp
      · intro A hA B hB hAB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        refine ⟨c x y, Or.inl rfl, fun u hu v hv => ?_⟩
        rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact absurd (hA.trans hB.symm) hAB
        · rw [hA, Finset.mem_singleton] at hu; rw [hB, Finset.mem_singleton] at hv
          rw [hu, hv]
        · rw [hA, Finset.mem_singleton] at hu; rw [hB, Finset.mem_singleton] at hv
          rw [hu, hv]; exact hsym y hyV x hxV
        · exact absurd (hA.trans hB.symm) hAB
    · have hsym' : SymCol V' c := fun u hu v hv => hsym u (hV'sub hu) v (hV'sub hv)
      have hnr' : NoRainbow V' c :=
        fun u hu v hv w hw => hnr u (hV'sub hu) v (hV'sub hv) w (hV'sub hw)
      obtain ⟨P', hP'2, hP'ne, hP'disj, hP'biu, c₁, c₂, hP'col⟩ :=
        ih (n - 1) (by omega) (by omega) V' hV'card c hsym' hnr'
      have hsubV : ∀ A ∈ P', A ⊆ V' := fun A hA => by
        rw [← hP'biu]; exact Finset.subset_biUnion_of_mem id hA
      by_cases hcase1 : ∀ v ∈ V', c x v = c₁ ∨ c x v = c₂
      · exact components_of_two_colors hsym hnr (by omega) hxV c₁ c₂ hcase1
      · push Not at hcase1
        obtain ⟨u₀, hu₀, huc1, huc2⟩ := hcase1
        let d := c x u₀
        have hd1 : d ≠ c₁ := huc1
        have hd2 : d ≠ c₂ := huc2
        let U := P'.filter fun A => ∃ w ∈ A, c x w = d
        have hU_sub : U ⊆ P' := Finset.filter_subset _ _
        have hU_ne : U.Nonempty := by
          have hu₀_biu : u₀ ∈ P'.biUnion id := hP'biu.symm ▸ hu₀
          rcases Finset.mem_biUnion.mp hu₀_biu with ⟨A₀, hA₀, hu₀A₀⟩
          exact ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, u₀, hu₀A₀, rfl⟩⟩
        by_cases hU_all : U = P'
        · by_cases hall_d : ∀ v ∈ V', c x v = d
          · exact components_of_two_colors hsym hnr (by omega) hxV d d
              (fun v hv => Or.inl (hall_d v hv))
          · push Not at hall_d
            obtain ⟨w₀, hw₀V', hxw₀_ne⟩ := hall_d
            let e := c x w₀
            have hed : e ≠ d := hxw₀_ne
            rcases Finset.mem_biUnion.mp (hP'biu.symm ▸ hw₀V') with ⟨Aw, hAw, hw₀Aw⟩
            have hAw_col : ∀ B ∈ P', B ≠ Aw → ∀ u ∈ Aw, ∀ v ∈ B, c u v = e := by
              intro B hB hBAw
              have hBU : B ∈ U := hU_all.symm ▸ hB
              obtain ⟨b, hbB, hxb⟩ := (Finset.mem_filter.mp hBU).2
              obtain ⟨col, hcol12, hcol⟩ := hP'col Aw hAw B hB hBAw.symm
              have hcol_e : col = e := by
                have hwV : w₀ ∈ V := hV'sub hw₀V'
                have hbV : b ∈ V := hV'sub (hsubV B hB hbB)
                have hxw : x ≠ w₀ := (Finset.mem_erase.mp hw₀V').1.symm
                have hxb_ne : x ≠ b := (Finset.mem_erase.mp (hsubV B hB hbB)).1.symm
                have hwb : w₀ ≠ b := fun h =>
                  Finset.disjoint_left.mp (hP'disj Aw hAw B hB hBAw.symm) hw₀Aw (h ▸ hbB)
                have hwb_col : c w₀ b = col := hcol w₀ hw₀Aw b hbB
                rcases hnr x hxV w₀ hwV b hbV hxw hwb hxb_ne with h | h | h
                · rw [hwb_col] at h; exact h.symm
                · rw [hwb_col, hxb] at h
                  rcases hcol12 with hc | hc
                  · exact absurd (h.symm.trans hc) hd1
                  · exact absurd (h.symm.trans hc) hd2
                · rw [hxb] at h; exact absurd h hed
              rw [hcol_e] at hcol
              exact hcol
            have htwo : ∀ v ∈ V', c x v = d ∨ c x v = e := by
              intro v hvV'
              rcases Finset.mem_biUnion.mp (hP'biu.symm ▸ hvV') with ⟨Bv, hBv, hvBv⟩
              by_cases hBAw : Bv = Aw
              · subst hBAw
                obtain ⟨B', hB'P', hB'ne⟩ : ∃ B' ∈ P', B' ≠ Bv := by
                  have hlt : 0 < (P'.erase Bv).card := by
                    rw [Finset.card_erase_of_mem hBv]; omega
                  obtain ⟨B', hB'⟩ := Finset.card_pos.mp hlt
                  exact ⟨B', (Finset.mem_erase.mp hB').2, (Finset.mem_erase.mp hB').1⟩
                obtain ⟨b, hbB', hxb⟩ := (Finset.mem_filter.mp (hU_all.symm ▸ hB'P')).2
                have hvb_e : c v b = e := hAw_col B' hB'P' hB'ne v hvBv b hbB'
                have hvV : v ∈ V := hV'sub hvV'
                have hbV : b ∈ V := hV'sub (hsubV B' hB'P' hbB')
                have hxv : x ≠ v := (Finset.mem_erase.mp hvV').1.symm
                have hxb_ne : x ≠ b := (Finset.mem_erase.mp (hsubV B' hB'P' hbB')).1.symm
                have hvb_ne : v ≠ b := fun h =>
                  Finset.disjoint_left.mp (hP'disj Bv hBv B' hB'P' hB'ne.symm) hvBv (h ▸ hbB')
                rcases hnr x hxV v hvV b hbV hxv hvb_ne hxb_ne with h | h | h
                · rw [hvb_e] at h; exact Or.inr h
                · rw [hvb_e, hxb] at h; exact absurd h hed
                · rw [hxb] at h; exact Or.inl h
              · obtain ⟨a, haAw, hxa⟩ := (Finset.mem_filter.mp (hU_all.symm ▸ hAw)).2
                have hav_e : c a v = e := hAw_col Bv hBv hBAw a haAw v hvBv
                have haV : a ∈ V := hV'sub (hsubV Aw hAw haAw)
                have hvV : v ∈ V := hV'sub hvV'
                have hxa_ne : x ≠ a := (Finset.mem_erase.mp (hsubV Aw hAw haAw)).1.symm
                have hxv_ne : x ≠ v := (Finset.mem_erase.mp hvV').1.symm
                have hav_ne : a ≠ v := fun h =>
                  Finset.disjoint_left.mp (hP'disj Aw hAw Bv hBv (Ne.symm hBAw)) haAw (h ▸ hvBv)
                rcases hnr x hxV a haV v hvV hxa_ne hav_ne hxv_ne with h | h | h
                · rw [hxa, hav_e] at h; exact absurd h.symm hed
                · rw [hav_e] at h; exact Or.inr h.symm
                · rw [hxa] at h; exact Or.inl h.symm
            exact components_of_two_colors hsym hnr (by omega) hxV d e htwo
        · let R := P' \ U
          have hR_ne : R.Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            exact hU_all (Finset.Subset.antisymm hU_sub hem)
          let M : Finset α := insert x (U.biUnion id)
          have hx_not_R : ∀ B ∈ R, x ∉ B := fun B hB hxB =>
            (Finset.mem_erase.mp (hsubV B (Finset.mem_sdiff.mp hB).1 hxB)).1 rfl
          have hM_not_R : M ∉ R := fun hMR => hx_not_R M hMR (Finset.mem_insert_self x _)
          let P : Finset (Finset α) := insert M R
          have hP2 : 2 ≤ P.card := by
            rw [Finset.card_insert_of_notMem hM_not_R]
            have := Finset.card_pos.mpr hR_ne
            omega
          have hPne : ∀ A ∈ P, A.Nonempty := by
            intro A hA
            rcases Finset.mem_insert.mp hA with rfl | hAR
            · exact ⟨x, Finset.mem_insert_self x _⟩
            · exact hP'ne A (Finset.mem_sdiff.mp hAR).1
          have hPdisj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
            intro A hA B hB hAB
            have hMR_disj : ∀ C ∈ R, Disjoint M C := by
              intro C hC
              refine Finset.disjoint_left.mpr fun w hwM hwC => ?_
              rcases Finset.mem_insert.mp hwM with rfl | hwU
              · exact hx_not_R C hC hwC
              · rcases Finset.mem_biUnion.mp hwU with ⟨A', hA'U, hwA'⟩
                have hA'P' := hU_sub hA'U
                have hCP' := (Finset.mem_sdiff.mp hC).1
                have hne : A' ≠ C := fun h => (Finset.mem_sdiff.mp hC).2 (h ▸ hA'U)
                exact Finset.disjoint_left.mp (hP'disj A' hA'P' C hCP' hne) hwA' hwC
            rcases Finset.mem_insert.mp hA with rfl | hAR <;>
              rcases Finset.mem_insert.mp hB with rfl | hBR
            · exact absurd rfl hAB
            · exact hMR_disj B hBR
            · exact (hMR_disj A hAR).symm
            · exact hP'disj A (Finset.mem_sdiff.mp hAR).1 B (Finset.mem_sdiff.mp hBR).1 hAB
          have hPbiu : P.biUnion id = V := by
            ext w
            simp only [P, M, Finset.biUnion_insert, id_eq, Finset.mem_union, Finset.mem_insert,
              Finset.mem_biUnion]
            constructor
            · rintro ((rfl | ⟨A, hAU, hwA⟩) | ⟨B, hBR, hwB⟩)
              · exact hxV
              · exact hV'sub (hsubV A (hU_sub hAU) hwA)
              · exact hV'sub (hsubV B (Finset.mem_sdiff.mp hBR).1 hwB)
            · intro hwV
              by_cases hwx : w = x
              · exact Or.inl (Or.inl hwx)
              · have hwV' : w ∈ V' := Finset.mem_erase.mpr ⟨hwx, hwV⟩
                rcases Finset.mem_biUnion.mp (hP'biu.symm ▸ hwV') with ⟨A, hAP', hwA⟩
                by_cases hAU : A ∈ U
                · exact Or.inl (Or.inr ⟨A, hAU, hwA⟩)
                · exact Or.inr ⟨A, Finset.mem_sdiff.mpr ⟨hAP', hAU⟩, hwA⟩
          have hxv_eq_col : ∀ B ∈ R, ∀ A ∈ U, ∀ col,
              (col = c₁ ∨ col = c₂) → (∀ a ∈ A, ∀ b ∈ B, c a b = col) →
              ∀ b ∈ B, c x b = col := by
            intro B hBR A hAU col hcol_12 hAB_col b hbB
            obtain ⟨a, haA, hxa⟩ := (Finset.mem_filter.mp hAU).2
            have hBP' := (Finset.mem_sdiff.mp hBR).1
            have hBU : B ∉ U := (Finset.mem_sdiff.mp hBR).2
            have hxb_ne_d : c x b ≠ d := fun h => hBU (Finset.mem_filter.mpr ⟨hBP', b, hbB, h⟩)
            have hcol_ne_d : col ≠ d := by
              rcases hcol_12 with rfl | rfl
              · exact hd1.symm
              · exact hd2.symm
            have haV : a ∈ V := hV'sub (hsubV A (hU_sub hAU) haA)
            have hbV : b ∈ V := hV'sub (hsubV B hBP' hbB)
            have hxa_ne : x ≠ a := (Finset.mem_erase.mp (hsubV A (hU_sub hAU) haA)).1.symm
            have hxb_ne : x ≠ b := (Finset.mem_erase.mp (hsubV B hBP' hbB)).1.symm
            have hab_ne : a ≠ b := fun h =>
              Finset.disjoint_left.mp (hP'disj A (hU_sub hAU) B hBP' (fun h' => hBU (h' ▸ hAU)))
                haA (h ▸ hbB)
            have hab_col : c a b = col := hAB_col a haA b hbB
            rcases hnr x hxV a haV b hbV hxa_ne hab_ne hxb_ne with h | h | h
            · rw [hxa, hab_col] at h; exact absurd h.symm hcol_ne_d
            · rw [hab_col] at h; exact h.symm
            · rw [hxa] at h; exact absurd h.symm hxb_ne_d
          refine ⟨P, hP2, hPne, hPdisj, hPbiu, c₁, c₂, ?_⟩
          intro A hA B hB hAB
          rcases Finset.mem_insert.mp hA with rfl | hAR <;>
            rcases Finset.mem_insert.mp hB with rfl | hBR
          · exact absurd rfl hAB
          · obtain ⟨A₀, hA₀U⟩ := hU_ne
            have hBP' := (Finset.mem_sdiff.mp hBR).1
            have hA₀B : A₀ ≠ B := fun h => (Finset.mem_sdiff.mp hBR).2 (h ▸ hA₀U)
            obtain ⟨col, hcol12, hA₀B_col⟩ := hP'col A₀ (hU_sub hA₀U) B hBP' hA₀B
            refine ⟨col, hcol12, fun u huM b hbB => ?_⟩
            rcases Finset.mem_insert.mp huM with rfl | huU
            · exact hxv_eq_col B hBR A₀ hA₀U col hcol12 hA₀B_col b hbB
            · rcases Finset.mem_biUnion.mp huU with ⟨A₁, hA₁U, huA₁⟩
              have hA₁B : A₁ ≠ B := fun h => (Finset.mem_sdiff.mp hBR).2 (h ▸ hA₁U)
              obtain ⟨col₁, hcol₁12, hA₁B_col⟩ := hP'col A₁ (hU_sub hA₁U) B hBP' hA₁B
              have hxb1 : c x b = col := hxv_eq_col B hBR A₀ hA₀U col hcol12 hA₀B_col b hbB
              have hxb2 : c x b = col₁ := hxv_eq_col B hBR A₁ hA₁U col₁ hcol₁12 hA₁B_col b hbB
              rw [hA₁B_col u huA₁ b hbB, ← hxb2, hxb1]
          · obtain ⟨A₀, hA₀U⟩ := hU_ne
            have hAP' := (Finset.mem_sdiff.mp hAR).1
            have hA₀A : A₀ ≠ A := fun h => (Finset.mem_sdiff.mp hAR).2 (h ▸ hA₀U)
            obtain ⟨col, hcol12, hA₀A_col⟩ := hP'col A₀ (hU_sub hA₀U) A hAP' hA₀A
            refine ⟨col, hcol12, fun a haA u huM => ?_⟩
            have haV : a ∈ V := hV'sub (hsubV A hAP' haA)
            rcases Finset.mem_insert.mp huM with huM | huU
            · rw [huM, hsym a haV x hxV]
              exact hxv_eq_col A hAR A₀ hA₀U col hcol12 hA₀A_col a haA
            · rcases Finset.mem_biUnion.mp huU with ⟨A₁, hA₁U, huA₁⟩
              have huV : u ∈ V := hV'sub (hsubV A₁ (hU_sub hA₁U) huA₁)
              have hA₁A : A₁ ≠ A := fun h => (Finset.mem_sdiff.mp hAR).2 (h ▸ hA₁U)
              obtain ⟨col₁, hcol₁12, hA₁A_col⟩ := hP'col A₁ (hU_sub hA₁U) A hAP' hA₁A
              have hxa1 : c x a = col := hxv_eq_col A hAR A₀ hA₀U col hcol12 hA₀A_col a haA
              have hxa2 : c x a = col₁ := hxv_eq_col A hAR A₁ hA₁U col₁ hcol₁12 hA₁A_col a haA
              rw [hsym a haV u huV, hA₁A_col u huA₁ a haA, ← hxa2, hxa1]
          · exact hP'col A (Finset.mem_sdiff.mp hAR).1 B (Finset.mem_sdiff.mp hBR).1 hAB

private lemma inter_card_le_one_of_opposite {α β : Type} [DecidableEq α]
    {K₁ K₂ : Finset α} {c : α → α → β} {c₁ c₂ : β} (hne : c₁ ≠ c₂)
    (h1 : ∀ u ∈ K₁, ∀ v ∈ K₁, u ≠ v → c u v = c₁)
    (h2 : ∀ u ∈ K₂, ∀ v ∈ K₂, u ≠ v → c u v = c₂) : (K₁ ∩ K₂).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  by_contra huv
  have hc1 := h1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv
  have hc2 := h2 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
  exact hne (hc1.symm.trans hc2)

private lemma filter_ne_card_le_of_clique {α : Type} [DecidableEq α]
    {P : Finset α} (S : Finset α) (hSP : S ⊆ P) :
    (P \ S).card + S.card = P.card := Finset.card_sdiff_add_card_eq_card hSP

private def w34 (a₁ a₂ : ℕ) : ℕ :=
  if a₁ = 2 then (if a₂ = 2 then 10 else 5)
  else if a₂ = 3 then 8 else if a₂ = 2 then 5 else 2

private lemma weight_3_4_le_16 {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : Finset α} {q : α → α → β} {c₁ c₂ : β} (hcne : c₁ ≠ c₂)
    (hP2 : 2 ≤ P.card) (hsym : SymCol P q)
    (h2c : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → q u v = c₁ ∨ q u v = c₂)
    (hocc1 : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = c₁)
    (hocc2 : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = c₂)
    (hno1 : ¬ HasClique P q c₁ 3) (hno2 : ¬ HasClique P q c₂ 4)
    (a₁ a₂ : α → ℕ)
    (ha1_rng : ∀ A ∈ P, a₁ A = 1 ∨ a₁ A = 2)
    (ha2_rng : ∀ A ∈ P, a₂ A = 1 ∨ a₂ A = 2 ∨ a₂ A = 3)
    (ha1_2 : ∀ A ∈ P, a₁ A = 2 → ∀ B ∈ P, B ≠ A → q A B = c₂)
    (ha2_3 : ∀ A ∈ P, a₂ A = 3 → ∀ B ∈ P, B ≠ A → q A B = c₁)
    (ha2_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₂ → a₂ A = 2 → a₂ B = 1)
    (ha2_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
      q A B = c₂ → q B C = c₂ → q A C = c₂ → a₂ A = 1) :
    (∑ A ∈ P, w34 (a₁ A) (a₂ A)) ≤ 16 := by
  have hP8 : P.card ≤ 8 := ramsey_three_four hsym h2c hno1 hno2
  have hno23 : ∀ A ∈ P, ¬ (a₁ A = 2 ∧ a₂ A = 3) := by
    intro A hA ⟨h1, h2⟩
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA]; omega :
      0 < (P.erase A).card)
    have hBP := (Finset.mem_erase.mp hB).2
    have hBA := (Finset.mem_erase.mp hB).1
    exact hcne ((ha2_3 A hA h2 B hBP hBA).symm.trans (ha1_2 A hA h1 B hBP hBA))
  by_cases h22 : ∃ A ∈ P, a₁ A = 2 ∧ a₂ A = 2
  · rcases h22 with ⟨A, hA, hA1, hA2⟩
    have hR_c1 : ∀ B ∈ P.erase A, ∀ C ∈ P.erase A, B ≠ C → q B C = c₁ := by
      intro B hB C hC hBC
      have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
      have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
      rcases h2c B hBP C hCP hBC with h | h
      · exact h
      · have hAB := ha1_2 A hA hA1 B hBP hBA
        have hAC := ha1_2 A hA hA1 C hCP hCA
        have := ha2_2_tri A hA B hBP C hCP hBA.symm hBC hCA.symm hAB h hAC
        omega
    have hR_le2 : (P.erase A).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨S, hSR, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (P.erase A).card)
      exact hno1 ⟨S, hSR.trans (Finset.erase_subset A P), hcard,
        fun u hu v hv => hR_c1 u (hSR hu) v (hSR hv)⟩
    have hR_w : ∀ B ∈ P.erase A, w34 (a₁ B) (a₂ B) ≤ 2 := by
      intro B hB
      have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
      have hAB := ha1_2 A hA hA1 B hBP hBA
      have hB2 : a₂ B = 1 := ha2_2_adj A hA B hBP hBA.symm hAB hA2
      have hB1 : a₁ B = 1 := by
        rcases ha1_rng B hBP with h | h
        · exact h
        · have hR1 : (P.erase A).card = 1 := by
            by_contra hne1
            have h2 : (P.erase A).card = 2 := by
              have := Finset.card_erase_add_one hA; omega
            obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB]; omega :
              0 < ((P.erase A).erase B).card)
            have hCB := (Finset.mem_erase.mp hC).1
            have hCR := (Finset.mem_erase.mp hC).2
            have hCP := (Finset.mem_erase.mp hCR).2
            exact hcne ((hR_c1 B hB C hCR hCB.symm).symm.trans (ha1_2 B hBP h C hCP hCB))
          have hPeq : P = {A, B} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by
              rw [Finset.card_pair hBA.symm]; have := Finset.card_erase_add_one hA; omega)).symm
            intro X hX
            simp only [Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with rfl | rfl <;> assumption
          rcases hocc1 with ⟨u, hu, v, hv, huv, hquv⟩
          rw [hPeq] at hu hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact absurd (hu.trans hv.symm) huv
          · rw [hu, hv] at hquv; exact absurd (hquv.symm.trans hAB) hcne
          · rw [hu, hv, hsym B hBP A hA] at hquv; exact absurd (hquv.symm.trans hAB) hcne
          · exact absurd (hu.trans hv.symm) huv
      simp [w34, hB1, hB2]
    rw [← Finset.add_sum_erase _ _ hA]
    have hsumR := Finset.sum_le_sum hR_w
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsumR
    have hwA : w34 (a₁ A) (a₂ A) = 10 := by simp [w34, hA1, hA2]
    omega
  · push Not at h22
    by_cases h13 : ∃ A ∈ P, a₂ A = 3
    · rcases h13 with ⟨A, hA, hA2⟩
      have hA1 : a₁ A = 1 := by
        rcases ha1_rng A hA with h | h
        · exact h
        · exact absurd ⟨h, hA2⟩ (hno23 A hA)
      have hR_c2 : ∀ B ∈ P.erase A, ∀ C ∈ P.erase A, B ≠ C → q B C = c₂ := by
        intro B hB C hC hBC
        have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
        have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
        rcases h2c B hBP C hCP hBC with h | h
        · exact absurd (hasClique_three hsym hA hBP hCP hBA.symm hBC hCA.symm
            (ha2_3 A hA hA2 B hBP hBA) h (ha2_3 A hA hA2 C hCP hCA)) hno1
        · exact h
      have hR_le3 : (P.erase A).card ≤ 3 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSR, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (P.erase A).card)
        exact hno2 ⟨S, hSR.trans (Finset.erase_subset A P), hcard,
          fun u hu v hv => hR_c2 u (hSR hu) v (hSR hv)⟩
      have hR_no1 : ∀ B ∈ P.erase A, a₁ B = 1 := by
        intro B hB
        have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
        rcases ha1_rng B hBP with h | h
        · exact h
        · have h1 := ha2_3 A hA hA2 B hBP hBA
          have h2 := ha1_2 B hBP h A hA hBA.symm
          rw [hsym B hBP A hA] at h2
          exact absurd (h1.symm.trans h2) hcne
      have hR_ge2 : 2 ≤ (P.erase A).card := by
        by_contra hlt; push Not at hlt
        have h1 : (P.erase A).card = 1 := by
          have := Finset.card_erase_add_one hA; omega
        obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
        have hBP : B ∈ P := (Finset.mem_erase.mp (hB ▸ Finset.mem_singleton_self B)).2
        have hBA : B ≠ A := (Finset.mem_erase.mp (hB ▸ Finset.mem_singleton_self B)).1
        have hPeq : P = {A, B} := by
          ext X
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hXA : X = A
          · simp [hXA, hA]
          · constructor
            · intro hXP
              have : X ∈ P.erase A := Finset.mem_erase.mpr ⟨hXA, hXP⟩
              rw [hB, Finset.mem_singleton] at this
              exact Or.inr this
            · rintro (rfl | rfl) <;> assumption
        rcases hocc2 with ⟨u, hu, v, hv, huv, hquv⟩
        rw [hPeq] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have hAB := ha2_3 A hA hA2 B hBP hBA
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · rw [hu, hv] at hquv; exact absurd (hAB.symm.trans hquv) hcne
        · rw [hu, hv, hsym B hBP A hA] at hquv; exact absurd (hAB.symm.trans hquv) hcne
        · exact absurd (hu.trans hv.symm) huv
      have hR_no3 : ∀ B ∈ P.erase A, a₂ B ≠ 3 := by
        intro B hB hB3
        have hBP := (Finset.mem_erase.mp hB).2
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB]; omega :
          0 < ((P.erase A).erase B).card)
        have hCB := (Finset.mem_erase.mp hC).1
        have hCR := (Finset.mem_erase.mp hC).2
        have hCP := (Finset.mem_erase.mp hCR).2
        exact hcne ((ha2_3 B hBP hB3 C hCP hCB).symm.trans (hR_c2 B hB C hCR hCB.symm))
      rw [← Finset.add_sum_erase _ _ hA]
      have hwA : w34 (a₁ A) (a₂ A) = 8 := by simp [w34, hA1, hA2]
      by_cases hR3 : (P.erase A).card = 3
      · have hR_all2 : ∀ B ∈ P.erase A, w34 (a₁ B) (a₂ B) = 2 := by
          intro B hB
          have hBP := (Finset.mem_erase.mp hB).2
          have hB1 := hR_no1 B hB
          obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB]; omega :
            0 < ((P.erase A).erase B).card)
          obtain ⟨D, hD⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hC, Finset.card_erase_of_mem hB]; omega :
            0 < (((P.erase A).erase B).erase C).card)
          have hCB := (Finset.mem_erase.mp hC).1
          have hCR := (Finset.mem_erase.mp hC).2
          have hDC := (Finset.mem_erase.mp hD).1
          have hDB := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
          have hDR := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
          have hB2 := ha2_2_tri B hBP C (Finset.mem_erase.mp hCR).2 D (Finset.mem_erase.mp hDR).2
            hCB.symm hDC.symm hDB.symm (hR_c2 B hB C hCR hCB.symm)
            (hR_c2 C hCR D hDR hDC.symm) (hR_c2 B hB D hDR hDB.symm)
          simp [w34, hB1, hB2]
        rw [Finset.sum_congr rfl hR_all2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hR3]
        omega
      · have hR2 : (P.erase A).card = 2 := by omega
        obtain ⟨B, C, hBC, hReq⟩ := Finset.card_eq_two.mp hR2
        have hBR : B ∈ P.erase A := hReq ▸ by simp
        have hCR : C ∈ P.erase A := hReq ▸ by simp
        have hBP := (Finset.mem_erase.mp hBR).2
        have hCP := (Finset.mem_erase.mp hCR).2
        have hB1 := hR_no1 B hBR; have hC1 := hR_no1 C hCR
        have hB3 := hR_no3 B hBR; have hC3 := hR_no3 C hCR
        have hnot_both : ¬ (a₂ B = 2 ∧ a₂ C = 2) := by
          rintro ⟨hB2, hC2⟩
          have := ha2_2_adj B hBP C hCP hBC (hR_c2 B hBR C hCR hBC) hB2
          omega
        rw [hReq, Finset.sum_pair hBC, hwA]
        rcases ha2_rng B hBP with hB2 | hB2 | hB2 <;>
          rcases ha2_rng C hCP with hC2 | hC2 | hC2 <;>
          simp [w34, hB1, hC1, hB2, hC2] at hB3 hC3 hnot_both ⊢
    · push Not at h13
      let X1 := P.filter fun A => a₁ A = 2
      let X2 := P.filter fun A => a₂ A = 2
      have hX1_sub : X1 ⊆ P := Finset.filter_subset _ _
      have hX2_sub : X2 ⊆ P := Finset.filter_subset _ _
      have hX12_disj : Disjoint X1 X2 := by
        refine Finset.disjoint_left.mpr fun A hA1 hA2 => ?_
        have h1 := Finset.mem_filter.mp hA1
        have h2 := Finset.mem_filter.mp hA2
        exact h22 A h1.1 h1.2 h2.2
      have hsum_eq : (∑ A ∈ P, w34 (a₁ A) (a₂ A)) =
          2 * P.card + 3 * X1.card + 3 * X2.card := by
        have hterm : ∀ A ∈ P, w34 (a₁ A) (a₂ A) =
            2 + (if a₁ A = 2 then 3 else 0) + (if a₂ A = 2 then 3 else 0) := by
          intro A hA
          have h3 := h13 A hA
          rcases ha1_rng A hA with h1 | h1 <;> rcases ha2_rng A hA with h2 | h2 | h2
          · simp [w34, h1, h2]
          · simp [w34, h1, h2]
          · exact absurd h2 h3
          · simp [w34, h1, h2]
          · exact absurd h2 (h22 A hA h1)
          · exact absurd h2 h3
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        have h1 : (∑ A ∈ P, if a₁ A = 2 then 3 else 0) = 3 * X1.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Nat.cast_id]
          ring
        have h2 : (∑ A ∈ P, if a₂ A = 2 then 3 else 0) = 3 * X2.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Nat.cast_id]
          ring
        rw [h1, h2]; ring
      have hX2_c1 : ∀ A ∈ X2, ∀ B ∈ X2, A ≠ B → q A B = c₁ := by
        intro A hA B hB hAB
        have hA' := Finset.mem_filter.mp hA; have hB' := Finset.mem_filter.mp hB
        rcases h2c A hA'.1 B hB'.1 hAB with h | h
        · exact h
        · have := ha2_2_adj A hA'.1 B hB'.1 hAB h hA'.2; omega
      have hX2_le2 : X2.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ X2.card)
        exact hno1 ⟨S, hSX.trans hX2_sub, hcard, fun u hu v hv => hX2_c1 u (hSX hu) v (hSX hv)⟩
      have hX1_c2 : ∀ A ∈ X1, ∀ B ∈ X1, A ≠ B → q A B = c₂ :=
        fun A hA B hB hAB =>
          ha1_2 A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
            B (Finset.mem_filter.mp hB).1 hAB.symm
      have hX1_le2 : X1.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ X1.card)
        have hPeS : P = S := by
          refine Finset.Subset.antisymm (fun B hBP => ?_) (hSX.trans hX1_sub)
          by_contra hBS
          exact hno2 (hasClique_insert hsym hBP (hSX.trans hX1_sub) hBS hcard
            (fun u hu v hv => hX1_c2 u (hSX hu) v (hSX hv))
            (fun u hu => by
              rw [hsym B hBP u (hX1_sub (hSX hu))]
              exact ha1_2 u (hX1_sub (hSX hu)) (Finset.mem_filter.mp (hSX hu)).2 B hBP
                (fun h => hBS (h ▸ hu))))
        rcases hocc1 with ⟨u, hu, v, hv, huv, hquv⟩
        rw [hPeS] at hu hv
        exact hcne (hquv.symm.trans (hX1_c2 u (hSX hu) v (hSX hv) huv))
      rw [hsum_eq]
      by_cases hX1_2 : X1.card = 2
      · obtain ⟨A, B, hAB, hX1eq⟩ := Finset.card_eq_two.mp hX1_2
        have hAX1 : A ∈ X1 := hX1eq ▸ by simp
        have hBX1 : B ∈ X1 := hX1eq ▸ by simp
        have hAP := (Finset.mem_filter.mp hAX1).1; have hA1 := (Finset.mem_filter.mp hAX1).2
        have hBP := (Finset.mem_filter.mp hBX1).1; have hB1 := (Finset.mem_filter.mp hBX1).2
        have hqAB := ha1_2 A hAP hA1 B hBP hAB.symm
        have hX2_0 : X2.card = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun C hC => ?_)
          have hCP := (Finset.mem_filter.mp hC).1; have hC2 := (Finset.mem_filter.mp hC).2
          have hCA : C ≠ A := fun h => Finset.disjoint_left.mp hX12_disj hAX1 (h ▸ hC)
          have hCB : C ≠ B := fun h => Finset.disjoint_left.mp hX12_disj hBX1 (h ▸ hC)
          have hCA2 : q C A = c₂ := by rw [hsym C hCP A hAP]; exact ha1_2 A hAP hA1 C hCP hCA
          have hCB2 : q C B = c₂ := by rw [hsym C hCP B hBP]; exact ha1_2 B hBP hB1 C hCP hCB
          have := ha2_2_tri C hCP A hAP B hBP hCA hAB hCB hCA2 hqAB hCB2
          omega
        let R := P \ X1
        have hR_c1 : ∀ C ∈ R, ∀ D ∈ R, C ≠ D → q C D = c₁ := by
          intro C hC D hD hCD
          have hCP := (Finset.mem_sdiff.mp hC).1; have hCX := (Finset.mem_sdiff.mp hC).2
          have hDP := (Finset.mem_sdiff.mp hD).1; have hDX := (Finset.mem_sdiff.mp hD).2
          have hCA : C ≠ A := fun h => hCX (h ▸ hAX1)
          have hCB : C ≠ B := fun h => hCX (h ▸ hBX1)
          have hDA : D ≠ A := fun h => hDX (h ▸ hAX1)
          have hDB : D ≠ B := fun h => hDX (h ▸ hBX1)
          rcases h2c C hCP D hDP hCD with h | h
          · exact h
          · exact absurd (hasClique_four hsym hAP hBP hCP hDP hAB hCA.symm hDA.symm hCB.symm
              hDB.symm hCD hqAB (ha1_2 A hAP hA1 C hCP hCA) (ha1_2 A hAP hA1 D hDP hDA)
              (ha1_2 B hBP hB1 C hCP hCB) (ha1_2 B hBP hB1 D hDP hDB) h) hno2
        have hR_le2 : R.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨S, hSR, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ R.card)
          exact hno1 ⟨S, hSR.trans Finset.sdiff_subset, hcard,
            fun u hu v hv => hR_c1 u (hSR hu) v (hSR hv)⟩
        have hPcard := Finset.card_sdiff_add_card_eq_card hX1_sub
        dsimp [R] at hR_le2
        omega
      · by_cases hX1_1 : X1.card = 1
        · obtain ⟨A, hX1eq⟩ := Finset.card_eq_one.mp hX1_1
          have hAX1 : A ∈ X1 := hX1eq ▸ Finset.mem_singleton_self A
          have hAP := (Finset.mem_filter.mp hAX1).1; have hA1 := (Finset.mem_filter.mp hAX1).2
          have hR_no_c2_3 : ¬ HasClique (P.erase A) q c₂ 3 := by
            rintro ⟨S, hSR, hcard, hcol⟩
            have hAS : A ∉ S := fun h => (Finset.mem_erase.mp (hSR h)).1 rfl
            exact hno2 (hasClique_insert hsym hAP (hSR.trans (Finset.erase_subset A P)) hAS hcard
              hcol (fun B hB => ha1_2 A hAP hA1 B (Finset.mem_erase.mp (hSR hB)).2
                (Finset.mem_erase.mp (hSR hB)).1))
          have hR_le5 : (P.erase A).card ≤ 5 :=
            ramsey_three_three (fun u hu v hv => hsym u (Finset.erase_subset A P hu)
              v (Finset.erase_subset A P hv))
              (fun u hu v hv => h2c u (Finset.erase_subset A P hu) v (Finset.erase_subset A P hv))
              (fun h => hno1 (hasClique_mono (Finset.erase_subset A P) h)) hR_no_c2_3
          have hPe := Finset.card_erase_add_one hAP
          by_cases hX2_0 : X2.card = 0
          · omega
          · have hX2_c1_all : ∀ B ∈ X2, ∀ C ∈ P.erase A, C ≠ B → q B C = c₁ := by
              intro B hB C hC hCB
              have hBP := (Finset.mem_filter.mp hB).1; have hB2 := (Finset.mem_filter.mp hB).2
              have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
              have hBA : B ≠ A := fun h => Finset.disjoint_left.mp hX12_disj hAX1 (h ▸ hB)
              rcases h2c B hBP C hCP hCB.symm with h | h
              · exact h
              · have hBA2 : q B A = c₂ := by rw [hsym B hBP A hAP]; exact ha1_2 A hAP hA1 B hBP hBA
                have hAC2 : q A C = c₂ := ha1_2 A hAP hA1 C hCP hCA
                have := ha2_2_tri B hBP A hAP C hCP hBA hCA.symm hCB.symm hBA2 hAC2 h
                omega
            by_cases hX2_1 : X2.card = 1
            · obtain ⟨B, hX2eq⟩ := Finset.card_eq_one.mp hX2_1
              have hBX2 : B ∈ X2 := hX2eq ▸ Finset.mem_singleton_self B
              have hBP := (Finset.mem_filter.mp hBX2).1
              have hBA : B ≠ A := fun h => Finset.disjoint_left.mp hX12_disj hAX1 (h ▸ hBX2)
              have hBR : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hBA, hBP⟩
              let R2 := (P.erase A).erase B
              have hR2_c2 : ∀ C ∈ R2, ∀ D ∈ R2, C ≠ D → q C D = c₂ := by
                intro C hC D hD hCD
                have hCB := (Finset.mem_erase.mp hC).1; have hCR := (Finset.mem_erase.mp hC).2
                have hDB := (Finset.mem_erase.mp hD).1; have hDR := (Finset.mem_erase.mp hD).2
                have hCP := (Finset.mem_erase.mp hCR).2; have hDP := (Finset.mem_erase.mp hDR).2
                rcases h2c C hCP D hDP hCD with h | h
                · exact absurd (hasClique_three hsym hBP hCP hDP hCB.symm hCD hDB.symm
                    (hX2_c1_all B hBX2 C hCR hCB) h (hX2_c1_all B hBX2 D hDR hDB)) hno1
                · exact h
              have hR2_le2 : R2.card ≤ 2 := by
                by_contra hgt; push Not at hgt
                obtain ⟨S, hSR2, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ R2.card)
                exact hR_no_c2_3 ⟨S, hSR2.trans (Finset.erase_subset B _), hcard,
                  fun u hu v hv => hR2_c2 u (hSR2 hu) v (hSR2 hv)⟩
              have hR2c := Finset.card_erase_add_one hBR
              dsimp only [R2] at hR2_le2
              omega
            · have hX2_2 : X2.card = 2 := by omega
              obtain ⟨B, C, hBC, hX2eq⟩ := Finset.card_eq_two.mp hX2_2
              have hBX2 : B ∈ X2 := hX2eq ▸ by simp
              have hCX2 : C ∈ X2 := hX2eq ▸ by simp
              have hBP := (Finset.mem_filter.mp hBX2).1
              have hCP := (Finset.mem_filter.mp hCX2).1
              have hBA : B ≠ A := fun h => Finset.disjoint_left.mp hX12_disj hAX1 (h ▸ hBX2)
              have hCA : C ≠ A := fun h => Finset.disjoint_left.mp hX12_disj hAX1 (h ▸ hCX2)
              have hP3 : P.card ≤ 3 := by
                have hPsub : P ⊆ {A, B, C} := by
                  intro D hDP
                  by_contra hnot
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  rcases hnot with ⟨hDA, hDB, hDC⟩
                  have hDR : D ∈ P.erase A := Finset.mem_erase.mpr ⟨hDA, hDP⟩
                  exact hno1 (hasClique_three hsym hBP hCP hDP hBC (Ne.symm hDC) (Ne.symm hDB)
                    (hX2_c1 B hBX2 C hCX2 hBC) (hX2_c1_all C hCX2 D hDR hDC)
                    (hX2_c1_all B hBX2 D hDR hDB))
                calc P.card ≤ ({A, B, C} : Finset α).card := Finset.card_le_card hPsub
                  _ ≤ 3 := by
                    have h1 := Finset.card_insert_le A ({B, C} : Finset α)
                    have h2 := Finset.card_insert_le B ({C} : Finset α)
                    simp at h1 h2; omega
              omega
        · have hX1_0 : X1.card = 0 := by omega
          by_cases hX2_0 : X2.card = 0
          · omega
          · have hN1_le3 : ∀ B ∈ X2, ((P.erase B).filter fun C => q B C = c₁).card ≤ 3 := by
              intro B hB
              have hBP := (Finset.mem_filter.mp hB).1
              let N1 := (P.erase B).filter fun C => q B C = c₁
              have hN1_sub : N1 ⊆ P := (Finset.filter_subset _ _).trans (Finset.erase_subset B P)
              have hN1_no2 : ¬ HasClique N1 q c₁ 2 := by
                rintro ⟨S, hSN, hcard, hcol⟩
                have hBS : B ∉ S := fun h =>
                  (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
                exact hno1 (hasClique_insert hsym hBP (hSN.trans hN1_sub) hBS hcard hcol
                  fun x hx => (Finset.mem_filter.mp (hSN hx)).2)
              have hN1_lt := ramsey_two_r (fun u hu v hv => hsym u (hN1_sub hu) v (hN1_sub hv))
                (fun u hu v hv => h2c u (hN1_sub hu) v (hN1_sub hv)) hN1_no2
                (fun h => hno2 (hasClique_mono hN1_sub h))
              exact Nat.lt_succ_iff.mp hN1_lt
            have hN2_c1 : ∀ B ∈ X2, ∀ C ∈ (P.erase B).filter (fun C => q B C = c₂),
                ∀ D ∈ (P.erase B).filter (fun C => q B C = c₂), C ≠ D → q C D = c₁ := by
              intro B hB C hC D hD hCD
              have hBP := (Finset.mem_filter.mp hB).1; have hB2 := (Finset.mem_filter.mp hB).2
              have hC' := Finset.mem_filter.mp hC; have hD' := Finset.mem_filter.mp hD
              have hCB := (Finset.mem_erase.mp hC'.1).1; have hCP := (Finset.mem_erase.mp hC'.1).2
              have hDB := (Finset.mem_erase.mp hD'.1).1; have hDP := (Finset.mem_erase.mp hD'.1).2
              rcases h2c C hCP D hDP hCD with h | h
              · exact h
              · have := ha2_2_tri B hBP C hCP D hDP hCB.symm hCD hDB.symm hC'.2 h hD'.2
                omega
            have hN2_le2 : ∀ B ∈ X2, ((P.erase B).filter fun C => q B C = c₂).card ≤ 2 := by
              intro B hB
              let N2 := (P.erase B).filter fun C => q B C = c₂
              have hN2_sub : N2 ⊆ P := (Finset.filter_subset _ _).trans (Finset.erase_subset B P)
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSN, hcard⟩ := Finset.exists_subset_card_eq (by
                dsimp only [N2]; omega : 3 ≤ N2.card)
              exact hno1 ⟨S, hSN.trans hN2_sub, hcard,
                fun u hu v hv => hN2_c1 B hB u (hSN hu) v (hSN hv)⟩
            by_cases hX2_1 : X2.card = 1
            · obtain ⟨B, hX2eq⟩ := Finset.card_eq_one.mp hX2_1
              have hBX2 : B ∈ X2 := hX2eq ▸ Finset.mem_singleton_self B
              have hBP := (Finset.mem_filter.mp hBX2).1
              have h1 := hN1_le3 B hBX2
              have h2 := hN2_le2 B hBX2
              have hsplit : (P.erase B).card =
                  ((P.erase B).filter fun C => q B C = c₁).card +
                  ((P.erase B).filter fun C => q B C = c₂).card := by
                have heq : ((P.erase B).filter fun C => q B C = c₂) =
                    ((P.erase B).filter fun C => ¬ q B C = c₁) := by
                  ext C
                  simp only [Finset.mem_filter, Finset.mem_erase]
                  constructor
                  · rintro ⟨⟨hCB, hCP⟩, h2⟩
                    exact ⟨⟨hCB, hCP⟩, fun h1 => hcne (h1.symm.trans h2)⟩
                  · rintro ⟨⟨hCB, hCP⟩, h1⟩
                    rcases h2c B hBP C hCP hCB.symm with h | h
                    · exact absurd h h1
                    · exact ⟨⟨hCB, hCP⟩, h⟩
                rw [heq, Finset.card_filter_add_card_filter_not]
              have hPe := Finset.card_erase_add_one hBP
              omega
            · have hX2_2 : X2.card = 2 := by omega
              obtain ⟨B, C, hBC, hX2eq⟩ := Finset.card_eq_two.mp hX2_2
              have hBX2 : B ∈ X2 := hX2eq ▸ by simp
              have hCX2 : C ∈ X2 := hX2eq ▸ by simp
              have hBP := (Finset.mem_filter.mp hBX2).1
              have hCP := (Finset.mem_filter.mp hCX2).1
              let NB := (P.erase B).filter fun D => q B D = c₂
              let NC := (P.erase C).filter fun D => q C D = c₂
              have hNB_le2 := hN2_le2 B hBX2
              have hNC_le2 := hN2_le2 C hCX2
              have hcov : P \ {B, C} ⊆ NB ∪ NC := by
                intro D hD
                have hDP := (Finset.mem_sdiff.mp hD).1
                have hDnot := (Finset.mem_sdiff.mp hD).2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hDnot
                rcases hDnot with ⟨hDB, hDC⟩
                rcases h2c B hBP D hDP (Ne.symm hDB) with hBD1 | hBD2
                · rcases h2c C hCP D hDP (Ne.symm hDC) with hCD1 | hCD2
                  · exact absurd (hasClique_three hsym hBP hCP hDP hBC (Ne.symm hDC) (Ne.symm hDB)
                      (hX2_c1 B hBX2 C hCX2 hBC) hCD1 hBD1) hno1
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hDC, hDP⟩, hCD2⟩)
                · exact Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hDB, hDP⟩, hBD2⟩)
              have hunion_le3 : (NB ∪ NC).card ≤ 3 := by
                by_cases hNB2 : NB.card = 2
                · obtain ⟨D1, D2, hD12, hNBeq⟩ := Finset.card_eq_two.mp hNB2
                  have hD1NB : D1 ∈ NB := hNBeq ▸ by simp
                  have hD2NB : D2 ∈ NB := hNBeq ▸ by simp
                  have hD1P := (Finset.mem_erase.mp (Finset.mem_filter.mp hD1NB).1).2
                  have hD2P := (Finset.mem_erase.mp (Finset.mem_filter.mp hD2NB).1).2
                  have hD1C : D1 ≠ C := fun h => hcne
                    ((hX2_c1 B hBX2 C hCX2 hBC).symm.trans (h ▸ (Finset.mem_filter.mp hD1NB).2))
                  have hD2C : D2 ≠ C := fun h => hcne
                    ((hX2_c1 B hBX2 C hCX2 hBC).symm.trans (h ▸ (Finset.mem_filter.mp hD2NB).2))
                  have hinter_pos : 1 ≤ (NB ∩ NC).card := by
                    rcases h2c C hCP D1 hD1P hD1C.symm with hCD1 | hCD1
                    · rcases h2c C hCP D2 hD2P hD2C.symm with hCD2 | hCD2
                      · exact absurd (hasClique_three hsym hCP hD1P hD2P hD1C.symm hD12 hD2C.symm
                          hCD1 (hN2_c1 B hBX2 D1 hD1NB D2 hD2NB hD12) hCD2) hno1
                      · exact Finset.card_pos.mpr ⟨D2, Finset.mem_inter.mpr ⟨hD2NB,
                          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hD2C, hD2P⟩, hCD2⟩⟩⟩
                    · exact Finset.card_pos.mpr ⟨D1, Finset.mem_inter.mpr ⟨hD1NB,
                        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hD1C, hD1P⟩, hCD1⟩⟩⟩
                  have hiu := Finset.card_union_add_card_inter NB NC
                  dsimp only [NB, NC] at hiu hinter_pos ⊢
                  omega
                · have hiu := Finset.card_union_le NB NC
                  dsimp only [NB, NC] at hNB2 hiu ⊢
                  omega
              have hsubBC : ({B, C} : Finset α) ⊆ P := by
                intro Z hZ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
                rcases hZ with rfl | rfl <;> assumption
              have hPcard := Finset.card_sdiff_add_card_eq_card hsubBC
              have hBC2 := Finset.card_pair hBC
              have hcle := Finset.card_le_card hcov
              omega

private def w44 (a₁ a₂ : ℕ) : ℕ :=
  if a₁ = 3 then (if a₂ = 2 then 34 else 17)
  else if a₂ = 3 then (if a₁ = 2 then 34 else 17)
  else if a₁ = 2 ∧ a₂ = 2 then 16
  else if a₁ = 2 ∨ a₂ = 2 then 8
  else 3

private lemma weight_4_4_le_51 {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : Finset α} {q : α → α → β} {c₁ c₂ : β} (hcne : c₁ ≠ c₂)
    (hP2 : 2 ≤ P.card) (hsym : SymCol P q)
    (h2c : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → q u v = c₁ ∨ q u v = c₂)
    (hno1 : ¬ HasClique P q c₁ 4) (hno2 : ¬ HasClique P q c₂ 4)
    (a₁ a₂ : α → ℕ)
    (ha1_rng : ∀ A ∈ P, a₁ A = 1 ∨ a₁ A = 2 ∨ a₁ A = 3)
    (ha2_rng : ∀ A ∈ P, a₂ A = 1 ∨ a₂ A = 2 ∨ a₂ A = 3)
    (ha1_3 : ∀ A ∈ P, a₁ A = 3 → ∀ B ∈ P, B ≠ A → q A B = c₂)
    (ha2_3 : ∀ A ∈ P, a₂ A = 3 → ∀ B ∈ P, B ≠ A → q A B = c₁)
    (ha1_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₁ → a₁ A = 2 → a₁ B = 1)
    (ha2_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₂ → a₂ A = 2 → a₂ B = 1)
    (ha1_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
      q A B = c₁ → q B C = c₁ → q A C = c₁ → a₁ A = 1)
    (ha2_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
      q A B = c₂ → q B C = c₂ → q A C = c₂ → a₂ A = 1) :
    (∑ A ∈ P, w44 (a₁ A) (a₂ A)) ≤ 51 := by
  have hP17 : P.card ≤ 17 := ramsey_four_four hsym h2c hno1 hno2
  have hno33 : ∀ A ∈ P, ¬ (a₁ A = 3 ∧ a₂ A = 3) := by
    intro A hA ⟨h1, h2⟩
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA]; omega :
      0 < (P.erase A).card)
    exact hcne ((ha2_3 A hA h2 B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1).symm.trans
      (ha1_3 A hA h1 B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1))
  have hcase3 : ∀ (d₁ d₂ : β) (b₁ b₂ : α → ℕ), d₁ ≠ d₂ →
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → q u v = d₁ ∨ q u v = d₂) →
      ¬ HasClique P q d₁ 4 → ¬ HasClique P q d₂ 4 →
      (∀ A ∈ P, b₁ A = 1 ∨ b₁ A = 2 ∨ b₁ A = 3) →
      (∀ A ∈ P, b₂ A = 1 ∨ b₂ A = 2 ∨ b₂ A = 3) →
      (∀ A ∈ P, b₁ A = 3 → ∀ B ∈ P, B ≠ A → q A B = d₂) →
      (∀ A ∈ P, b₂ A = 3 → ∀ B ∈ P, B ≠ A → q A B = d₁) →
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = d₁ → b₁ A = 2 → b₁ B = 1) →
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = d₂ → b₂ A = 2 → b₂ B = 1) →
      (∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
        q A B = d₁ → q B C = d₁ → q A C = d₁ → b₁ A = 1) →
      (∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
        q A B = d₂ → q B C = d₂ → q A C = d₂ → b₂ A = 1) →
      (∃ A ∈ P, b₁ A = 3) → (∑ A ∈ P, w44 (b₁ A) (b₂ A)) ≤ 51 := by
    intro d₁ d₂ b₁ b₂ hdne h2d hnd1 hnd2 hb1 hb2 hb13 hb23 hb12a hb22a hb12t hb22t ⟨A, hA, hA1⟩
    have hno33d : ∀ X ∈ P, ¬ (b₁ X = 3 ∧ b₂ X = 3) := by
      intro X hX ⟨h1, h2⟩
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hX]; omega :
        0 < (P.erase X).card)
      exact hdne ((hb23 X hX h2 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1).symm.trans
        (hb13 X hX h1 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1))
    let R := P.erase A
    have hR_sub : R ⊆ P := Finset.erase_subset A P
    have hR_no_d2_3 : ¬ HasClique R q d₂ 3 := by
      rintro ⟨S, hSR, hcard, hcol⟩
      have hAS : A ∉ S := fun h => (Finset.mem_erase.mp (hSR h)).1 rfl
      exact hnd2 (hasClique_insert hsym hA (hSR.trans hR_sub) hAS hcard hcol
        fun B hB => hb13 A hA hA1 B (hR_sub (hSR hB)) (Finset.mem_erase.mp (hSR hB)).1)
    have hR_le8 : R.card ≤ 8 :=
      ramsey_three_four (fun u hu v hv => hsym u (hR_sub hu) v (hR_sub hv))
        (fun u hu v hv huv => (h2d u (hR_sub hu) v (hR_sub hv) huv).symm)
        hR_no_d2_3 (fun h => hnd1 (hasClique_mono hR_sub h))
    have hR_no_b23 : ∀ B ∈ R, b₂ B ≠ 3 := by
      intro B hB hB3
      have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
      have h1 := hb13 A hA hA1 B hBP hBA
      have h2 := hb23 B hBP hB3 A hA hBA.symm
      rw [hsym B hBP A hA] at h2
      exact hdne (h2.symm.trans h1)
    rw [← Finset.add_sum_erase _ _ hA]
    rcases hb2 A hA with hA2 | hA2 | hA2
    · have hwA : w44 (b₁ A) (b₂ A) = 17 := by simp [w44, hA1, hA2]
      let Y2 := R.filter fun B => b₂ B = 2
      have hY2_sub : Y2 ⊆ R := Finset.filter_subset _ _
      have hY2_d1_all : ∀ B ∈ Y2, ∀ C ∈ R, C ≠ B → q B C = d₁ := by
        intro B hB C hC hCB
        have hBR := (Finset.mem_filter.mp hB).1; have hB2 := (Finset.mem_filter.mp hB).2
        have hBP := (Finset.mem_erase.mp hBR).2; have hBA := (Finset.mem_erase.mp hBR).1
        have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
        rcases h2d B hBP C hCP hCB.symm with h | h
        · exact h
        · have hBA2 : q B A = d₂ := by rw [hsym B hBP A hA]; exact hb13 A hA hA1 B hBP hBA
          have hAC2 : q A C = d₂ := hb13 A hA hA1 C hCP hCA
          have := hb22t B hBP A hA C hCP hBA hCA.symm hCB.symm hBA2 hAC2 h
          omega
      have hY2_le3 : Y2.card ≤ 3 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSY, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ Y2.card)
        exact hnd1 ⟨S, hSY.trans (hY2_sub.trans hR_sub), hcard,
          fun u hu v hv huv => hY2_d1_all u (hSY hu) v (hY2_sub (hSY hv)) huv.symm⟩
      by_cases hY2_0 : Y2.card = 0
      · have hR_b21 : ∀ B ∈ R, b₂ B = 1 := by
          intro B hB
          rcases hb2 B (hR_sub hB) with h | h | h
          · exact h
          · exact absurd (Finset.mem_filter.mpr ⟨hB, h⟩)
              (Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp hY2_0) B)
          · exact absurd h (hR_no_b23 B hB)
        by_cases hB3 : ∃ B ∈ R, b₁ B = 3
        · rcases hB3 with ⟨B, hB, hB1⟩
          have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
          let R2 := R.erase B
          have hR2_d1 : ∀ C ∈ R2, ∀ D ∈ R2, C ≠ D → q C D = d₁ := by
            intro C hC D hD hCD
            have hCB := (Finset.mem_erase.mp hC).1; have hCR := (Finset.mem_erase.mp hC).2
            have hDB := (Finset.mem_erase.mp hD).1; have hDR := (Finset.mem_erase.mp hD).2
            have hCP := (Finset.mem_erase.mp hCR).2; have hCA := (Finset.mem_erase.mp hCR).1
            have hDP := (Finset.mem_erase.mp hDR).2; have hDA := (Finset.mem_erase.mp hDR).1
            rcases h2d C hCP D hDP hCD with h | h
            · exact h
            · exact absurd (hasClique_four hsym hA hBP hCP hDP hBA.symm hCA.symm hDA.symm
                hCB.symm hDB.symm hCD (hb13 A hA hA1 B hBP hBA) (hb13 A hA hA1 C hCP hCA)
                (hb13 A hA hA1 D hDP hDA) (hb13 B hBP hB1 C hCP hCB)
                (hb13 B hBP hB1 D hDP hDB) h) hnd2
          have hR2_le3 : R2.card ≤ 3 := by
            by_contra hgt; push Not at hgt
            obtain ⟨S, hSR2, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ R2.card)
            exact hnd1 ⟨S, hSR2.trans ((Finset.erase_subset B R).trans hR_sub), hcard,
              fun u hu v hv => hR2_d1 u (hSR2 hu) v (hSR2 hv)⟩
          rw [show P.erase A = R from rfl, ← Finset.add_sum_erase _ _ hB]
          have hwB : w44 (b₁ B) (b₂ B) = 17 := by simp [w44, hB1, hR_b21 B hB]
          by_cases hR2_le1 : R2.card ≤ 1
          · have hle17 : ∀ C ∈ R2, w44 (b₁ C) (b₂ C) ≤ 17 := by
              intro C hC
              have hCR := (Finset.mem_erase.mp hC).2
              have hC2 := hR_b21 C hCR
              rcases hb1 C (hR_sub hCR) with hC1 | hC1 | hC1 <;> simp [w44, hC1, hC2]
            have hs := Finset.sum_le_sum hle17
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
            rw [show R.erase B = R2 from rfl]
            omega
          · have hR2_no3 : ∀ C ∈ R2, b₁ C ≠ 3 := by
              intro C hC hC3
              obtain ⟨D, hD⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hC]; omega :
                0 < (R2.erase C).card)
              have hDC := (Finset.mem_erase.mp hD).1
              have hDR2 := (Finset.mem_erase.mp hD).2
              have hCP := hR_sub (Finset.mem_erase.mp hC).2
              have hDP := hR_sub (Finset.mem_erase.mp hDR2).2
              exact hdne ((hR2_d1 C hC D hDR2 hDC.symm).symm.trans (hb13 C hCP hC3 D hDP hDC))
            have hR2_2_le1 : (R2.filter fun C => b₁ C = 2).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun C hC D hD => ?_
              by_contra hCD
              have hCR2 := (Finset.mem_filter.mp hC).1; have hC1 := (Finset.mem_filter.mp hC).2
              have hDR2 := (Finset.mem_filter.mp hD).1; have hD1 := (Finset.mem_filter.mp hD).2
              have := hb12a C (hR_sub (Finset.mem_erase.mp hCR2).2)
                D (hR_sub (Finset.mem_erase.mp hDR2).2) hCD (hR2_d1 C hCR2 D hDR2 hCD) hC1
              omega
            have hsumR2 : (∑ C ∈ R2, w44 (b₁ C) (b₂ C)) =
                3 * R2.card + 5 * (R2.filter fun C => b₁ C = 2).card := by
              have hterm : ∀ C ∈ R2, w44 (b₁ C) (b₂ C) = 3 + (if b₁ C = 2 then 5 else 0) := by
                intro C hC
                have hCR := (Finset.mem_erase.mp hC).2
                have hC2 := hR_b21 C hCR
                have hC3 := hR2_no3 C hC
                rcases hb1 C (hR_sub hCR) with hC1 | hC1 | hC1
                · simp [w44, hC1, hC2]
                · simp [w44, hC1, hC2]
                · exact absurd hC1 hC3
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
                nsmul_eq_mul, Nat.cast_id, Finset.sum_ite,
                  Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, Nat.cast_id]
              ring
            rw [show R.erase B = R2 from rfl, hsumR2]
            omega
        · push Not at hB3
          let Z1 := R.filter fun B => b₁ B = 2
          have hZ1_d2 : ∀ B ∈ Z1, ∀ C ∈ Z1, B ≠ C → q B C = d₂ := by
            intro B hB C hC hBC
            have hBR := (Finset.mem_filter.mp hB).1; have hB1 := (Finset.mem_filter.mp hB).2
            have hCR := (Finset.mem_filter.mp hC).1; have hC1 := (Finset.mem_filter.mp hC).2
            rcases h2d B (hR_sub hBR) C (hR_sub hCR) hBC with h | h
            · have := hb12a B (hR_sub hBR) C (hR_sub hCR) hBC h hB1; omega
            · exact h
          have hZ1_le2 : Z1.card ≤ 2 := by
            by_contra hgt; push Not at hgt
            obtain ⟨S, hSZ, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Z1.card)
            exact hR_no_d2_3 ⟨S, hSZ.trans (Finset.filter_subset _ _), hcard,
              fun u hu v hv => hZ1_d2 u (hSZ hu) v (hSZ hv)⟩
          have hsumR : (∑ B ∈ R, w44 (b₁ B) (b₂ B)) = 3 * R.card + 5 * Z1.card := by
            have hterm : ∀ B ∈ R, w44 (b₁ B) (b₂ B) = 3 + (if b₁ B = 2 then 5 else 0) := by
              intro B hB
              have hB2 := hR_b21 B hB
              rcases hb1 B (hR_sub hB) with hB1 | hB1 | hB1
              · simp [w44, hB1, hB2]
              · simp [w44, hB1, hB2]
              · exact absurd hB1 (hB3 B hB)
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul, Nat.cast_id, Finset.sum_ite,
                Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, Nat.cast_id]
            ring
          rw [show P.erase A = R from rfl, hsumR]
          omega
      · by_cases hY2_1 : Y2.card = 1
        · obtain ⟨B, hY2eq⟩ := Finset.card_eq_one.mp hY2_1
          have hBY2 : B ∈ Y2 := hY2eq ▸ Finset.mem_singleton_self B
          have hBR := (Finset.mem_filter.mp hBY2).1; have hB2 := (Finset.mem_filter.mp hBY2).2
          have hBP := (Finset.mem_erase.mp hBR).2
          let R2 := R.erase B
          have hR2_sub : R2 ⊆ R := Finset.erase_subset B R
          have hR2_no_d1_3 : ¬ HasClique R2 q d₁ 3 := by
            rintro ⟨S, hSR2, hcard, hcol⟩
            have hBS : B ∉ S := fun h => (Finset.mem_erase.mp (hSR2 h)).1 rfl
            exact hnd1 (hasClique_insert hsym hBP (hSR2.trans (hR2_sub.trans hR_sub)) hBS hcard
              hcol (fun C hC => hY2_d1_all B hBY2 C (hR2_sub (hSR2 hC))
                (Finset.mem_erase.mp (hSR2 hC)).1))
          have hR2_le5 : R2.card ≤ 5 :=
            ramsey_three_three (fun u hu v hv => hsym u (hR_sub (hR2_sub hu))
              v (hR_sub (hR2_sub hv)))
              (fun u hu v hv => h2d u (hR_sub (hR2_sub hu)) v (hR_sub (hR2_sub hv)))
              hR2_no_d1_3 (fun h => hR_no_d2_3 (hasClique_mono hR2_sub h))
          have hR2_b21 : ∀ C ∈ R2, b₂ C = 1 := by
            intro C hC
            have hCR := hR2_sub hC; have hCB := (Finset.mem_erase.mp hC).1
            rcases hb2 C (hR_sub hCR) with h | h | h
            · exact h
            · have : C ∈ Y2 := Finset.mem_filter.mpr ⟨hCR, h⟩
              rw [hY2eq, Finset.mem_singleton] at this
              exact absurd this hCB
            · exact absurd h (hR_no_b23 C hCR)
          have hR2_no_b13 : ∀ C ∈ R2, b₁ C ≠ 3 := by
            intro C hC hC3
            have hCR := hR2_sub hC; have hCB := (Finset.mem_erase.mp hC).1
            have h1 := hY2_d1_all B hBY2 C hCR hCB
            have h2 := hb13 C (hR_sub hCR) hC3 B hBP hCB.symm
            rw [hsym C (hR_sub hCR) B hBP] at h2
            exact hdne (h1.symm.trans h2)
          rw [show P.erase A = R from rfl, ← Finset.add_sum_erase _ _ hBR,
            show R.erase B = R2 from rfl]
          rcases hb1 B hBP with hB1 | hB1 | hB1
          · have hwB : w44 (b₁ B) (b₂ B) = 8 := by simp [w44, hB1, hB2]
            let Z1 := R2.filter fun C => b₁ C = 2
            have hZ1_d2 : ∀ C ∈ Z1, ∀ D ∈ Z1, C ≠ D → q C D = d₂ := by
              intro C hC D hD hCD
              have hC' := Finset.mem_filter.mp hC; have hD' := Finset.mem_filter.mp hD
              rcases h2d C (hR_sub (hR2_sub hC'.1)) D (hR_sub (hR2_sub hD'.1)) hCD with h | h
              · have := hb12a C (hR_sub (hR2_sub hC'.1)) D (hR_sub (hR2_sub hD'.1)) hCD h hC'.2
                omega
              · exact h
            have hZ1_le2 : Z1.card ≤ 2 := by
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSZ, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Z1.card)
              exact hR_no_d2_3 ⟨S, hSZ.trans ((Finset.filter_subset _ _).trans hR2_sub), hcard,
                fun u hu v hv => hZ1_d2 u (hSZ hu) v (hSZ hv)⟩
            have hsumR2 : (∑ C ∈ R2, w44 (b₁ C) (b₂ C)) = 3 * R2.card + 5 * Z1.card := by
              have hterm : ∀ C ∈ R2, w44 (b₁ C) (b₂ C) = 3 + (if b₁ C = 2 then 5 else 0) := by
                intro C hC
                have hC2 := hR2_b21 C hC; have hC3 := hR2_no_b13 C hC
                rcases hb1 C (hR_sub (hR2_sub hC)) with hC1 | hC1 | hC1
                · simp [w44, hC1, hC2]
                · simp [w44, hC1, hC2]
                · exact absurd hC1 hC3
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
                nsmul_eq_mul, Nat.cast_id, Finset.sum_ite,
                  Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, Nat.cast_id]
              ring
            rw [hsumR2]
            omega
          · have hwB : w44 (b₁ B) (b₂ B) = 16 := by simp [w44, hB1, hB2]
            have hR2_d2 : ∀ C ∈ R2, ∀ D ∈ R2, C ≠ D → q C D = d₂ := by
              intro C hC D hD hCD
              have hCR := hR2_sub hC; have hDR := hR2_sub hD
              have hCB := (Finset.mem_erase.mp hC).1; have hDB := (Finset.mem_erase.mp hD).1
              rcases h2d C (hR_sub hCR) D (hR_sub hDR) hCD with h | h
              · have := hb12t B hBP C (hR_sub hCR) D (hR_sub hDR) hCB.symm hCD hDB.symm
                  (hY2_d1_all B hBY2 C hCR hCB) h (hY2_d1_all B hBY2 D hDR hDB)
                omega
              · exact h
            have hR2_le2 : R2.card ≤ 2 := by
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSR2, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ R2.card)
              exact hR_no_d2_3 ⟨S, hSR2.trans hR2_sub, hcard,
                fun u hu v hv => hR2_d2 u (hSR2 hu) v (hSR2 hv)⟩
            have hR2_w3 : ∀ C ∈ R2, w44 (b₁ C) (b₂ C) = 3 := by
              intro C hC
              have hCR := hR2_sub hC; have hCB := (Finset.mem_erase.mp hC).1
              have hC1 := hb12a B hBP C (hR_sub hCR) hCB.symm (hY2_d1_all B hBY2 C hCR hCB) hB1
              have hC2 := hR2_b21 C hC
              simp [w44, hC1, hC2]
            rw [Finset.sum_congr rfl hR2_w3, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            omega
          · have hR2_emp : R2.card = 0 := by
              refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun C hC => ?_)
              have hCR := hR2_sub hC; have hCB := (Finset.mem_erase.mp hC).1
              exact hdne ((hY2_d1_all B hBY2 C hCR hCB).symm.trans
                (hb13 B hBP hB1 C (hR_sub hCR) hCB))
            have hwB : w44 (b₁ B) (b₂ B) = 34 := by simp [w44, hB1, hB2]
            rw [Finset.card_eq_zero.mp hR2_emp, Finset.sum_empty]
            omega
        · have hY2_ge2 : 2 ≤ Y2.card := by omega
          obtain ⟨B1, hB1Y⟩ := Finset.card_pos.mp (by omega : 0 < Y2.card)
          obtain ⟨B2, hB2Y'⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hB1Y]; omega : 0 < (Y2.erase B1).card)
          have hB2B1 := (Finset.mem_erase.mp hB2Y').1
          have hB2Y := (Finset.mem_erase.mp hB2Y').2
          have hB1R := (Finset.mem_filter.mp hB1Y).1; have hB1P := (Finset.mem_erase.mp hB1R).2
          have hB2R := (Finset.mem_filter.mp hB2Y).1; have hB2P := (Finset.mem_erase.mp hB2R).2
          have hq12 := hY2_d1_all B1 hB1Y B2 hB2R hB2B1
          by_cases hY2_3 : Y2.card = 3
          · have hReqY : R = Y2 := by
              refine Finset.Subset.antisymm (fun C hCR => ?_) hY2_sub
              by_contra hCY
              exact hnd1 (hasClique_insert hsym (hR_sub hCR) (hY2_sub.trans hR_sub) hCY hY2_3
                (fun u hu v hv huv => hY2_d1_all u hu v (hY2_sub hv) huv.symm)
                (fun u hu => by
                  rw [hsym C (hR_sub hCR) u (hR_sub (hY2_sub hu))]
                  exact hY2_d1_all u hu C hCR (fun h => hCY (h ▸ hu))))
            have hY2_w8 : ∀ B ∈ Y2, w44 (b₁ B) (b₂ B) = 8 := by
              intro B hBY
              have hBR := (Finset.mem_filter.mp hBY).1; have hB2 := (Finset.mem_filter.mp hBY).2
              have hBP := (Finset.mem_erase.mp hBR).2
              obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hBY]; omega :
                0 < (Y2.erase B).card)
              obtain ⟨D, hD⟩ := Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem hC, Finset.card_erase_of_mem hBY]; omega :
                0 < ((Y2.erase B).erase C).card)
              have hCB := (Finset.mem_erase.mp hC).1; have hCY := (Finset.mem_erase.mp hC).2
              have hDC := (Finset.mem_erase.mp hD).1
              have hDB := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
              have hDY := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
              have hB1 := hb12t B hBP C (hR_sub (hY2_sub hCY)) D (hR_sub (hY2_sub hDY))
                hCB.symm hDC.symm hDB.symm (hY2_d1_all B hBY C (hY2_sub hCY) hCB)
                (hY2_d1_all C hCY D (hY2_sub hDY) hDC) (hY2_d1_all B hBY D (hY2_sub hDY) hDB)
              simp [w44, hB1, hB2]
            rw [show P.erase A = R from rfl, hReqY, Finset.sum_congr rfl hY2_w8, Finset.sum_const,
              nsmul_eq_mul, Nat.cast_id, hY2_3]
            omega
          · have hY2_2 : Y2.card = 2 := by omega
            have hY2eq : Y2 = {B1, B2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [Finset.card_pair hB2B1.symm]; omega)).symm
              intro Z hZ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
              rcases hZ with rfl | rfl <;> assumption
            let R2 := R \ Y2
            have hR2_d2 : ∀ C ∈ R2, ∀ D ∈ R2, C ≠ D → q C D = d₂ := by
              intro C hC D hD hCD
              have hCR := (Finset.mem_sdiff.mp hC).1; have hCY := (Finset.mem_sdiff.mp hC).2
              have hDR := (Finset.mem_sdiff.mp hD).1; have hDY := (Finset.mem_sdiff.mp hD).2
              have hCB1 : C ≠ B1 := fun h => hCY (h ▸ hB1Y)
              have hCB2 : C ≠ B2 := fun h => hCY (h ▸ hB2Y)
              have hDB1 : D ≠ B1 := fun h => hDY (h ▸ hB1Y)
              have hDB2 : D ≠ B2 := fun h => hDY (h ▸ hB2Y)
              rcases h2d C (hR_sub hCR) D (hR_sub hDR) hCD with h | h
              · exact absurd (hasClique_four hsym hB1P hB2P (hR_sub hCR) (hR_sub hDR) hB2B1.symm
                  hCB1.symm hDB1.symm hCB2.symm hDB2.symm hCD hq12
                  (hY2_d1_all B1 hB1Y C hCR hCB1) (hY2_d1_all B1 hB1Y D hDR hDB1)
                  (hY2_d1_all B2 hB2Y C hCR hCB2) (hY2_d1_all B2 hB2Y D hDR hDB2) h) hnd1
              · exact h
            have hR2_le2 : R2.card ≤ 2 := by
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSR2, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ R2.card)
              exact hR_no_d2_3 ⟨S, hSR2.trans Finset.sdiff_subset, hcard,
                fun u hu v hv => hR2_d2 u (hSR2 hu) v (hSR2 hv)⟩
            have hB12_no3 : b₁ B1 ≠ 3 ∧ b₁ B2 ≠ 3 := by
              constructor
              · intro h3
                exact hdne (hq12.symm.trans (hb13 B1 hB1P h3 B2 hB2P hB2B1))
              · intro h3
                have h21 : q B2 B1 = d₁ := by rw [hsym B2 hB2P B1 hB1P]; exact hq12
                exact hdne (h21.symm.trans (hb13 B2 hB2P h3 B1 hB1P hB2B1.symm))
            have hB12_not_both : ¬ (b₁ B1 = 2 ∧ b₁ B2 = 2) := by
              rintro ⟨h1, h2⟩
              have := hb12a B1 hB1P B2 hB2P hB2B1.symm hq12 h1; omega
            have hR2_w3 : ∀ C ∈ R2, w44 (b₁ C) (b₂ C) = 3 := by
              intro C hC
              have hCR := (Finset.mem_sdiff.mp hC).1; have hCY := (Finset.mem_sdiff.mp hC).2
              have hCB1 : C ≠ B1 := fun h => hCY (h ▸ hB1Y)
              have hCB2 : C ≠ B2 := fun h => hCY (h ▸ hB2Y)
              have hC1 : b₁ C = 1 := hb12t C (hR_sub hCR) B1 hB1P B2 hB2P hCB1 hB2B1.symm hCB2
                (by rw [hsym C (hR_sub hCR) B1 hB1P]; exact hY2_d1_all B1 hB1Y C hCR hCB1)
                hq12 (by rw [hsym C (hR_sub hCR) B2 hB2P]; exact hY2_d1_all B2 hB2Y C hCR hCB2)
              have hC2 : b₂ C = 1 := by
                rcases hb2 C (hR_sub hCR) with h | h | h
                · exact h
                · exact absurd (Finset.mem_filter.mpr ⟨hCR, h⟩) hCY
                · exact absurd h (hR_no_b23 C hCR)
              simp [w44, hC1, hC2]
            have hsum_split : (∑ B ∈ R, w44 (b₁ B) (b₂ B)) =
                (∑ B ∈ Y2, w44 (b₁ B) (b₂ B)) + (∑ C ∈ R2, w44 (b₁ C) (b₂ C)) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hY2_sub]
            rw [show P.erase A = R from rfl, hsum_split, hY2eq, Finset.sum_pair hB2B1.symm,
              Finset.sum_congr rfl hR2_w3, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hwA]
            have hB1_2 := (Finset.mem_filter.mp hB1Y).2
            have hB2_2 := (Finset.mem_filter.mp hB2Y).2
            rcases hb1 B1 hB1P with h1 | h1 | h1 <;> rcases hb1 B2 hB2P with h2 | h2 | h2 <;>
              simp [w44, h1, h2, hB1_2, hB2_2] at hB12_no3 hB12_not_both ⊢ <;> omega
    · have hwA : w44 (b₁ A) (b₂ A) = 34 := by simp [w44, hA1, hA2]
      have hR_b21 : ∀ B ∈ R, b₂ B = 1 := fun B hB =>
        hb22a A hA B (hR_sub hB) (Finset.mem_erase.mp hB).1.symm
          (hb13 A hA hA1 B (hR_sub hB) (Finset.mem_erase.mp hB).1) hA2
      have hR_d1 : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → q B C = d₁ := by
        intro B hB C hC hBC
        have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
        have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
        rcases h2d B hBP C hCP hBC with h | h
        · exact h
        · have := hb22t A hA B hBP C hCP hBA.symm hBC hCA.symm
            (hb13 A hA hA1 B hBP hBA) h (hb13 A hA hA1 C hCP hCA)
          omega
      have hR_le3 : R.card ≤ 3 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSR, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ R.card)
        exact hnd1 ⟨S, hSR.trans hR_sub, hcard, fun u hu v hv => hR_d1 u (hSR hu) v (hSR hv)⟩
      rw [show P.erase A = R from rfl]
      by_cases hR1 : R.card ≤ 1
      · have hle17 : ∀ B ∈ R, w44 (b₁ B) (b₂ B) ≤ 17 := by
          intro B hB
          have hB2 := hR_b21 B hB
          rcases hb1 B (hR_sub hB) with hB1 | hB1 | hB1 <;> simp [w44, hB1, hB2]
        have hs := Finset.sum_le_sum hle17
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
        omega
      · have hR_no3 : ∀ B ∈ R, b₁ B ≠ 3 := by
          intro B hB hB3
          obtain ⟨C, hC⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB]; omega :
            0 < (R.erase B).card)
          have hCB := (Finset.mem_erase.mp hC).1; have hCR := (Finset.mem_erase.mp hC).2
          exact hdne ((hR_d1 B hB C hCR hCB.symm).symm.trans
            (hb13 B (hR_sub hB) hB3 C (hR_sub hCR) hCB))
        have hR_2_le1 : (R.filter fun B => b₁ B = 2).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun B hB C hC => ?_
          by_contra hBC
          have hBR := (Finset.mem_filter.mp hB).1; have hB1 := (Finset.mem_filter.mp hB).2
          have hCR := (Finset.mem_filter.mp hC).1; have hC1 := (Finset.mem_filter.mp hC).2
          have := hb12a B (hR_sub hBR) C (hR_sub hCR) hBC (hR_d1 B hBR C hCR hBC) hB1
          omega
        have hsumR : (∑ B ∈ R, w44 (b₁ B) (b₂ B)) =
            3 * R.card + 5 * (R.filter fun B => b₁ B = 2).card := by
          have hterm : ∀ B ∈ R, w44 (b₁ B) (b₂ B) = 3 + (if b₁ B = 2 then 5 else 0) := by
            intro B hB
            have hB2 := hR_b21 B hB; have hB3 := hR_no3 B hB
            rcases hb1 B (hR_sub hB) with hB1 | hB1 | hB1
            · simp [w44, hB1, hB2]
            · simp [w44, hB1, hB2]
            · exact absurd hB1 hB3
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, Nat.cast_id, Finset.sum_ite,
              Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, Nat.cast_id]
          ring
        rw [hsumR]
        omega
    · exact absurd ⟨hA1, hA2⟩ (hno33d A hA)
  by_cases h3a : ∃ A ∈ P, a₁ A = 3
  · exact hcase3 c₁ c₂ a₁ a₂ hcne h2c hno1 hno2 ha1_rng ha2_rng ha1_3 ha2_3 ha1_2_adj ha2_2_adj
      ha1_2_tri ha2_2_tri h3a
  · by_cases h3b : ∃ A ∈ P, a₂ A = 3
    · have hw_sym : ∀ x y : ℕ, w44 x y = w44 y x := by
        intro x y; unfold w44; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun A _ => hw_sym (a₁ A) (a₂ A)]
      exact hcase3 c₂ c₁ a₂ a₁ hcne.symm (fun u hu v hv huv => (h2c u hu v hv huv).symm)
        hno2 hno1 ha2_rng ha1_rng ha2_3 ha1_3 ha2_2_adj ha1_2_adj ha2_2_tri ha1_2_tri h3b
    · push Not at h3a h3b
      let X1 := P.filter fun A => a₁ A = 2
      let X2 := P.filter fun A => a₂ A = 2
      have hX1_sub : X1 ⊆ P := Finset.filter_subset _ _
      have hX2_sub : X2 ⊆ P := Finset.filter_subset _ _
      have hX1_c2 : ∀ A ∈ X1, ∀ B ∈ X1, A ≠ B → q A B = c₂ := by
        intro A hA B hB hAB
        have hA' := Finset.mem_filter.mp hA; have hB' := Finset.mem_filter.mp hB
        rcases h2c A hA'.1 B hB'.1 hAB with h | h
        · have := ha1_2_adj A hA'.1 B hB'.1 hAB h hA'.2; omega
        · exact h
      have hX2_c1 : ∀ A ∈ X2, ∀ B ∈ X2, A ≠ B → q A B = c₁ := by
        intro A hA B hB hAB
        have hA' := Finset.mem_filter.mp hA; have hB' := Finset.mem_filter.mp hB
        rcases h2c A hA'.1 B hB'.1 hAB with h | h
        · exact h
        · have := ha2_2_adj A hA'.1 B hB'.1 hAB h hA'.2; omega
      have hX1_le3 : X1.card ≤ 3 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ X1.card)
        exact hno2 ⟨S, hSX.trans hX1_sub, hcard, fun u hu v hv => hX1_c2 u (hSX hu) v (hSX hv)⟩
      have hX2_le3 : X2.card ≤ 3 := by
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSX, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ X2.card)
        exact hno1 ⟨S, hSX.trans hX2_sub, hcard, fun u hu v hv => hX2_c1 u (hSX hu) v (hSX hv)⟩
      have hN1_c2 : ∀ A ∈ X1, ∀ B ∈ (P.erase A).filter (fun B => q A B = c₁),
          ∀ C ∈ (P.erase A).filter (fun B => q A B = c₁), B ≠ C → q B C = c₂ := by
        intro A hA B hB C hC hBC
        have hA' := Finset.mem_filter.mp hA
        have hB' := Finset.mem_filter.mp hB; have hC' := Finset.mem_filter.mp hC
        have hBA := (Finset.mem_erase.mp hB'.1).1; have hBP := (Finset.mem_erase.mp hB'.1).2
        have hCA := (Finset.mem_erase.mp hC'.1).1; have hCP := (Finset.mem_erase.mp hC'.1).2
        rcases h2c B hBP C hCP hBC with h | h
        · have := ha1_2_tri A hA'.1 B hBP C hCP hBA.symm hBC hCA.symm hB'.2 h hC'.2; omega
        · exact h
      have hN2_c1 : ∀ A ∈ X2, ∀ B ∈ (P.erase A).filter (fun B => q A B = c₂),
          ∀ C ∈ (P.erase A).filter (fun B => q A B = c₂), B ≠ C → q B C = c₁ := by
        intro A hA B hB C hC hBC
        have hA' := Finset.mem_filter.mp hA
        have hB' := Finset.mem_filter.mp hB; have hC' := Finset.mem_filter.mp hC
        have hBA := (Finset.mem_erase.mp hB'.1).1; have hBP := (Finset.mem_erase.mp hB'.1).2
        have hCA := (Finset.mem_erase.mp hC'.1).1; have hCP := (Finset.mem_erase.mp hC'.1).2
        rcases h2c B hBP C hCP hBC with h | h
        · exact h
        · have := ha2_2_tri A hA'.1 B hBP C hCP hBA.symm hBC hCA.symm hB'.2 h hC'.2; omega
      have hN1_le3 : ∀ A ∈ X1, ((P.erase A).filter fun B => q A B = c₁).card ≤ 3 := by
        intro A hA
        let N := (P.erase A).filter fun B => q A B = c₁
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSN, hcard⟩ := Finset.exists_subset_card_eq (by
          dsimp only [N]; omega : 4 ≤ N.card)
        exact hno2 ⟨S, hSN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset A P)),
          hcard, fun u hu v hv => hN1_c2 A hA u (hSN hu) v (hSN hv)⟩
      have hN2_le3 : ∀ A ∈ X2, ((P.erase A).filter fun B => q A B = c₂).card ≤ 3 := by
        intro A hA
        let N := (P.erase A).filter fun B => q A B = c₂
        by_contra hgt; push Not at hgt
        obtain ⟨S, hSN, hcard⟩ := Finset.exists_subset_card_eq (by
          dsimp only [N]; omega : 4 ≤ N.card)
        exact hno1 ⟨S, hSN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset A P)),
          hcard, fun u hu v hv => hN2_c1 A hA u (hSN hu) v (hSN hv)⟩
      have hP12_of_X1 : ∀ A ∈ X1, P.card ≤ 12 := by
        intro A hA
        have hAP := (Finset.mem_filter.mp hA).1
        let N1 := (P.erase A).filter fun B => q A B = c₁
        let N2 := (P.erase A).filter fun B => q A B ≠ c₁
        have hN2_sub : N2 ⊆ P := (Finset.filter_subset _ _).trans (Finset.erase_subset A P)
        have hN2_no3 : ¬ HasClique N2 q c₂ 3 := by
          rintro ⟨S, hSN, hcard, hcol⟩
          have hAS : A ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
          refine hno2 (hasClique_insert hsym hAP (hSN.trans hN2_sub) hAS hcard hcol fun B hB => ?_)
          have hB' := Finset.mem_filter.mp (hSN hB)
          rcases h2c A hAP B (hN2_sub (hSN hB)) (Finset.mem_erase.mp hB'.1).1.symm with h | h
          · exact absurd h hB'.2
          · exact h
        have hN2_le8 : N2.card ≤ 8 :=
          ramsey_three_four (fun u hu v hv => hsym u (hN2_sub hu) v (hN2_sub hv))
            (fun u hu v hv huv => (h2c u (hN2_sub hu) v (hN2_sub hv) huv).symm)
            hN2_no3 (fun h => hno1 (hasClique_mono hN2_sub h))
        have hN1_le := hN1_le3 A hA
        have hsp := Finset.card_filter_add_card_filter_not (s := P.erase A) (fun B => q A B = c₁)
        have hPe := Finset.card_erase_add_one hAP
        change ((P.erase A).filter fun B => ¬ q A B = c₁).card ≤ 8 at hN2_le8
        omega
      have hP12_of_X2 : ∀ A ∈ X2, P.card ≤ 12 := by
        intro A hA
        have hAP := (Finset.mem_filter.mp hA).1
        let N2 := (P.erase A).filter fun B => q A B = c₂
        let N1 := (P.erase A).filter fun B => q A B ≠ c₂
        have hN1_sub : N1 ⊆ P := (Finset.filter_subset _ _).trans (Finset.erase_subset A P)
        have hN1_no3 : ¬ HasClique N1 q c₁ 3 := by
          rintro ⟨S, hSN, hcard, hcol⟩
          have hAS : A ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN h)).1).1 rfl
          refine hno1 (hasClique_insert hsym hAP (hSN.trans hN1_sub) hAS hcard hcol fun B hB => ?_)
          have hB' := Finset.mem_filter.mp (hSN hB)
          rcases h2c A hAP B (hN1_sub (hSN hB)) (Finset.mem_erase.mp hB'.1).1.symm with h | h
          · exact h
          · exact absurd h hB'.2
        have hN1_le8 : N1.card ≤ 8 :=
          ramsey_three_four (fun u hu v hv => hsym u (hN1_sub hu) v (hN1_sub hv))
            (fun u hu v hv => h2c u (hN1_sub hu) v (hN1_sub hv))
            hN1_no3 (fun h => hno2 (hasClique_mono hN1_sub h))
        have hN2_le := hN2_le3 A hA
        have hsp := Finset.card_filter_add_card_filter_not (s := P.erase A) (fun B => q A B = c₂)
        have hPe := Finset.card_erase_add_one hAP
        change ((P.erase A).filter fun B => ¬ q A B = c₂).card ≤ 8 at hN1_le8
        omega
      have hsum_eq : (∑ A ∈ P, w44 (a₁ A) (a₂ A)) =
          3 * P.card + 5 * X1.card + 5 * X2.card + 3 * (X1 ∩ X2).card := by
        have hterm : ∀ A ∈ P, w44 (a₁ A) (a₂ A) =
            3 + (if a₁ A = 2 then 5 else 0) + (if a₂ A = 2 then 5 else 0) +
              (if a₁ A = 2 ∧ a₂ A = 2 then 3 else 0) := by
          intro A hA
          rcases ha1_rng A hA with h1 | h1 | h1 <;> rcases ha2_rng A hA with h2 | h2 | h2
          · simp [w44, h1, h2]
          · simp [w44, h1, h2]
          · exact absurd h2 (h3b A hA)
          · simp [w44, h1, h2]
          · simp [w44, h1, h2]
          · exact absurd h2 (h3b A hA)
          · exact absurd h1 (h3a A hA)
          · exact absurd h1 (h3a A hA)
          · exact absurd h1 (h3a A hA)
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        have h1 : (∑ A ∈ P, if a₁ A = 2 then 5 else 0) = 5 * X1.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Nat.cast_id]; ring
        have h2 : (∑ A ∈ P, if a₂ A = 2 then 5 else 0) = 5 * X2.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Nat.cast_id]; ring
        have h12 : (∑ A ∈ P, if a₁ A = 2 ∧ a₂ A = 2 then 3 else 0) = 3 * (X1 ∩ X2).card := by
          have hfeq : (P.filter fun A => a₁ A = 2 ∧ a₂ A = 2) = X1 ∩ X2 := by
            ext A; simp only [X1, X2, Finset.mem_filter, Finset.mem_inter]; tauto
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Nat.cast_id, hfeq]
          ring
        rw [h1, h2, h12]; ring
      rw [hsum_eq]
      by_cases hinter : (X1 ∩ X2).Nonempty
      · obtain ⟨v, hv⟩ := hinter
        have hv1 := (Finset.mem_inter.mp hv).1; have hv2 := (Finset.mem_inter.mp hv).2
        have hvP := (Finset.mem_filter.mp hv1).1
        have hI_le1 : (X1 ∩ X2).card ≤ 1 :=
          inter_card_le_one_of_opposite hcne.symm hX1_c2 hX2_c1
        let N1 := (P.erase v).filter fun B => q v B = c₁
        let N2 := (P.erase v).filter fun B => q v B = c₂
        have hP7 : P.card ≤ 7 := by
          have h1 := hN1_le3 v hv1; have h2 := hN2_le3 v hv2
          have heq : N2 = (P.erase v).filter fun B => ¬ q v B = c₁ := by
            ext B; simp only [N2, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hBv, hBP⟩, hc⟩; exact ⟨⟨hBv, hBP⟩, fun h => hcne (h.symm.trans hc)⟩
            · rintro ⟨⟨hBv, hBP⟩, hnc⟩
              rcases h2c v hvP B hBP hBv.symm with h | h
              · exact absurd h hnc
              · exact ⟨⟨hBv, hBP⟩, h⟩
          have hsp := Finset.card_filter_add_card_filter_not (s := P.erase v) (fun B => q v B = c₁)
          rw [← heq] at hsp
          dsimp only [N2] at hsp
          have hPe := Finset.card_erase_add_one hvP
          omega
        have hX1_le2 : X1.card ≤ 2 := by
          have hsub : X1.erase v ⊆ X1 ∩ N2 := by
            intro u hu
            have huv := (Finset.mem_erase.mp hu).1; have hu1 := (Finset.mem_erase.mp hu).2
            exact Finset.mem_inter.mpr ⟨hu1, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp hu1).1⟩,
               hX1_c2 v hv1 u hu1 huv.symm⟩⟩
          have hle1 : (X1 ∩ N2).card ≤ 1 :=
            inter_card_le_one_of_opposite hcne.symm hX1_c2 (hN2_c1 v hv2)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one hv1
          omega
        have hX2_le2 : X2.card ≤ 2 := by
          have hsub : X2.erase v ⊆ X2 ∩ N1 := by
            intro u hu
            have huv := (Finset.mem_erase.mp hu).1; have hu2 := (Finset.mem_erase.mp hu).2
            exact Finset.mem_inter.mpr ⟨hu2, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp hu2).1⟩,
               hX2_c1 v hv2 u hu2 huv.symm⟩⟩
          have hle1 : (X2 ∩ N1).card ≤ 1 :=
            inter_card_le_one_of_opposite hcne hX2_c1 (hN1_c2 v hv1)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one hv2
          omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hinter
        have hI0 : (X1 ∩ X2).card = 0 := by rw [hinter]; simp
        have hX12_disj : Disjoint X1 X2 := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        by_cases hsum3 : X1.card + X2.card ≤ 3
        · by_cases h0 : X1.card + X2.card = 0
          · omega
          · have hP12 : P.card ≤ 12 := by
              by_cases h1 : 0 < X1.card
              · obtain ⟨A, hA⟩ := Finset.card_pos.mp h1; exact hP12_of_X1 A hA
              · obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < X2.card); exact hP12_of_X2 A hA
            omega
        · have hX1_e1 : ∀ u ∈ X1, (X2.filter fun w => q u w = c₁).card ≤ 1 := by
            intro u hu
            have hsub : (X2.filter fun w => q u w = c₁) ⊆
                X2 ∩ ((P.erase u).filter fun w => q u w = c₁) := by
              intro w hw
              have hw' := Finset.mem_filter.mp hw
              have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hX12_disj hu (h ▸ hw'.1)
              exact Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hwu, (Finset.mem_filter.mp hw'.1).1⟩, hw'.2⟩⟩
            exact (Finset.card_le_card hsub).trans
              (inter_card_le_one_of_opposite hcne hX2_c1 (hN1_c2 u hu))
          have hX2_e2 : ∀ w ∈ X2, (X1.filter fun u => q w u = c₂).card ≤ 1 := by
            intro w hw
            have hsub : (X1.filter fun u => q w u = c₂) ⊆
                X1 ∩ ((P.erase w).filter fun u => q w u = c₂) := by
              intro u hu
              have hu' := Finset.mem_filter.mp hu
              have huw : u ≠ w := fun h => Finset.disjoint_left.mp hX12_disj hu'.1 (h ▸ hw)
              exact Finset.mem_inter.mpr ⟨hu'.1, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨huw, (Finset.mem_filter.mp hu'.1).1⟩, hu'.2⟩⟩
            exact (Finset.card_le_card hsub).trans
              (inter_card_le_one_of_opposite hcne.symm hX1_c2 (hN2_c1 w hw))
          have hprod_le : X1.card * X2.card ≤ X1.card + X2.card := by
            have htot : (∑ u ∈ X1, (X2.filter fun w => q u w = c₁).card) +
                (∑ w ∈ X2, (X1.filter fun u => q w u = c₂).card) = X1.card * X2.card := by
              have hswap : (∑ w ∈ X2, (X1.filter fun u => q w u = c₂).card) =
                  ∑ u ∈ X1, (X2.filter fun w => q u w = c₂).card := by
                simp only [Finset.card_filter]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
                rw [hsym w (hX2_sub hw) u (hX1_sub hu)]
              rw [hswap, ← Finset.sum_add_distrib]
              have hrow : ∀ u ∈ X1, (X2.filter fun w => q u w = c₁).card +
                  (X2.filter fun w => q u w = c₂).card = X2.card := by
                intro u hu
                have heq : (X2.filter fun w => q u w = c₂) =
                    (X2.filter fun w => ¬ q u w = c₁) := by
                  ext w; simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨hw, h2⟩; exact ⟨hw, fun h1 => hcne (h1.symm.trans h2)⟩
                  · rintro ⟨hw, h1⟩
                    have huw : u ≠ w := fun h => Finset.disjoint_left.mp hX12_disj hu (h ▸ hw)
                    rcases h2c u (hX1_sub hu) w (hX2_sub hw) huw with h | h
                    · exact absurd h h1
                    · exact ⟨hw, h⟩
                rw [heq, Finset.card_filter_add_card_filter_not]
              rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            have h1 := Finset.sum_le_sum hX1_e1
            have h2 := Finset.sum_le_sum hX2_e2
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h1 h2
            omega
          let R := P \ (X1 ∪ X2)
          have hPcard_R : P.card = R.card + X1.card + X2.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hX1_sub hX2_sub)
            rw [Finset.card_union_of_disjoint hX12_disj] at h1
            dsimp only [R]; omega
          have h31_bound : ∀ (Y Z : Finset α) (d₁ d₂ : β), d₁ ≠ d₂ →
              Y ⊆ P → Z ⊆ P → Disjoint Y Z → Y.card = 3 → Z.card = 1 →
              (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → q u v = d₂) →
              (∀ u ∈ Y, ∀ a ∈ (P.erase u).filter (fun x => q u x = d₁),
                ∀ b ∈ (P.erase u).filter (fun x => q u x = d₁), a ≠ b → q a b = d₂) →
              (∀ u ∈ Y, ((P.erase u).filter fun x => q u x = d₁).card ≤ 3) →
              (∀ w ∈ Z, ∀ a ∈ (P.erase w).filter (fun x => q w x = d₂),
                ∀ b ∈ (P.erase w).filter (fun x => q w x = d₂), a ≠ b → q a b = d₁) →
              (∀ w ∈ Z, (Y.filter fun u => q w u = d₂).card ≤ 1) →
              (∀ u ∈ P, ∀ v ∈ P, u ≠ v → q u v = d₁ ∨ q u v = d₂) →
              ¬ HasClique P q d₂ 4 → (P \ (Y ∪ Z)).card ≤ 5 := by
            intro Y Z d₁ d₂ hdne hYP hZP hYZ hY3 hZ1 hYd2 hN1d2 hN1le hN2d1 hZe2 h2d hnd2
            obtain ⟨w, hZeq⟩ := Finset.card_eq_one.mp hZ1
            have hwZ : w ∈ Z := hZeq ▸ Finset.mem_singleton_self w
            have hwP : w ∈ P := hZP hwZ
            have hY_w1 : 2 ≤ (Y.filter fun u => q w u = d₁).card := by
              have h1 := hZe2 w hwZ
              have heq : (Y.filter fun u => q w u = d₁) = (Y.filter fun u => ¬ q w u = d₂) := by
                ext u; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hu, hd1⟩; exact ⟨hu, fun hd2 => hdne (hd1.symm.trans hd2)⟩
                · rintro ⟨hu, hnd2⟩
                  have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hYZ hu (h ▸ hwZ)
                  rcases h2d w hwP u (hYP hu) hwu with h | h
                  · exact ⟨hu, h⟩
                  · exact absurd h hnd2
              have hsp := Finset.card_filter_add_card_filter_not (s := Y) (fun u => q w u = d₂)
              rw [← heq] at hsp; omega
            obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp
              (by omega : 0 < (Y.filter fun u => q w u = d₁).card)
            obtain ⟨u2, hu2f'⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hu1f]; omega :
              0 < ((Y.filter fun u => q w u = d₁).erase u1).card)
            have hu21 := (Finset.mem_erase.mp hu2f').1
            have hu2f := (Finset.mem_erase.mp hu2f').2
            have hu1Y := (Finset.mem_filter.mp hu1f).1; have hwu1 := (Finset.mem_filter.mp hu1f).2
            have hu2Y := (Finset.mem_filter.mp hu2f).1; have hwu2 := (Finset.mem_filter.mp hu2f).2
            obtain ⟨u3, hu3Y'⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu21, hu2Y⟩),
                Finset.card_erase_of_mem hu1Y]; omega :
              0 < ((Y.erase u1).erase u2).card)
            have hu32 := (Finset.mem_erase.mp hu3Y').1
            have hu31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3Y').2).1
            have hu3Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3Y').2).2
            have hYeq : Y = {u1, u2, u3} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [Finset.card_insert_of_notMem (by simp [hu21.symm, hu31.symm]),
                  Finset.card_pair hu32.symm]; omega)).symm
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl <;> assumption
            let S1 := (P \ (Y ∪ Z)).filter fun r => q u1 r = d₁
            let S2 := (P \ (Y ∪ Z)).filter fun r => q u2 r = d₁
            let S3 := (P \ (Y ∪ Z)).filter fun r => q u3 r = d₁
            have hcov : P \ (Y ∪ Z) ⊆ S1 ∪ S2 ∪ S3 := by
              intro r hr
              have hrP := (Finset.mem_sdiff.mp hr).1
              have hrnot := (Finset.mem_sdiff.mp hr).2
              have hrY : r ∉ Y := fun h => hrnot (Finset.mem_union_left _ h)
              have hru1 : r ≠ u1 := fun h => hrY (h ▸ hu1Y)
              have hru2 : r ≠ u2 := fun h => hrY (h ▸ hu2Y)
              have hru3 : r ≠ u3 := fun h => hrY (h ▸ hu3Y)
              rcases h2d u1 (hYP hu1Y) r hrP hru1.symm with h1 | h1
              · exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1⟩))
              · rcases h2d u2 (hYP hu2Y) r hrP hru2.symm with h2 | h2
                · exact Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h2⟩))
                · rcases h2d u3 (hYP hu3Y) r hrP hru3.symm with h3 | h3
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h3⟩)
                  · exfalso
                    refine hnd2 (hasClique_insert hsym hrP hYP hrY hY3 hYd2 fun u hu => ?_)
                    rw [hYeq] at hu
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with hu | hu | hu
                    · rw [hu, hsym r hrP u1 (hYP hu1Y)]; exact h1
                    · rw [hu, hsym r hrP u2 (hYP hu2Y)]; exact h2
                    · rw [hu, hsym r hrP u3 (hYP hu3Y)]; exact h3
            have hS_le1 : ∀ u ∈ Y, q w u = d₁ →
                ((P \ (Y ∪ Z)).filter fun r => q u r = d₁).card ≤ 1 := by
              intro u huY hwu
              have hwu_ne : w ≠ u := fun h => Finset.disjoint_left.mp hYZ huY (h ▸ hwZ)
              have hwN1 : w ∈ (P.erase u).filter (fun x => q u x = d₁) :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu_ne, hwP⟩,
                  by rw [hsym u (hYP huY) w hwP]; exact hwu⟩
              have hsub : ((P \ (Y ∪ Z)).filter fun r => q u r = d₁) ⊆
                  ((P.erase u).filter fun x => q u x = d₁) ∩
                  ((P.erase w).filter fun x => q w x = d₂) := by
                intro r hr
                have hr' := Finset.mem_filter.mp hr
                have hrP := (Finset.mem_sdiff.mp hr'.1).1
                have hrnot := (Finset.mem_sdiff.mp hr'.1).2
                have hru : r ≠ u := fun h => hrnot (Finset.mem_union_left _ (h ▸ huY))
                have hrw : r ≠ w := fun h => hrnot (Finset.mem_union_right _ (h ▸ hwZ))
                have hrN1 : r ∈ (P.erase u).filter (fun x => q u x = d₁) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hru, hrP⟩, hr'.2⟩
                have hwr2 : q w r = d₂ := hN1d2 u huY w hwN1 r hrN1 hrw.symm
                exact Finset.mem_inter.mpr ⟨hrN1,
                  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrw, hrP⟩, hwr2⟩⟩
              exact (Finset.card_le_card hsub).trans
                (inter_card_le_one_of_opposite hdne.symm (hN1d2 u huY) (hN2d1 w hwZ))
            have hS1_le1 := hS_le1 u1 hu1Y hwu1
            have hS2_le1 := hS_le1 u2 hu2Y hwu2
            have hS3_le3 : S3.card ≤ 3 := by
              have hsub : S3 ⊆ (P.erase u3).filter fun x => q u3 x = d₁ := by
                intro r hr
                have hr' := Finset.mem_filter.mp hr
                have hrP := (Finset.mem_sdiff.mp hr'.1).1
                have hru3 : r ≠ u3 := fun h =>
                  (Finset.mem_sdiff.mp hr'.1).2 (Finset.mem_union_left _ (h ▸ hu3Y))
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hru3, hrP⟩, hr'.2⟩
              exact (Finset.card_le_card hsub).trans (hN1le u3 hu3Y)
            calc (P \ (Y ∪ Z)).card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hcov
              _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
              _ ≤ S1.card + S2.card + S3.card := by
                have := Finset.card_union_le S1 S2; omega
              _ ≤ 5 := by dsimp only [S1, S2]; omega
          by_cases h31 : X1.card = 3 ∧ X2.card = 1
          · have hR5 := h31_bound X1 X2 c₁ c₂ hcne hX1_sub hX2_sub hX12_disj h31.1 h31.2
              hX1_c2 hN1_c2 hN1_le3 hN2_c1 hX2_e2 h2c hno2
            dsimp only [R] at hPcard_R; omega
          · by_cases h13 : X1.card = 1 ∧ X2.card = 3
            · have hR5 : (P \ (X2 ∪ X1)).card ≤ 5 :=
                h31_bound X2 X1 c₂ c₁ hcne.symm hX2_sub hX1_sub hX12_disj.symm h13.2 h13.1
                  hX2_c1 hN2_c1 hN2_le3 hN1_c2 hX1_e1
                  (fun u hu v hv huv => (h2c u hu v hv huv).symm) hno1
              rw [Finset.union_comm] at hR5
              dsimp only [R] at hPcard_R; omega
            · have h22 : X1.card = 2 ∧ X2.card = 2 := by
                have ha : X1.card = 1 ∨ X1.card = 2 ∨ X1.card = 3 := by omega
                have hb : X2.card = 1 ∨ X2.card = 2 ∨ X2.card = 3 := by omega
                rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
                  simp [ha, hb] at hprod_le hsum3 h31 h13 ⊢
              obtain ⟨u1, u2, hu12, hX1eq⟩ := Finset.card_eq_two.mp h22.1
              obtain ⟨w1, w2, hw12, hX2eq⟩ := Finset.card_eq_two.mp h22.2
              have hu1X : u1 ∈ X1 := hX1eq ▸ by simp
              have hu2X : u2 ∈ X1 := hX1eq ▸ by simp
              have hw1X : w1 ∈ X2 := hX2eq ▸ by simp
              have hw2X : w2 ∈ X2 := hX2eq ▸ by simp
              have hu1P := hX1_sub hu1X; have hu2P := hX1_sub hu2X
              have hw1P := hX2_sub hw1X; have hw2P := hX2_sub hw2X
              have hne_uw : ∀ u ∈ X1, ∀ w ∈ X2, u ≠ w :=
                fun u hu w hw h => Finset.disjoint_left.mp hX12_disj hu (h ▸ hw)
              have hmatch : (q u1 w1 = c₁ ∧ q u1 w2 = c₂ ∧ q u2 w1 = c₂ ∧ q u2 w2 = c₁) ∨
                  (q u1 w2 = c₁ ∧ q u1 w1 = c₂ ∧ q u2 w2 = c₂ ∧ q u2 w1 = c₁) := by
                have he1 : ∀ u ∈ X1, ¬ (q u w1 = c₁ ∧ q u w2 = c₁) := by
                  intro u hu ⟨h1, h2⟩
                  have hsub : ({w1, w2} : Finset α) ⊆ X2.filter fun w => q u w = c₁ := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with hw | hw
                    · rw [hw]; exact Finset.mem_filter.mpr ⟨hw1X, h1⟩
                    · rw [hw]; exact Finset.mem_filter.mpr ⟨hw2X, h2⟩
                  have := (Finset.card_pair hw12).symm.trans_le
                    ((Finset.card_le_card hsub).trans (hX1_e1 u hu))
                  omega
                have he2 : ∀ w ∈ X2, ¬ (q u1 w = c₂ ∧ q u2 w = c₂) := by
                  intro w hw ⟨h1, h2⟩
                  have hsub : ({u1, u2} : Finset α) ⊆ X1.filter fun u => q w u = c₂ := by
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with hu | hu
                    · rw [hu]
                      exact Finset.mem_filter.mpr
                        ⟨hu1X, by rw [hsym w (hX2_sub hw) u1 hu1P]; exact h1⟩
                    · rw [hu]
                      exact Finset.mem_filter.mpr
                        ⟨hu2X, by rw [hsym w (hX2_sub hw) u2 hu2P]; exact h2⟩
                  have := (Finset.card_pair hu12).symm.trans_le
                    ((Finset.card_le_card hsub).trans (hX2_e2 w hw))
                  omega
                have h11 := h2c u1 hu1P w1 hw1P (hne_uw u1 hu1X w1 hw1X)
                have h12 := h2c u1 hu1P w2 hw2P (hne_uw u1 hu1X w2 hw2X)
                have h21 := h2c u2 hu2P w1 hw1P (hne_uw u2 hu2X w1 hw1X)
                have h22 := h2c u2 hu2P w2 hw2P (hne_uw u2 hu2X w2 hw2X)
                have ha1 := he1 u1 hu1X; have ha2 := he1 u2 hu2X
                have hb1 := he2 w1 hw1X; have hb2 := he2 w2 hw2X
                rcases h11 with h11 | h11
                · rcases h12 with h12 | h12
                  · exact absurd ⟨h11, h12⟩ ha1
                  · rcases h22 with h22 | h22
                    · rcases h21 with h21 | h21
                      · exact absurd ⟨h21, h22⟩ ha2
                      · exact Or.inl ⟨h11, h12, h21, h22⟩
                    · exact absurd ⟨h12, h22⟩ hb2
                · rcases h21 with h21 | h21
                  · rcases h12 with h12 | h12
                    · rcases h22 with h22 | h22
                      · exact absurd ⟨h21, h22⟩ ha2
                      · exact Or.inr ⟨h12, h11, h22, h21⟩
                    · rcases h22 with h22 | h22
                      · exact absurd ⟨h21, h22⟩ ha2
                      · exact absurd ⟨h12, h22⟩ hb2
                  · exact absurd ⟨h11, h21⟩ hb1
              have hR_le2_of : ∀ a b : α, a ∈ X2 → b ∈ X2 → a ≠ b →
                  q u1 a = c₁ → q u1 b = c₂ → q u2 a = c₂ → q u2 b = c₁ → R.card ≤ 2 := by
                intro a b haX hbX hab h1a h1b h2a h2b
                have haP := hX2_sub haX; have hbP := hX2_sub hbX
                let R1 := R.filter fun r => q u1 r = c₁
                let R2 := R.filter fun r => q u1 r = c₂
                have hR1_le1 : R1.card ≤ 1 := by
                  have haN1 : a ∈ (P.erase u1).filter (fun x => q u1 x = c₁) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                      ⟨(hne_uw u1 hu1X a haX).symm, haP⟩, h1a⟩
                  have hsub : R1 ⊆ ((P.erase u1).filter fun x => q u1 x = c₁) ∩
                      ((P.erase a).filter fun x => q a x = c₂) := by
                    intro r hr
                    have hr' := Finset.mem_filter.mp hr
                    have hrP := (Finset.mem_sdiff.mp hr'.1).1
                    have hrnot := (Finset.mem_sdiff.mp hr'.1).2
                    have hru1 : r ≠ u1 := fun h => hrnot (Finset.mem_union_left _ (h ▸ hu1X))
                    have hra : r ≠ a := fun h => hrnot (Finset.mem_union_right _ (h ▸ haX))
                    have hrN1 : r ∈ (P.erase u1).filter (fun x => q u1 x = c₁) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hru1, hrP⟩, hr'.2⟩
                    have har2 : q a r = c₂ := hN1_c2 u1 hu1X a haN1 r hrN1 hra.symm
                    exact Finset.mem_inter.mpr ⟨hrN1,
                      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hra, hrP⟩, har2⟩⟩
                  exact (Finset.card_le_card hsub).trans
                    (inter_card_le_one_of_opposite hcne.symm (hN1_c2 u1 hu1X) (hN2_c1 a haX))
                have hR2_le1 : R2.card ≤ 1 := by
                  have hu1N2 : u1 ∈ (P.erase b).filter (fun x => q b x = c₂) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                      ⟨hne_uw u1 hu1X b hbX, hu1P⟩, by rw [hsym b hbP u1 hu1P]; exact h1b⟩
                  have hbN1 : b ∈ (P.erase u2).filter (fun x => q u2 x = c₁) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                      ⟨(hne_uw u2 hu2X b hbX).symm, hbP⟩, h2b⟩
                  have hu2N2 : u2 ∈ (P.erase a).filter (fun x => q a x = c₂) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                      ⟨hne_uw u2 hu2X a haX, hu2P⟩, by rw [hsym a haP u2 hu2P]; exact h2a⟩
                  have hR2_props : ∀ r ∈ R2,
                      q u1 r = c₂ ∧ q u2 r = c₂ ∧ q a r = c₁ ∧ q b r = c₁ := by
                    intro r hr
                    have hr' := Finset.mem_filter.mp hr
                    have hrP := (Finset.mem_sdiff.mp hr'.1).1
                    have hrnot := (Finset.mem_sdiff.mp hr'.1).2
                    have hru1 : r ≠ u1 := fun h => hrnot (Finset.mem_union_left _ (h ▸ hu1X))
                    have hru2 : r ≠ u2 := fun h => hrnot (Finset.mem_union_left _ (h ▸ hu2X))
                    have hra : r ≠ a := fun h => hrnot (Finset.mem_union_right _ (h ▸ haX))
                    have hrb : r ≠ b := fun h => hrnot (Finset.mem_union_right _ (h ▸ hbX))
                    have hbr1 : q b r = c₁ := by
                      rcases h2c b hbP r hrP hrb.symm with h | h
                      · exact h
                      · have hrN2 : r ∈ (P.erase b).filter (fun x => q b x = c₂) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrb, hrP⟩, h⟩
                        exact absurd ((hN2_c1 b hbX u1 hu1N2 r hrN2 hru1.symm).symm.trans
                          hr'.2) hcne
                    have hu2r2 : q u2 r = c₂ := by
                      rcases h2c u2 hu2P r hrP hru2.symm with h | h
                      · have hrN1 : r ∈ (P.erase u2).filter (fun x => q u2 x = c₁) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hru2, hrP⟩, h⟩
                        exact absurd (hbr1.symm.trans (hN1_c2 u2 hu2X b hbN1 r hrN1 hrb.symm)) hcne
                      · exact h
                    have har1 : q a r = c₁ := by
                      rcases h2c a haP r hrP hra.symm with h | h
                      · exact h
                      · have hrN2 : r ∈ (P.erase a).filter (fun x => q a x = c₂) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hra, hrP⟩, h⟩
                        exact absurd ((hN2_c1 a haX u2 hu2N2 r hrN2 hru2.symm).symm.trans
                          hu2r2) hcne
                    exact ⟨hr'.2, hu2r2, har1, hbr1⟩
                  refine Finset.card_le_one.mpr fun r1 hr1 r2 hr2 => ?_
                  by_contra hr12
                  have hr1P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr1).1).1
                  have hr2P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr2).1).1
                  have hr1n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr1).1).2
                  have hr2n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr2).1).2
                  obtain ⟨h1_u1, h1_u2, h1_a, h1_b⟩ := hR2_props r1 hr1
                  obtain ⟨h2_u1, h2_u2, h2_a, h2_b⟩ := hR2_props r2 hr2
                  rcases h2c r1 hr1P r2 hr2P hr12 with h12c | h12c
                  · have hra1 : a ≠ r1 := fun h => hr1n (Finset.mem_union_right _ (h ▸ haX))
                    have hra2 : a ≠ r2 := fun h => hr2n (Finset.mem_union_right _ (h ▸ haX))
                    have hrb1 : b ≠ r1 := fun h => hr1n (Finset.mem_union_right _ (h ▸ hbX))
                    have hrb2 : b ≠ r2 := fun h => hr2n (Finset.mem_union_right _ (h ▸ hbX))
                    exact hno1 (hasClique_four hsym haP hbP hr1P hr2P hab hra1 hra2 hrb1 hrb2 hr12
                      (hX2_c1 a haX b hbX hab) h1_a h2_a h1_b h2_b h12c)
                  · have hru11 : u1 ≠ r1 := fun h => hr1n (Finset.mem_union_left _ (h ▸ hu1X))
                    have hru12 : u1 ≠ r2 := fun h => hr2n (Finset.mem_union_left _ (h ▸ hu1X))
                    have hru21 : u2 ≠ r1 := fun h => hr1n (Finset.mem_union_left _ (h ▸ hu2X))
                    have hru22 : u2 ≠ r2 := fun h => hr2n (Finset.mem_union_left _ (h ▸ hu2X))
                    exact hno2 (hasClique_four hsym hu1P hu2P hr1P hr2P hu12 hru11 hru12 hru21
                      hru22 hr12 (hX1_c2 u1 hu1X u2 hu2X hu12) h1_u1 h2_u1 h1_u2 h2_u2 h12c)
                have hRsplit : R.card = R1.card + R2.card := by
                  have heq : R2 = R.filter fun r => ¬ q u1 r = c₁ := by
                    ext r; simp only [R2, Finset.mem_filter]
                    constructor
                    · rintro ⟨hr, h2⟩; exact ⟨hr, fun h1 => hcne (h1.symm.trans h2)⟩
                    · rintro ⟨hr, h1⟩
                      have hrP := (Finset.mem_sdiff.mp hr).1
                      have hru1 : r ≠ u1 := fun h =>
                        (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (h ▸ hu1X))
                      rcases h2c u1 hu1P r hrP hru1.symm with h | h
                      · exact absurd h h1
                      · exact ⟨hr, h⟩
                  rw [heq, Finset.card_filter_add_card_filter_not]
                omega
              have hR_le2 : R.card ≤ 2 := by
                rcases hmatch with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
                · exact hR_le2_of w1 w2 hw1X hw2X hw12 h1 h2 h3 h4
                · exact hR_le2_of w2 w1 hw2X hw1X hw12.symm h1 h2 h3 h4
              omega

private def M3 (u : ℕ) : ℕ :=
  if u % 2 = 0 then 5 ^ (u / 2) else 2 * 5 ^ (u / 2)

private def M (s t : ℕ) : ℕ :=
  if t % 2 = 0 then M3 s * 17 ^ (t / 2)
  else if s = 0 then 3 * 17 ^ (t / 2)
  else 8 * M3 (s - 1) * 17 ^ (t / 2)

private lemma M3_pos (u : ℕ) : 1 ≤ M3 u := by
  unfold M3
  have hp : 1 ≤ 5 ^ (u / 2) := Nat.one_le_pow _ _ (by omega)
  split_ifs <;> omega

private lemma M3_step_le (u : ℕ) : 2 * M3 u ≤ M3 (u + 1) := by
  unfold M3
  by_cases h : u % 2 = 0
  · have h1 : (u + 1) % 2 ≠ 0 := by omega
    have hd : (u + 1) / 2 = u / 2 := by omega
    simp [h, h1, hd]
  · have h1 : (u + 1) % 2 = 0 := by omega
    have hd : (u + 1) / 2 = u / 2 + 1 := by omega
    simp [h, h1, hd, pow_succ]
    omega

private lemma M3_step_upper (u : ℕ) : 2 * M3 (u + 1) ≤ 5 * M3 u := by
  unfold M3
  by_cases h : u % 2 = 0
  · have h1 : (u + 1) % 2 ≠ 0 := by omega
    have hd : (u + 1) / 2 = u / 2 := by omega
    simp [h, h1, hd]; omega
  · have h1 : (u + 1) % 2 = 0 := by omega
    have hd : (u + 1) / 2 = u / 2 + 1 := by omega
    simp [h, h1, hd, pow_succ]; omega

private lemma M3_add_two (u : ℕ) : M3 (u + 2) = 5 * M3 u := by
  unfold M3
  have hm : (u + 2) % 2 = u % 2 := by omega
  have hd : (u + 2) / 2 = u / 2 + 1 := by omega
  rw [hm, hd, pow_succ]
  split_ifs <;> ring

private lemma M_pos (s t : ℕ) : 1 ≤ M s t := by
  unfold M
  have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
  have h3 := M3_pos s
  have h3' := M3_pos (s - 1)
  split_ifs <;> nlinarith

private lemma M_add_two_t (s t : ℕ) : M s (t + 2) = 17 * M s t := by
  unfold M
  have hm : (t + 2) % 2 = t % 2 := by omega
  have hd : (t + 2) / 2 = t / 2 + 1 := by omega
  rw [hm, hd, pow_succ]
  split_ifs <;> ring

private lemma M_two_s (s t : ℕ) (hs : 1 ≤ s) : 2 * M (s - 1) t ≤ M s t := by
  unfold M
  have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
  by_cases ht : t % 2 = 0
  · simp only [ht, ↓reduceIte]
    have hstep := M3_step_le (s - 1)
    rw [show s - 1 + 1 = s by omega] at hstep
    nlinarith
  · simp only [ht, ↓reduceIte, show s ≠ 0 by omega]
    by_cases hs1 : s = 1
    · subst hs1; simp [M3]; omega
    · simp only [show s - 1 ≠ 0 by omega, ↓reduceIte]
      have hstep := M3_step_le (s - 2)
      rw [show s - 2 + 1 = s - 1 by omega] at hstep
      have hsub : s - 1 - 1 = s - 2 := by omega
      rw [hsub]
      nlinarith

private lemma M_three_t (s t : ℕ) (ht : 1 ≤ t) : 3 * M s (t - 1) ≤ M s t := by
  unfold M
  by_cases hte : t % 2 = 0
  · have hto : (t - 1) % 2 ≠ 0 := by omega
    have hd : t / 2 = (t - 1) / 2 + 1 := by omega
    simp only [hte, hto, ↓reduceIte, hd, pow_succ]
    by_cases hs0 : s = 0
    · subst hs0; simp [M3]; omega
    · simp only [hs0, ↓reduceIte]
      have hstep := M3_step_le (s - 1)
      rw [show s - 1 + 1 = s by omega] at hstep
      have h17 : 1 ≤ 17 ^ ((t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
  · have hte' : (t - 1) % 2 = 0 := by omega
    have hd : (t - 1) / 2 = t / 2 := by omega
    simp only [hte, hte', hd, ↓reduceIte]
    by_cases hs0 : s = 0
    · subst hs0; simp [M3]
    · simp only [hs0, ↓reduceIte]
      have hup := M3_step_upper (s - 1)
      rw [show s - 1 + 1 = s by omega] at hup
      have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith

private lemma M_downgrade_t (s t : ℕ) (ht : 1 ≤ t) :
    M (s + 1) (t - 1) + M s (t - 1) ≤ M s t := by
  unfold M
  by_cases hte : t % 2 = 0
  · have hto : (t - 1) % 2 ≠ 0 := by omega
    have hd : t / 2 = (t - 1) / 2 + 1 := by omega
    simp only [hte, hto, ↓reduceIte, hd, pow_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    by_cases hs0 : s = 0
    · subst hs0; simp [M3]; omega
    · simp only [hs0, ↓reduceIte]
      have hstep := M3_step_le (s - 1)
      rw [show s - 1 + 1 = s by omega] at hstep
      have h17 : 1 ≤ 17 ^ ((t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
  · have hte' : (t - 1) % 2 = 0 := by omega
    have hd : (t - 1) / 2 = t / 2 := by omega
    simp only [hte, hte', hd, ↓reduceIte]
    by_cases hs0 : s = 0
    · subst hs0; simp [M3]; ring_nf; omega
    · simp only [hs0, ↓reduceIte]
      have h2 := M3_add_two (s - 1)
      rw [show s - 1 + 2 = s + 1 by omega] at h2
      have hup := M3_step_upper (s - 1)
      rw [show s - 1 + 1 = s by omega] at hup
      have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith

private lemma M_five_s2 (s t : ℕ) (hs : 2 ≤ s) : 5 * M (s - 2) t ≤ M s t := by
  unfold M
  by_cases ht : t % 2 = 0
  · simp only [ht, ↓reduceIte]
    have h := M3_add_two (s - 2)
    rw [show s - 2 + 2 = s by omega] at h
    rw [h]; nlinarith
  · simp only [ht, ↓reduceIte, show s ≠ 0 by omega]
    by_cases hs2 : s = 2
    · subst hs2; simp [M3]; omega
    · simp only [show s - 2 ≠ 0 by omega, ↓reduceIte]
      have h := M3_add_two (s - 3)
      rw [show s - 3 + 2 = s - 1 by omega] at h
      rw [show s - 2 - 1 = s - 3 by omega, h]
      nlinarith

private lemma M_33_mix (s t : ℕ) (hs : 2 ≤ s) : M (s - 1) t + 2 * M (s - 2) t ≤ M s t := by
  have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
  unfold M
  by_cases ht : t % 2 = 0
  · simp only [ht, ↓reduceIte]
    have hu := M3_step_upper (s - 2)
    rw [show s - 2 + 1 = s - 1 by omega] at hu
    have h2 := M3_add_two (s - 2)
    rw [show s - 2 + 2 = s by omega] at h2
    nlinarith
  · simp only [ht, ↓reduceIte, show s ≠ 0 by omega, show s - 1 ≠ 0 by omega]
    by_cases hs2 : s = 2
    · subst hs2; simp [M3]; nlinarith
    · simp only [show s - 2 ≠ 0 by omega, ↓reduceIte]
      have hu := M3_step_upper (s - 3)
      rw [show s - 3 + 1 = s - 2 by omega] at hu
      have h2 := M3_add_two (s - 3)
      rw [show s - 3 + 2 = s - 1 by omega] at h2
      rw [show s - 1 - 1 = s - 2 by omega, show s - 2 - 1 = s - 3 by omega]
      nlinarith

private lemma M_w34_bounds (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    16 * M (s - 1) (t - 1) ≤ 2 * M s t ∧
    16 * M s (t - 1) ≤ 5 * M s t ∧
    16 * M (s - 1) t ≤ 8 * M s t ∧
    16 * M (s + 1) (t - 1) ≤ 10 * M s t := by
  have h17 : 1 ≤ 17 ^ (t / 2) := Nat.one_le_pow _ _ (by omega)
  have h3_1 := M3_step_le (s - 1); rw [show s - 1 + 1 = s by omega] at h3_1
  have h3_u := M3_step_upper (s - 1); rw [show s - 1 + 1 = s by omega] at h3_u
  have h3_2 := M3_add_two (s - 1); rw [show s - 1 + 2 = s + 1 by omega] at h3_2
  have htwo := M_two_s s t hs
  refine ⟨?_, ?_, by omega, ?_⟩
  · unfold M
    by_cases hte : t % 2 = 0
    · have hto : (t - 1) % 2 ≠ 0 := by omega
      have hd : t / 2 = (t - 1) / 2 + 1 := by omega
      simp only [hte, hto, ↓reduceIte, hd, pow_succ]
      by_cases hs1 : s = 1
      · subst hs1; simp [M3]; omega
      · simp only [show s - 1 ≠ 0 by omega, ↓reduceIte]
        have h2 := M3_add_two (s - 2); rw [show s - 2 + 2 = s by omega] at h2
        rw [show s - 1 - 1 = s - 2 by omega, h2]
        have h17' : 1 ≤ 17 ^ ((t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    · have hte' : (t - 1) % 2 = 0 := by omega
      have hd : (t - 1) / 2 = t / 2 := by omega
      simp only [hte, hte', hd, ↓reduceIte, show s ≠ 0 by omega]
      nlinarith
  · unfold M
    by_cases hte : t % 2 = 0
    · have hto : (t - 1) % 2 ≠ 0 := by omega
      have hd : t / 2 = (t - 1) / 2 + 1 := by omega
      simp only [hte, hto, ↓reduceIte, hd, pow_succ, show s ≠ 0 by omega]
      have h17' : 1 ≤ 17 ^ ((t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have hte' : (t - 1) % 2 = 0 := by omega
      have hd : (t - 1) / 2 = t / 2 := by omega
      simp only [hte, hte', hd, ↓reduceIte, show s ≠ 0 by omega]
      nlinarith
  · unfold M
    by_cases hte : t % 2 = 0
    · have hto : (t - 1) % 2 ≠ 0 := by omega
      have hd : t / 2 = (t - 1) / 2 + 1 := by omega
      simp only [hte, hto, ↓reduceIte, hd, pow_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have h17' : 1 ≤ 17 ^ ((t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have hte' : (t - 1) % 2 = 0 := by omega
      have hd : (t - 1) / 2 = t / 2 := by omega
      simp only [hte, hte', hd, ↓reduceIte, show s ≠ 0 by omega]
      nlinarith

private lemma M_w44_bounds (s t : ℕ) (ht : 2 ≤ t) :
    3 * M s (t - 2) = 3 * M s (t - 2) ∧
    51 * M s (t - 2) = 3 * M s t ∧
    3 * M (s + 1) (t - 2) ≤ 8 * M s (t - 2) ∧
    3 * M (s + 2) (t - 2) ≤ 16 * M s (t - 2) ∧
    3 * M s (t - 1) ≤ 17 * M s (t - 2) ∧
    3 * M (s + 1) (t - 1) ≤ 34 * M s (t - 2) := by
  have hadd2 : M s t = 17 * M s (t - 2) := by
    have := M_add_two_t s (t - 2); rwa [show t - 2 + 2 = t by omega] at this
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · unfold M
    by_cases he : (t - 2) % 2 = 0
    · simp only [he, ↓reduceIte]
      have hu := M3_step_upper s
      have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · simp only [he, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      by_cases hs0 : s = 0
      · subst hs0; simp [M3]; omega
      · simp only [hs0, ↓reduceIte]
        have hu := M3_step_upper (s - 1); rw [show s - 1 + 1 = s by omega] at hu
        have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
  · unfold M
    by_cases he : (t - 2) % 2 = 0
    · simp only [he, ↓reduceIte, M3_add_two]
      have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · simp only [he, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
      rw [show s + 2 - 1 = s + 1 by omega]
      by_cases hs0 : s = 0
      · subst hs0; simp [M3]; omega
      · simp only [hs0, ↓reduceIte]
        have h2 := M3_add_two (s - 1); rw [show s - 1 + 2 = s + 1 by omega] at h2
        rw [h2]
        have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
  · have h3 := M_three_t s t (by omega)
    have h1 := M_three_t s (t - 1) (by omega)
    have hsub : t - 1 - 1 = t - 2 := by omega
    omega
  · unfold M
    by_cases he : (t - 2) % 2 = 0
    · have ho : (t - 1) % 2 ≠ 0 := by omega
      have hd : (t - 1) / 2 = (t - 2) / 2 := by omega
      simp only [he, ho, hd, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have he1 : (t - 1) % 2 = 0 := by omega
      have hd : (t - 1) / 2 = (t - 2) / 2 + 1 := by omega
      simp only [he, he1, hd, ↓reduceIte, pow_succ]
      by_cases hs0 : s = 0
      · subst hs0; simp [M3]; omega
      · simp only [hs0, ↓reduceIte]
        have h2 := M3_add_two (s - 1); rw [show s - 1 + 2 = s + 1 by omega] at h2
        rw [h2]
        have h17 : 1 ≤ 17 ^ ((t - 2) / 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith

private lemma gallai_mixed_bound {α β : Type} [DecidableEq α] [DecidableEq β] :
    ∀ N : ℕ, ∀ (s t : ℕ), s + 2 * t = N →
      ∀ (V : Finset α) (c : α → α → β) (S3 S4 : Finset β),
        S3.card = s → S4.card = t → Disjoint S3 S4 →
        SymCol V c → NoRainbow V c →
        (∀ u ∈ V, ∀ v ∈ V, u ≠ v → c u v ∈ S3 ∪ S4) →
        (∀ col ∈ S3, ¬ HasClique V c col 3) →
        (∀ col ∈ S4, ¬ HasClique V c col 4) →
        V.card ≤ M s t := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s t hN V c S3 S4 hS3 hS4 hdisj hsym hnr hcol hno3 hno4
    by_cases hV1 : V.card ≤ 1
    · exact hV1.trans (M_pos s t)
    · have hV2 : 2 ≤ V.card := by omega
      by_cases hN0 : N = 0
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega :
          0 < (V.erase u).card)
        have hmem := hcol u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm
        have hS3e : S3 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hS4e : S4 = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hS3e, hS4e] at hmem; simp at hmem
      · obtain ⟨P, hP2, hPne, hPdisj, hPbiu, c₁, c₂, hPcol⟩ :=
          gallai_partition V.card hV2 V rfl c hsym hnr
        have hsubV : ∀ A ∈ P, A ⊆ V := fun A hA => by
          rw [← hPbiu]; exact Finset.subset_biUnion_of_mem id hA
        have hVcard_sum : V.card = ∑ A ∈ P, A.card := by
          have hbi : P.biUnion (fun A => A) = V := hPbiu
          rw [← hbi, Finset.card_biUnion (fun A hA B hB hAB => hPdisj A hA B hB hAB)]
        classical
        have hq_ex : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
            ∃ col, (col = c₁ ∨ col = c₂) ∧ ∀ u ∈ A, ∀ v ∈ B, c u v = col := hPcol
        let q : Finset α → Finset α → β := fun A B =>
          if h : A ∈ P ∧ B ∈ P ∧ A ≠ B then (hq_ex A h.1 B h.2.1 h.2.2).choose else c₁
        have hq_spec : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
            (q A B = c₁ ∨ q A B = c₂) ∧ ∀ u ∈ A, ∀ v ∈ B, c u v = q A B := by
          intro A hA B hB hAB
          simp only [q, hA, hB, hAB, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
          exact (hq_ex A hA B hB hAB).choose_spec
        have hq_sym : SymCol P q := by
          intro A hA B hB
          by_cases hAB : A = B
          · subst hAB; rfl
          · obtain ⟨u, hu⟩ := hPne A hA
            obtain ⟨v, hv⟩ := hPne B hB
            have h1 := (hq_spec A hA B hB hAB).2 u hu v hv
            have h2 := (hq_spec B hB A hA (Ne.symm hAB)).2 v hv u hu
            rw [← h1, ← h2, hsym u (hsubV A hA hu) v (hsubV B hB hv)]
        have hq_2c : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₁ ∨ q A B = c₂ :=
          fun A hA B hB hAB => (hq_spec A hA B hB hAB).1
        have hq_mem : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B ∈ S3 ∪ S4 := by
          intro A hA B hB hAB
          obtain ⟨u, hu⟩ := hPne A hA
          obtain ⟨v, hv⟩ := hPne B hB
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hPdisj A hA B hB hAB) hu (h ▸ hv)
          rw [← (hq_spec A hA B hB hAB).2 u hu v hv]
          exact hcol u (hsubV A hA hu) v (hsubV B hB hv) huv
        have hlift_clique : ∀ col r, HasClique P q col r → HasClique V c col r := by
          intro col r ⟨S, hSP, hcard, hScol⟩
          have hex : ∀ A : Finset α, A ∈ S → ∃ u, u ∈ A := fun A hA => hPne A (hSP hA)
          let pick : Finset α → α := fun A => if h : A ∈ S then (hex A h).choose else
            (hPne _ (Finset.card_pos.mp (by omega : 0 < P.card)).choose_spec).choose
          have hpick_mem : ∀ A ∈ S, pick A ∈ A := by
            intro A hA; simp only [pick, hA, ↓reduceDIte]; exact (hex A hA).choose_spec
          have hpick_inj : Set.InjOn pick S := by
            intro A hA B hB heq
            by_contra hAB
            exact Finset.disjoint_left.mp (hPdisj A (hSP hA) B (hSP hB) hAB)
              (hpick_mem A hA) (heq ▸ hpick_mem B hB)
          refine ⟨S.image pick, ?_, ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨A, hA, rfl⟩
            exact hsubV A (hSP hA) (hpick_mem A hA)
          · rw [Finset.card_image_of_injOn hpick_inj, hcard]
          · intro u hu v hv huv
            rcases Finset.mem_image.mp hu with ⟨A, hA, rfl⟩
            rcases Finset.mem_image.mp hv with ⟨B, hB, rfl⟩
            have hAB : A ≠ B := fun h => huv (congrArg pick h)
            rw [(hq_spec A (hSP hA) B (hSP hB) hAB).2 _ (hpick_mem A hA) _ (hpick_mem B hB)]
            exact hScol A hA B hB hAB
        have hpart_le : ∀ A ∈ P, ∀ (S3' S4' : Finset β),
            S3'.card + 2 * S4'.card < N → Disjoint S3' S4' →
            (∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v ∈ S3' ∪ S4') →
            (∀ col ∈ S3', ¬ HasClique A c col 3) →
            (∀ col ∈ S4', ¬ HasClique A c col 4) →
            A.card ≤ M S3'.card S4'.card := by
          intro A hA S3' S4' hlt hd hc' h3' h4'
          exact ih (S3'.card + 2 * S4'.card) hlt S3'.card S4'.card rfl A c S3' S4' rfl rfl hd
            (fun u hu v hv => hsym u (hsubV A hA hu) v (hsubV A hA hv))
            (fun u hu v hv w hw => hnr u (hsubV A hA hu) v (hsubV A hA hv) w (hsubV A hA hw))
            hc' h3' h4'
        have hlift_part_edge : ∀ col, ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = col →
            ∀ p qn, HasClique A c col p → HasClique B c col qn → HasClique V c col (p + qn) := by
          intro col A hA B hB hAB hqAB p qn hp hqn
          exact hasClique_union hsym (hsubV A hA) (hsubV B hB) (hPdisj A hA B hB hAB)
            (fun u hu v hv => by rw [(hq_spec A hA B hB hAB).2 u hu v hv, hqAB]) hp hqn
        have hlift_part_tri : ∀ col, ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P,
            A ≠ B → B ≠ C → A ≠ C → q A B = col → q B C = col → q A C = col →
            HasClique A c col 2 → HasClique V c col 4 := by
          intro col A hA B hB C hC hAB hBC hAC hqAB hqBC hqAC hA2
          obtain ⟨S, hSA, hScard, hScol⟩ := hA2
          obtain ⟨b, hb⟩ := hPne B hB
          obtain ⟨w, hw⟩ := hPne C hC
          have hbV := hsubV B hB hb; have hwV := hsubV C hC hw
          have hSV : S ⊆ V := hSA.trans (hsubV A hA)
          have hbS : b ∉ S := fun h => Finset.disjoint_left.mp (hPdisj A hA B hB hAB) (hSA h) hb
          have hwS : w ∉ S := fun h => Finset.disjoint_left.mp (hPdisj A hA C hC hAC) (hSA h) hw
          have hwb : w ≠ b := fun h =>
            Finset.disjoint_left.mp (hPdisj C hC B hB hBC.symm) hw (h ▸ hb)
          have hS3' : HasClique V c col 3 :=
            hasClique_insert hsym hbV hSV hbS hScard hScol fun u hu => by
              rw [hsym b hbV u (hSV hu), (hq_spec A hA B hB hAB).2 u (hSA hu) b hb, hqAB]
          rcases hS3' with ⟨S3', hS3'V, hS3'c, hS3'col⟩
          refine ⟨insert w (insert b S), ?_, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hxS
            · exact hwV
            · exact hbV
            · exact hSV hxS
          · rw [Finset.card_insert_of_notMem (by simp [hwb, hwS]),
              Finset.card_insert_of_notMem hbS, hScard]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert] at hx hy
            rcases hx with hx | hx | hxS <;> rcases hy with hy | hy | hyS
            · exact absurd (hx.trans hy.symm) hxy
            · rw [hx, hy, (hq_spec C hC B hB hBC.symm).2 w hw b hb, hq_sym C hC B hB, hqBC]
            · rw [hx, (hq_spec C hC A hA hAC.symm).2 w hw y (hSA hyS), hq_sym C hC A hA, hqAC]
            · rw [hx, hy, (hq_spec B hB C hC hBC).2 b hb w hw, hqBC]
            · exact absurd (hx.trans hy.symm) hxy
            · rw [hx, (hq_spec B hB A hA hAB.symm).2 b hb y (hSA hyS), hq_sym B hB A hA, hqAB]
            · rw [hy, (hq_spec A hA C hC hAC).2 x (hSA hxS) w hw, hqAC]
            · rw [hy, (hq_spec A hA B hB hAB).2 x (hSA hxS) b hb, hqAB]
            · exact hScol x hxS y hyS hxy
        have hone_color : ∀ col, (∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = col) → V.card ≤ M s t := by
          intro col hall
          obtain ⟨A0, hA0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          obtain ⟨B0, hB0'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA0]; omega :
            0 < (P.erase A0).card)
          have hcol_mem : col ∈ S3 ∪ S4 := by
            rw [← hall A0 hA0 B0 (Finset.mem_erase.mp hB0').2 (Finset.mem_erase.mp hB0').1.symm]
            exact hq_mem A0 hA0 B0 (Finset.mem_erase.mp hB0').2 (Finset.mem_erase.mp hB0').1.symm
          rcases Finset.mem_union.mp hcol_mem with hcol3 | hcol4
          · have hs1 : 1 ≤ s := by
              rw [← hS3]; exact Finset.card_pos.mpr ⟨col, hcol3⟩
            have hP_le2 : P.card ≤ 2 := by
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSP, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ P.card)
              exact hno3 col hcol3 (hlift_clique col 3 ⟨S, hSP, hcard,
                fun u hu v hv huv => hall u (hSP hu) v (hSP hv) huv⟩)
            have hA_le : ∀ A ∈ P, A.card ≤ M (s - 1) t := by
              intro A hA
              obtain ⟨B, hB'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA]; omega :
                0 < (P.erase A).card)
              have hBP := (Finset.mem_erase.mp hB').2; have hBA := (Finset.mem_erase.mp hB').1
              have hno_edge : ¬ HasClique A c col 2 := by
                intro hA2
                obtain ⟨b, hb⟩ := hPne B hBP
                exact hno3 col hcol3 (hlift_part_edge col A hA B hBP hBA.symm
                  (hall A hA B hBP hBA.symm) 2 1 hA2
                  ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                    fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
              have hle := hpart_le A hA (S3.erase col) S4
                (by rw [Finset.card_erase_of_mem hcol3, hS3, hS4]; omega)
                (Disjoint.mono_left (Finset.erase_subset col S3) hdisj)
                (fun u hu v hv huv => by
                  have hne_col : c u v ≠ col := fun hc => hno_edge
                    ((hasClique_two_iff (fun x hx y hy =>
                      hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩)
                  rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv) with
                    h3 | h4
                  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_col, h3⟩)
                  · exact Finset.mem_union_right _ h4)
                (fun d hd h => hno3 d (Finset.mem_erase.mp hd).2 (hasClique_mono (hsubV A hA) h))
                (fun d hd h => hno4 d hd (hasClique_mono (hsubV A hA) h))
              rwa [Finset.card_erase_of_mem hcol3, hS3, hS4] at hle
            have hsum := Finset.sum_le_sum hA_le
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
            have h2s := M_two_s s t hs1
            have hpos := M_pos (s - 1) t
            rw [hVcard_sum]; nlinarith
          · have ht1 : 1 ≤ t := by
              rw [← hS4]; exact Finset.card_pos.mpr ⟨col, hcol4⟩
            have hP_le3 : P.card ≤ 3 := by
              by_contra hgt; push Not at hgt
              obtain ⟨S, hSP, hcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ P.card)
              exact hno4 col hcol4 (hlift_clique col 4 ⟨S, hSP, hcard,
                fun u hu v hv huv => hall u (hSP hu) v (hSP hv) huv⟩)
            have hno_k2_le : ∀ A ∈ P, ¬ HasClique A c col 2 → A.card ≤ M s (t - 1) := by
              intro A hA hno2
              have hle := hpart_le A hA S3 (S4.erase col)
                (by rw [Finset.card_erase_of_mem hcol4, hS3, hS4]; omega)
                (Disjoint.mono_right (Finset.erase_subset col S4) hdisj)
                (fun u hu v hv huv => by
                  have hne_col : c u v ≠ col := fun hc => hno2
                    ((hasClique_two_iff (fun x hx y hy =>
                      hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩)
                  rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv) with
                    h3 | h4
                  · exact Finset.mem_union_left _ h3
                  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_col, h4⟩))
                (fun d hd h => hno3 d hd (hasClique_mono (hsubV A hA) h))
                (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2 (hasClique_mono (hsubV A hA) h))
              rwa [Finset.card_erase_of_mem hcol4, hS3, hS4] at hle
            have hno_k3_le : ∀ A ∈ P, ¬ HasClique A c col 3 → A.card ≤ M (s + 1) (t - 1) := by
              intro A hA hno3A
              have hcol_not3 : col ∉ S3 := Finset.disjoint_right.mp hdisj hcol4
              have hle := hpart_le A hA (insert col S3) (S4.erase col)
                (by rw [Finset.card_insert_of_notMem hcol_not3, Finset.card_erase_of_mem hcol4,
                  hS3, hS4]; omega)
                (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase col S4,
                  Disjoint.mono_right (Finset.erase_subset col S4) hdisj⟩)
                (fun u hu v hv huv => by
                  by_cases hcc : c u v = col
                  · exact Finset.mem_union_left _ (hcc ▸ Finset.mem_insert_self col S3)
                  · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv) with
                      h3 | h4
                    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcc, h4⟩))
                (fun d hd h => by
                  rcases Finset.mem_insert.mp hd with rfl | hd3
                  · exact hno3A h
                  · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2 (hasClique_mono (hsubV A hA) h))
              rwa [Finset.card_insert_of_notMem hcol_not3, Finset.card_erase_of_mem hcol4,
                hS3, hS4] at hle
            by_cases hP3 : P.card = 3
            · have hA_le : ∀ A ∈ P, A.card ≤ M s (t - 1) := by
                intro A hA
                apply hno_k2_le A hA
                intro hA2
                obtain ⟨B, hB'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA]; omega :
                  0 < (P.erase A).card)
                obtain ⟨C, hC'⟩ := Finset.card_pos.mp (by
                  rw [Finset.card_erase_of_mem hB', Finset.card_erase_of_mem hA]; omega :
                  0 < ((P.erase A).erase B).card)
                have hBA := (Finset.mem_erase.mp hB').1; have hBP := (Finset.mem_erase.mp hB').2
                have hCB := (Finset.mem_erase.mp hC').1
                have hCA := (Finset.mem_erase.mp (Finset.mem_erase.mp hC').2).1
                have hCP := (Finset.mem_erase.mp (Finset.mem_erase.mp hC').2).2
                exact hno4 col hcol4 (hlift_part_tri col A hA B hBP C hCP hBA.symm hCB.symm
                  hCA.symm (hall A hA B hBP hBA.symm) (hall B hBP C hCP hCB.symm)
                  (hall A hA C hCP hCA.symm) hA2)
              have hsum := Finset.sum_le_sum hA_le
              simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hP3] at hsum
              have h3t := M_three_t s t ht1
              rw [hVcard_sum]; omega
            · have hP2eq : P.card = 2 := by omega
              obtain ⟨A, B, hAB, hPeq⟩ := Finset.card_eq_two.mp hP2eq
              have hAP : A ∈ P := hPeq ▸ by simp
              have hBP : B ∈ P := hPeq ▸ by simp
              have hA_no3 : ¬ HasClique A c col 3 := fun hA3 => by
                obtain ⟨b, hb⟩ := hPne B hBP
                exact hno4 col hcol4 (hlift_part_edge col A hAP B hBP hAB (hall A hAP B hBP hAB)
                  3 1 hA3 ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                    fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
              have hB_no3 : ¬ HasClique B c col 3 := fun hB3 => by
                obtain ⟨a, ha⟩ := hPne A hAP
                exact hno4 col hcol4 (hlift_part_edge col B hBP A hAP hAB.symm
                  (hall B hBP A hAP hAB.symm) 3 1 hB3
                  ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a,
                    fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
              have hnot_both : ¬ (HasClique A c col 2 ∧ HasClique B c col 2) := fun ⟨hA2, hB2⟩ =>
                hno4 col hcol4 (hlift_part_edge col A hAP B hBP hAB (hall A hAP B hBP hAB)
                  2 2 hA2 hB2)
              rw [hVcard_sum, hPeq, Finset.sum_pair hAB]
              have hd := M_downgrade_t s t ht1
              by_cases hA2 : HasClique A c col 2
              · have hB2 : ¬ HasClique B c col 2 := fun h => hnot_both ⟨hA2, h⟩
                have := hno_k3_le A hAP hA_no3
                have := hno_k2_le B hBP hB2
                omega
              · have := hno_k2_le A hAP hA2
                have := hno_k3_le B hBP hB_no3
                omega
        by_cases hall1 : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₁
        · exact hone_color c₁ hall1
        · by_cases hall2 : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₂
          · exact hone_color c₂ hall2
          · push Not at hall1 hall2
            obtain ⟨A1, hA1, B1, hB1, hAB1, hne1⟩ := hall1
            obtain ⟨A2, hA2, B2, hB2, hAB2, hne2⟩ := hall2
            have hq2_eq : q A1 B1 = c₂ := (hq_2c A1 hA1 B1 hB1 hAB1).resolve_left hne1
            have hq1_eq : q A2 B2 = c₁ := (hq_2c A2 hA2 B2 hB2 hAB2).resolve_right hne2
            have hcne : c₁ ≠ c₂ := fun h => hne1 (hq2_eq.trans h.symm)
            have hc1_mem : c₁ ∈ S3 ∪ S4 := hq1_eq ▸ hq_mem A2 hA2 B2 hB2 hAB2
            have hc2_mem : c₂ ∈ S3 ∪ S4 := hq2_eq ▸ hq_mem A1 hA1 B1 hB1 hAB1
            have hocc1 : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = c₁ := ⟨A2, hA2, B2, hB2, hAB2, hq1_eq⟩
            have hocc2 : ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = c₂ := ⟨A1, hA1, B1, hB1, hAB1, hq2_eq⟩
            have hcase_34 : ∀ (d₁ d₂ : β), d₁ ≠ d₂ → d₁ ∈ S3 → d₂ ∈ S4 →
                (∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = d₁ ∨ q A B = d₂) →
                (∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = d₁) →
                (∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = d₂) →
                V.card ≤ M s t := by
              intro d₁ d₂ hdne hd1 hd2 h2d ho1 ho2
              have hs1 : 1 ≤ s := by rw [← hS3]; exact Finset.card_pos.mpr ⟨d₁, hd1⟩
              have ht1 : 1 ≤ t := by rw [← hS4]; exact Finset.card_pos.mpr ⟨d₂, hd2⟩
              have hd2_not3 : d₂ ∉ S3 := Finset.disjoint_right.mp hdisj hd2
              have hno_d1 : ¬ HasClique P q d₁ 3 := fun h => hno3 d₁ hd1 (hlift_clique d₁ 3 h)
              have hno_d2 : ¬ HasClique P q d₂ 4 := fun h => hno4 d₂ hd2 (hlift_clique d₂ 4 h)
              let a₁ : Finset α → ℕ := fun A => if HasClique A c d₁ 2 then 2 else 1
              let a₂ : Finset α → ℕ := fun A =>
                if HasClique A c d₂ 3 then 3 else if HasClique A c d₂ 2 then 2 else 1
              have ha1_rng : ∀ A ∈ P, a₁ A = 1 ∨ a₁ A = 2 := fun A _ => by
                dsimp [a₁]; split_ifs <;> simp
              have ha2_rng : ∀ A ∈ P, a₂ A = 1 ∨ a₂ A = 2 ∨ a₂ A = 3 := fun A _ => by
                dsimp [a₂]; split_ifs <;> simp
              have ha1_2 : ∀ A ∈ P, a₁ A = 2 → ∀ B ∈ P, B ≠ A → q A B = d₂ := by
                intro A hA hA1 B hB hBA
                have hA_c1 : HasClique A c d₁ 2 := by
                  dsimp [a₁] at hA1; split_ifs at hA1 with h
                  · exact h
                  · omega
                rcases h2d A hA B hB hBA.symm with h | h
                · exfalso
                  obtain ⟨b, hb⟩ := hPne B hB
                  exact hno3 d₁ hd1 (hlift_part_edge d₁ A hA B hB hBA.symm h 2 1 hA_c1
                    ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                      fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                · exact h
              have ha2_3 : ∀ A ∈ P, a₂ A = 3 → ∀ B ∈ P, B ≠ A → q A B = d₁ := by
                intro A hA hA2 B hB hBA
                have hA_c2 : HasClique A c d₂ 3 := by
                  dsimp [a₂] at hA2; split_ifs at hA2 with h1 h2; exact h1; omega; omega
                rcases h2d A hA B hB hBA.symm with h | h
                · exact h
                · exfalso
                  obtain ⟨b, hb⟩ := hPne B hB
                  exact hno4 d₂ hd2 (hlift_part_edge d₂ A hA B hB hBA.symm h 3 1 hA_c2
                    ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                      fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
              have ha2_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = d₂ → a₂ A = 2 → a₂ B = 1 := by
                intro A hA B hB hAB hqAB hA2
                have hA_c2 : HasClique A c d₂ 2 := by
                  dsimp [a₂] at hA2; split_ifs at hA2 with h1 h2; omega; exact h2; omega
                have hB_no2 : ¬ HasClique B c d₂ 2 := fun hB2 =>
                  hno4 d₂ hd2 (hlift_part_edge d₂ A hA B hB hAB hqAB 2 2 hA_c2 hB2)
                have hB_no3 : ¬ HasClique B c d₂ 3 := fun ⟨S, hSB, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hB_no2 ⟨T, hTS.trans hSB, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₂, hB_no3, hB_no2]
              have ha2_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
                  q A B = d₂ → q B C = d₂ → q A C = d₂ → a₂ A = 1 := by
                intro A hA B hB C hC hAB hBC hAC h1 h2 h3
                have hA_no2 : ¬ HasClique A c d₂ 2 := fun hA2 =>
                  hno4 d₂ hd2 (hlift_part_tri d₂ A hA B hB C hC hAB hBC hAC h1 h2 h3 hA2)
                have hA_no3 : ¬ HasClique A c d₂ 3 := fun ⟨S, hSA, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hA_no2 ⟨T, hTS.trans hSA, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₂, hA_no3, hA_no2]
              have hw_sum := weight_3_4_le_16 hdne hP2 hq_sym h2d ho1 ho2 hno_d1 hno_d2 a₁ a₂
                ha1_rng ha2_rng ha1_2 ha2_3 ha2_2_adj ha2_2_tri
              obtain ⟨hb11, hb12, hb13, hb22⟩ := M_w34_bounds s t hs1 ht1
              have hpart_w : ∀ A ∈ P, 16 * A.card ≤ w34 (a₁ A) (a₂ A) * M s t := by
                intro A hA
                have hA_no23 : ¬ (a₁ A = 2 ∧ a₂ A = 3) := by
                  rintro ⟨h1, h2⟩
                  obtain ⟨B, hB'⟩ := Finset.card_pos.mp (by
                    rw [Finset.card_erase_of_mem hA]; omega : 0 < (P.erase A).card)
                  exact hdne ((ha2_3 A hA h2 B (Finset.mem_erase.mp hB').2
                    (Finset.mem_erase.mp hB').1).symm.trans
                    (ha1_2 A hA h1 B (Finset.mem_erase.mp hB').2 (Finset.mem_erase.mp hB').1))
                have hno_d1_edge : a₁ A = 1 → ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v ≠ d₁ := by
                  intro h1 u hu v hv huv hc
                  have h2 : HasClique A c d₁ 2 := (hasClique_two_iff (fun x hx y hy =>
                    hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩
                  simp [a₁, h2] at h1
                have hno_d2_edge : a₂ A = 1 → ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v ≠ d₂ := by
                  intro h1 u hu v hv huv hc
                  have h2 : HasClique A c d₂ 2 := (hasClique_two_iff (fun x hx y hy =>
                    hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩
                  dsimp [a₂] at h1; split_ifs at h1 <;> omega
                have hno_d2_tri : a₂ A = 2 → ¬ HasClique A c d₂ 3 := by
                  intro h2 h3; simp [a₂, h3] at h2
                rcases ha1_rng A hA with h1 | h1 <;> rcases ha2_rng A hA with h2 | h2 | h2
                · have hle := hpart_le A hA (S3.erase d₁) (S4.erase d₂)
                    (by rw [Finset.card_erase_of_mem hd1,
                      Finset.card_erase_of_mem hd2, hS3, hS4]; omega)
                    (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _
                          (Finset.mem_erase.mpr ⟨hno_d1_edge h1 u hu v hv huv, h3⟩)
                      · exact Finset.mem_union_right _
                          (Finset.mem_erase.mpr ⟨hno_d2_edge h2 u hu v hv huv, h4⟩))
                    (fun d hd h => hno3 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_erase_of_mem hd1, Finset.card_erase_of_mem hd2, hS3, hS4] at hle
                  simp [w34, h1, h2]; omega
                · have hd2_not3' : d₂ ∉ S3.erase d₁ := fun h => hd2_not3 (Finset.mem_erase.mp h).2
                  have hle := hpart_le A hA (insert d₂ (S3.erase d₁)) (S4.erase d₂)
                    (by rw [Finset.card_insert_of_notMem hd2_not3', Finset.card_erase_of_mem hd1,
                      Finset.card_erase_of_mem hd2, hS3, hS4]; omega)
                    (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcd2 : c u v = d₂
                      · exact Finset.mem_union_left _ (hcd2 ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                            (Finset.mem_erase.mpr ⟨hno_d1_edge h1 u hu v hv huv, h3⟩))
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcd2, h4⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd'
                      · exact hno_d2_tri h2 h
                      · exact hno3 d (Finset.mem_erase.mp hd').2 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hd2_not3', Finset.card_erase_of_mem hd1,
                    Finset.card_erase_of_mem hd2, hS3, hS4, show s - 1 + 1 = s by omega] at hle
                  simp [w34, h1, h2]; omega
                · have hle := hpart_le A hA (S3.erase d₁) S4
                    (by rw [Finset.card_erase_of_mem hd1, hS3, hS4]; omega)
                    (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _
                          (Finset.mem_erase.mpr ⟨hno_d1_edge h1 u hu v hv huv, h3⟩)
                      · exact Finset.mem_union_right _ h4)
                    (fun d hd h => hno3 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d hd (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_erase_of_mem hd1, hS3, hS4] at hle
                  simp [w34, h1, h2]; omega
                · have hle := hpart_le A hA S3 (S4.erase d₂)
                    (by rw [Finset.card_erase_of_mem hd2, hS3, hS4]; omega)
                    (Disjoint.mono_right (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ h3
                      · exact Finset.mem_union_right _
                          (Finset.mem_erase.mpr ⟨hno_d2_edge h2 u hu v hv huv, h4⟩))
                    (fun d hd h => hno3 d hd (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_erase_of_mem hd2, hS3, hS4] at hle
                  simp [w34, h1, h2]; omega
                · have hle := hpart_le A hA (insert d₂ S3) (S4.erase d₂)
                    (by rw [Finset.card_insert_of_notMem hd2_not3, Finset.card_erase_of_mem hd2,
                      hS3, hS4]; omega)
                    (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                      Disjoint.mono_right (Finset.erase_subset _ _) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcd2 : c u v = d₂
                      · exact Finset.mem_union_left _ (hcd2 ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcd2, h4⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd'
                      · exact hno_d2_tri h2 h
                      · exact hno3 d hd' (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hd2_not3,
                    Finset.card_erase_of_mem hd2, hS3, hS4] at hle
                  simp [w34, h1, h2]; omega
                · exact absurd ⟨h1, h2⟩ hA_no23
              have hsum := Finset.sum_le_sum hpart_w
              rw [← Finset.mul_sum, ← Finset.sum_mul, ← hVcard_sum] at hsum
              have hle16 : (∑ A ∈ P, w34 (a₁ A) (a₂ A)) * M s t ≤ 16 * M s t :=
                Nat.mul_le_mul_right _ hw_sum
              omega
            rcases Finset.mem_union.mp hc1_mem with hc1_3 | hc1_4 <;>
              rcases Finset.mem_union.mp hc2_mem with hc2_3 | hc2_4
            · have hs2 : 2 ≤ s := by
                have hsub : ({c₁, c₂} : Finset β) ⊆ S3 := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have := Finset.card_le_card hsub; rw [Finset.card_pair hcne, hS3]
                  at this; exact this
              have hno_c1 : ¬ HasClique P q c₁ 3 := fun h => hno3 c₁ hc1_3 (hlift_clique c₁ 3 h)
              have hno_c2 : ¬ HasClique P q c₂ 3 := fun h => hno3 c₂ hc2_3 (hlift_clique c₂ 3 h)
              have hP5 : P.card ≤ 5 := ramsey_three_three hq_sym hq_2c hno_c1 hno_c2
              have hA_no12 : ∀ A ∈ P, ¬ HasClique A c c₁ 2 → ¬ HasClique A c c₂ 2 →
                  A.card ≤ M (s - 2) t := by
                intro A hA hno1 hno2
                have hc2_er : c₂ ∈ S3.erase c₁ := Finset.mem_erase.mpr ⟨hcne.symm, hc2_3⟩
                have hle := hpart_le A hA ((S3.erase c₁).erase c₂) S4
                  (by rw [Finset.card_erase_of_mem hc2_er,
                    Finset.card_erase_of_mem hc1_3, hS3, hS4]; omega)
                  (Disjoint.mono_left ((Finset.erase_subset _ _).trans
                    (Finset.erase_subset _ _)) hdisj)
                  (fun u hu v hv huv => by
                    have hn1 : c u v ≠ c₁ := fun h => hno1
                      ((hasClique_two_iff (fun x hx y hy =>
                        hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, h⟩)
                    have hn2 : c u v ≠ c₂ := fun h => hno2
                      ((hasClique_two_iff (fun x hx y hy =>
                        hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, h⟩)
                    rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                      with h3 | h4
                    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨hn2, Finset.mem_erase.mpr ⟨hn1, h3⟩⟩)
                    · exact Finset.mem_union_right _ h4)
                  (fun d hd h => hno3 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                    (hasClique_mono (hsubV A hA) h))
                  (fun d hd h => hno4 d hd (hasClique_mono (hsubV A hA) h))
                rwa [Finset.card_erase_of_mem hc2_er, Finset.card_erase_of_mem hc1_3, hS3, hS4]
                  at hle
              have hA_one : ∀ (d₁ d₂ : β), d₁ ≠ d₂ → d₁ ∈ S3 → d₂ ∈ S3 →
                  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = d₁ ∨ q A B = d₂) →
                  (∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ q u v = d₁) →
                  ¬ HasClique P q d₁ 3 → ¬ HasClique P q d₂ 3 →
                  (∃ A ∈ P, HasClique A c d₁ 2) → V.card ≤ M s t := by
                intro d₁ d₂ hdne hd1 hd2 h2d ho1 hnd1 hnd2 ⟨A, hA, hA1⟩
                have hA_d2_all : ∀ B ∈ P, B ≠ A → q A B = d₂ := by
                  intro B hB hBA
                  rcases h2d A hA B hB hBA.symm with h | h
                  · exfalso
                    obtain ⟨b, hb⟩ := hPne B hB
                    exact hno3 d₁ hd1 (hlift_part_edge d₁ A hA B hB hBA.symm h 2 1 hA1
                      ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                        fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                  · exact h
                have hA_no2 : ¬ HasClique A c d₂ 2 := by
                  intro hA2
                  obtain ⟨B, hB'⟩ := Finset.card_pos.mp (by
                    rw [Finset.card_erase_of_mem hA]; omega : 0 < (P.erase A).card)
                  obtain ⟨b, hb⟩ := hPne B (Finset.mem_erase.mp hB').2
                  exact hno3 d₂ hd2 (hlift_part_edge d₂ A hA B (Finset.mem_erase.mp hB').2
                    (Finset.mem_erase.mp hB').1.symm
                    (hA_d2_all B (Finset.mem_erase.mp hB').2 (Finset.mem_erase.mp hB').1) 2 1 hA2
                    ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                      fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                have hR_d1 : ∀ B ∈ P.erase A, ∀ C ∈ P.erase A, B ≠ C → q B C = d₁ := by
                  intro B hB C hC hBC
                  have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
                  have hCP := (Finset.mem_erase.mp hC).2; have hCA := (Finset.mem_erase.mp hC).1
                  rcases h2d B hBP C hCP hBC with h | h
                  · exact h
                  · exact absurd (hasClique_three hq_sym hA hBP hCP hBA.symm hBC hCA.symm
                      (hA_d2_all B hBP hBA) h (hA_d2_all C hCP hCA)) hnd2
                have hR_le2 : (P.erase A).card ≤ 2 := by
                  by_contra hgt; push Not at hgt
                  obtain ⟨S, hSR, hcard⟩ := Finset.exists_subset_card_eq
                    (by omega : 3 ≤ (P.erase A).card)
                  exact hnd1 ⟨S, hSR.trans (Finset.erase_subset A P), hcard,
                    fun u hu v hv => hR_d1 u (hSR hu) v (hSR hv)⟩
                have hR_2 : (P.erase A).card = 2 := by
                  by_contra hne2
                  have hR1 : (P.erase A).card = 1 := by
                    have := Finset.card_erase_add_one hA; omega
                  obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hR1
                  have hBR : B ∈ P.erase A := hBeq ▸ Finset.mem_singleton_self B
                  have hBP := (Finset.mem_erase.mp hBR).2; have hBA := (Finset.mem_erase.mp hBR).1
                  have hPeq : P = {A, B} := by
                    ext X; simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_cases hXA : X = A
                    · simp [hXA, hA]
                    · constructor
                      · intro hXP
                        have : X ∈ P.erase A := Finset.mem_erase.mpr ⟨hXA, hXP⟩
                        rw [hBeq, Finset.mem_singleton] at this; exact Or.inr this
                      · rintro (rfl | rfl) <;> assumption
                  rcases ho1 with ⟨u, hu, v, hv, huv, hquv⟩
                  rw [hPeq] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
                  have hAB := hA_d2_all B hBP hBA
                  rcases hu with hu | hu <;> rcases hv with hv | hv
                  · exact absurd (hu.trans hv.symm) huv
                  · rw [hu, hv] at hquv; exact absurd (hquv.symm.trans hAB) hdne
                  · rw [hu, hv, hq_sym B hBP A hA] at hquv; exact absurd (hquv.symm.trans hAB) hdne
                  · exact absurd (hu.trans hv.symm) huv
                have hA_le : A.card ≤ M (s - 1) t := by
                  have hle := hpart_le A hA (S3.erase d₂) S4
                    (by rw [Finset.card_erase_of_mem hd2, hS3, hS4]; omega)
                    (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      have hn2 : c u v ≠ d₂ := fun h => hA_no2
                        ((hasClique_two_iff (fun x hx y hy =>
                          hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, h⟩)
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn2, h3⟩)
                      · exact Finset.mem_union_right _ h4)
                    (fun d hd h => hno3 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d hd (hasClique_mono (hsubV A hA) h))
                  rwa [Finset.card_erase_of_mem hd2, hS3, hS4] at hle
                have hR_le : ∀ B ∈ P.erase A, B.card ≤ M (s - 2) t := by
                  intro B hB
                  have hBP := (Finset.mem_erase.mp hB).2; have hBA := (Finset.mem_erase.mp hB).1
                  obtain ⟨C, hC'⟩ := Finset.card_pos.mp (by
                    rw [Finset.card_erase_of_mem hB]; omega : 0 < ((P.erase A).erase B).card)
                  have hCB := (Finset.mem_erase.mp hC').1
                  have hCR := (Finset.mem_erase.mp hC').2
                  have hCP := (Finset.mem_erase.mp hCR).2
                  have hB_no1 : ¬ HasClique B c d₁ 2 := fun hB1 => by
                    obtain ⟨w, hw⟩ := hPne C hCP
                    exact hno3 d₁ hd1 (hlift_part_edge d₁ B hBP C hCP hCB.symm
                      (hR_d1 B hB C hCR hCB.symm) 2 1 hB1
                      ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w,
                        fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                  have hB_no2 : ¬ HasClique B c d₂ 2 := fun hB2 => by
                    obtain ⟨a, ha⟩ := hPne A hA
                    exact hno3 d₂ hd2 (hlift_part_edge d₂ B hBP A hA hBA
                      (by rw [hq_sym B hBP A hA]; exact hA_d2_all B hBP hBA) 2 1 hB2
                      ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a,
                        fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                  have hd2_er : d₂ ∈ S3.erase d₁ := Finset.mem_erase.mpr ⟨hdne.symm, hd2⟩
                  have hle := hpart_le B hBP ((S3.erase d₁).erase d₂) S4
                    (by rw [Finset.card_erase_of_mem hd2_er,
                      Finset.card_erase_of_mem hd1, hS3, hS4]; omega)
                    (Disjoint.mono_left ((Finset.erase_subset _ _).trans
                      (Finset.erase_subset _ _)) hdisj)
                    (fun u hu v hv huv => by
                      have hn1 : c u v ≠ d₁ := fun h => hB_no1
                        ((hasClique_two_iff (fun x hx y hy =>
                          hsym x (hsubV B hBP hx) y (hsubV B hBP hy))).mpr ⟨u, hu, v, hv, huv, h⟩)
                      have hn2 : c u v ≠ d₂ := fun h => hB_no2
                        ((hasClique_two_iff (fun x hx y hy =>
                          hsym x (hsubV B hBP hx) y (hsubV B hBP hy))).mpr ⟨u, hu, v, hv, huv, h⟩)
                      rcases Finset.mem_union.mp (hcol u (hsubV B hBP hu) v (hsubV B hBP hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                          ⟨hn2, Finset.mem_erase.mpr ⟨hn1, h3⟩⟩)
                      · exact Finset.mem_union_right _ h4)
                    (fun d hd h => hno3 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                      (hasClique_mono (hsubV B hBP) h))
                    (fun d hd h => hno4 d hd (hasClique_mono (hsubV B hBP) h))
                  rwa [Finset.card_erase_of_mem hd2_er, Finset.card_erase_of_mem hd1, hS3, hS4]
                    at hle
                rw [hVcard_sum, ← Finset.add_sum_erase _ _ hA]
                have hsumR := Finset.sum_le_sum hR_le
                simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hR_2] at hsumR
                have hmix := M_33_mix s t hs2
                omega
              by_cases hex1 : ∃ A ∈ P, HasClique A c c₁ 2
              · exact hA_one c₁ c₂ hcne hc1_3 hc2_3 hq_2c hocc1 hno_c1 hno_c2 hex1
              · by_cases hex2 : ∃ A ∈ P, HasClique A c c₂ 2
                · exact hA_one c₂ c₁ hcne.symm hc2_3 hc1_3
                    (fun A hA B hB hAB => (hq_2c A hA B hB hAB).symm) hocc2 hno_c2 hno_c1 hex2
                · push Not at hex1 hex2
                  have hsum := Finset.sum_le_sum fun A hA => hA_no12 A hA (hex1 A hA) (hex2 A hA)
                  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
                  have h5 := M_five_s2 s t hs2
                  have hpos := M_pos (s - 2) t
                  rw [hVcard_sum]; nlinarith
            · exact hcase_34 c₁ c₂ hcne hc1_3 hc2_4 hq_2c hocc1 hocc2
            · exact hcase_34 c₂ c₁ hcne.symm hc2_3 hc1_4
                (fun A hA B hB hAB => (hq_2c A hA B hB hAB).symm) hocc2 hocc1
            · have ht2 : 2 ≤ t := by
                have hsub : ({c₁, c₂} : Finset β) ⊆ S4 := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have := Finset.card_le_card hsub; rw [Finset.card_pair hcne, hS4]
                  at this; exact this
              have hno_c1 : ¬ HasClique P q c₁ 4 := fun h => hno4 c₁ hc1_4 (hlift_clique c₁ 4 h)
              have hno_c2 : ¬ HasClique P q c₂ 4 := fun h => hno4 c₂ hc2_4 (hlift_clique c₂ 4 h)
              let a₁ : Finset α → ℕ := fun A =>
                if HasClique A c c₁ 3 then 3 else if HasClique A c c₁ 2 then 2 else 1
              let a₂ : Finset α → ℕ := fun A =>
                if HasClique A c c₂ 3 then 3 else if HasClique A c c₂ 2 then 2 else 1
              have ha1_rng : ∀ A ∈ P, a₁ A = 1 ∨ a₁ A = 2 ∨ a₁ A = 3 := fun A _ => by
                dsimp [a₁]; split_ifs <;> simp
              have ha2_rng : ∀ A ∈ P, a₂ A = 1 ∨ a₂ A = 2 ∨ a₂ A = 3 := fun A _ => by
                dsimp [a₂]; split_ifs <;> simp
              have ha1_3 : ∀ A ∈ P, a₁ A = 3 → ∀ B ∈ P, B ≠ A → q A B = c₂ := by
                intro A hA hA1 B hB hBA
                have hA_c1 : HasClique A c c₁ 3 := by
                  dsimp [a₁] at hA1; split_ifs at hA1 with h1 h2; exact h1; omega; omega
                rcases hq_2c A hA B hB hBA.symm with h | h
                · exfalso
                  obtain ⟨b, hb⟩ := hPne B hB
                  exact hno4 c₁ hc1_4 (hlift_part_edge c₁ A hA B hB hBA.symm h 3 1 hA_c1
                    ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                      fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
                · exact h
              have ha2_3 : ∀ A ∈ P, a₂ A = 3 → ∀ B ∈ P, B ≠ A → q A B = c₁ := by
                intro A hA hA2 B hB hBA
                have hA_c2 : HasClique A c c₂ 3 := by
                  dsimp [a₂] at hA2; split_ifs at hA2 with h1 h2; exact h1; omega; omega
                rcases hq_2c A hA B hB hBA.symm with h | h
                · exact h
                · exfalso
                  obtain ⟨b, hb⟩ := hPne B hB
                  exact hno4 c₂ hc2_4 (hlift_part_edge c₂ A hA B hB hBA.symm h 3 1 hA_c2
                    ⟨{b}, Finset.singleton_subset_iff.mpr hb, Finset.card_singleton b,
                      fun u hu v hv huv => absurd (by simp at hu hv; rw [hu, hv]) huv⟩)
              have ha1_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₁ → a₁ A = 2 → a₁ B = 1 := by
                intro A hA B hB hAB hqAB hA1
                have hA_c1 : HasClique A c c₁ 2 := by
                  dsimp [a₁] at hA1; split_ifs at hA1 with h1 h2; omega; exact h2; omega
                have hB_no2 : ¬ HasClique B c c₁ 2 := fun hB2 =>
                  hno4 c₁ hc1_4 (hlift_part_edge c₁ A hA B hB hAB hqAB 2 2 hA_c1 hB2)
                have hB_no3 : ¬ HasClique B c c₁ 3 := fun ⟨S, hSB, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hB_no2 ⟨T, hTS.trans hSB, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₁, hB_no3, hB_no2]
              have ha2_2_adj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → q A B = c₂ → a₂ A = 2 → a₂ B = 1 := by
                intro A hA B hB hAB hqAB hA2
                have hA_c2 : HasClique A c c₂ 2 := by
                  dsimp [a₂] at hA2; split_ifs at hA2 with h1 h2; omega; exact h2; omega
                have hB_no2 : ¬ HasClique B c c₂ 2 := fun hB2 =>
                  hno4 c₂ hc2_4 (hlift_part_edge c₂ A hA B hB hAB hqAB 2 2 hA_c2 hB2)
                have hB_no3 : ¬ HasClique B c c₂ 3 := fun ⟨S, hSB, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hB_no2 ⟨T, hTS.trans hSB, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₂, hB_no3, hB_no2]
              have ha1_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
                  q A B = c₁ → q B C = c₁ → q A C = c₁ → a₁ A = 1 := by
                intro A hA B hB C hC hAB hBC hAC h1 h2 h3
                have hA_no2 : ¬ HasClique A c c₁ 2 := fun hA2 =>
                  hno4 c₁ hc1_4 (hlift_part_tri c₁ A hA B hB C hC hAB hBC hAC h1 h2 h3 hA2)
                have hA_no3 : ¬ HasClique A c c₁ 3 := fun ⟨S, hSA, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hA_no2 ⟨T, hTS.trans hSA, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₁, hA_no3, hA_no2]
              have ha2_2_tri : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, A ≠ B → B ≠ C → A ≠ C →
                  q A B = c₂ → q B C = c₂ → q A C = c₂ → a₂ A = 1 := by
                intro A hA B hB C hC hAB hBC hAC h1 h2 h3
                have hA_no2 : ¬ HasClique A c c₂ 2 := fun hA2 =>
                  hno4 c₂ hc2_4 (hlift_part_tri c₂ A hA B hB C hC hAB hBC hAC h1 h2 h3 hA2)
                have hA_no3 : ¬ HasClique A c c₂ 3 := fun ⟨S, hSA, hSc, hScol⟩ => by
                  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S.card)
                  exact hA_no2 ⟨T, hTS.trans hSA, hTc, fun u hu v hv => hScol u (hTS hu) v (hTS hv)⟩
                simp [a₂, hA_no3, hA_no2]
              have hw_sum := weight_4_4_le_51 hcne hP2 hq_sym hq_2c hno_c1 hno_c2 a₁ a₂
                ha1_rng ha2_rng ha1_3 ha2_3 ha1_2_adj ha2_2_adj ha1_2_tri ha2_2_tri
              obtain ⟨_, h51, hb8, hb16, hb17, hb34⟩ := M_w44_bounds s t ht2
              have hc1_not3 : c₁ ∉ S3 := Finset.disjoint_right.mp hdisj hc1_4
              have hc2_not3 : c₂ ∉ S3 := Finset.disjoint_right.mp hdisj hc2_4
              have hc2_er : c₂ ∈ S4.erase c₁ := Finset.mem_erase.mpr ⟨hcne.symm, hc2_4⟩
              have hpart_w : ∀ A ∈ P, 3 * A.card ≤ w44 (a₁ A) (a₂ A) * M s (t - 2) := by
                intro A hA
                have hA_no33 : ¬ (a₁ A = 3 ∧ a₂ A = 3) := by
                  rintro ⟨h1, h2⟩
                  obtain ⟨B, hB'⟩ := Finset.card_pos.mp (by
                    rw [Finset.card_erase_of_mem hA]; omega : 0 < (P.erase A).card)
                  exact hcne ((ha2_3 A hA h2 B (Finset.mem_erase.mp hB').2
                    (Finset.mem_erase.mp hB').1).symm.trans
                    (ha1_3 A hA h1 B (Finset.mem_erase.mp hB').2 (Finset.mem_erase.mp hB').1))
                have hn1_e : a₁ A = 1 → ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v ≠ c₁ := by
                  intro h1 u hu v hv huv hc
                  have h2 : HasClique A c c₁ 2 := (hasClique_two_iff (fun x hx y hy =>
                    hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩
                  dsimp [a₁] at h1; split_ifs at h1 <;> omega
                have hn2_e : a₂ A = 1 → ∀ u ∈ A, ∀ v ∈ A, u ≠ v → c u v ≠ c₂ := by
                  intro h1 u hu v hv huv hc
                  have h2 : HasClique A c c₂ 2 := (hasClique_two_iff (fun x hx y hy =>
                    hsym x (hsubV A hA hx) y (hsubV A hA hy))).mpr ⟨u, hu, v, hv, huv, hc⟩
                  dsimp [a₂] at h1; split_ifs at h1 <;> omega
                have hn1_t : a₁ A = 2 → ¬ HasClique A c c₁ 3 := fun h2 h3 => by simp [a₁, h3] at h2
                have hn2_t : a₂ A = 2 → ¬ HasClique A c c₂ 3 := fun h2 h3 => by simp [a₂, h3] at h2
                have hcard_er2 : ((S4.erase c₁).erase c₂).card = t - 2 := by
                  rw [Finset.card_erase_of_mem hc2_er, Finset.card_erase_of_mem hc1_4, hS4]; omega
                rcases ha1_rng A hA with h1 | h1 | h1 <;> rcases ha2_rng A hA with h2 | h2 | h2
                · have hle := hpart_le A hA S3 ((S4.erase c₁).erase c₂)
                    (by rw [hS3, hcard_er2]; omega)
                    (Disjoint.mono_right ((Finset.erase_subset _ _).trans
                      (Finset.erase_subset _ _)) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ h3
                      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                          ⟨hn2_e h2 u hu v hv huv, Finset.mem_erase.mpr
                            ⟨hn1_e h1 u hu v hv huv, h4⟩⟩))
                    (fun d hd h => hno3 d hd (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [hS3, hcard_er2] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA (insert c₂ S3) ((S4.erase c₁).erase c₂)
                    (by rw [Finset.card_insert_of_notMem hc2_not3, hS3, hcard_er2]; omega)
                    (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                      Disjoint.mono_right ((Finset.erase_subset _ _).trans
                        (Finset.erase_subset _ _)) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcc : c u v = c₂
                      · exact Finset.mem_union_left _ (hcc ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                            ⟨hcc, Finset.mem_erase.mpr ⟨hn1_e h1 u hu v hv huv, h4⟩⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd3
                      · exact hn2_t h2 h
                      · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hc2_not3, hS3, hcard_er2] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA S3 (S4.erase c₁)
                    (by rw [Finset.card_erase_of_mem hc1_4, hS3, hS4]; omega)
                    (Disjoint.mono_right (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ h3
                      · exact Finset.mem_union_right _
                          (Finset.mem_erase.mpr ⟨hn1_e h1 u hu v hv huv, h4⟩))
                    (fun d hd h => hno3 d hd (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_erase_of_mem hc1_4, hS3, hS4] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA (insert c₁ S3) ((S4.erase c₁).erase c₂)
                    (by rw [Finset.card_insert_of_notMem hc1_not3, hS3, hcard_er2]; omega)
                    (Finset.disjoint_insert_left.mpr
                      ⟨fun h => Finset.notMem_erase c₁ S4 (Finset.mem_erase.mp h).2,
                      Disjoint.mono_right ((Finset.erase_subset _ _).trans
                        (Finset.erase_subset _ _)) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcc : c u v = c₁
                      · exact Finset.mem_union_left _ (hcc ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                            ⟨hn2_e h2 u hu v hv huv, Finset.mem_erase.mpr ⟨hcc, h4⟩⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd3
                      · exact hn1_t h1 h
                      · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hc1_not3, hS3, hcard_er2] at hle
                  simp [w44, h1, h2]; omega
                · have hc1_ni : c₁ ∉ insert c₂ S3 := by simp [hcne, hc1_not3]
                  have hle := hpart_le A hA (insert c₁ (insert c₂ S3)) ((S4.erase c₁).erase c₂)
                    (by rw [Finset.card_insert_of_notMem hc1_ni,
                      Finset.card_insert_of_notMem hc2_not3,
                      hS3, hcard_er2]; omega)
                    (Finset.disjoint_insert_left.mpr
                      ⟨fun h => Finset.notMem_erase c₁ S4 (Finset.mem_erase.mp h).2,
                       Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                         Disjoint.mono_right ((Finset.erase_subset _ _).trans
                           (Finset.erase_subset _ _)) hdisj⟩⟩)
                    (fun u hu v hv huv => by
                      by_cases hcc1 : c u v = c₁
                      · exact Finset.mem_union_left _ (hcc1 ▸ Finset.mem_insert_self _ _)
                      · by_cases hcc2 : c u v = c₂
                        · exact Finset.mem_union_left _
                            (Finset.mem_insert_of_mem (hcc2 ▸ Finset.mem_insert_self _ _))
                        · rcases Finset.mem_union.mp
                            (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv) with h3 | h4
                          · exact Finset.mem_union_left _
                              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3))
                          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                              ⟨hcc2, Finset.mem_erase.mpr ⟨hcc1, h4⟩⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd'
                      · exact hn1_t h1 h
                      · rcases Finset.mem_insert.mp hd' with rfl | hd3
                        · exact hn2_t h2 h
                        · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hc1_ni, Finset.card_insert_of_notMem hc2_not3,
                    hS3, hcard_er2, show s + 1 + 1 = s + 2 by omega] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA (insert c₁ S3) (S4.erase c₁)
                    (by rw [Finset.card_insert_of_notMem hc1_not3, Finset.card_erase_of_mem hc1_4,
                      hS3, hS4]; omega)
                    (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                      Disjoint.mono_right (Finset.erase_subset _ _) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcc : c u v = c₁
                      · exact Finset.mem_union_left _ (hcc ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcc, h4⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd3
                      · exact hn1_t h1 h
                      · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hc1_not3,
                    Finset.card_erase_of_mem hc1_4, hS3, hS4] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA S3 (S4.erase c₂)
                    (by rw [Finset.card_erase_of_mem hc2_4, hS3, hS4]; omega)
                    (Disjoint.mono_right (Finset.erase_subset _ _) hdisj)
                    (fun u hu v hv huv => by
                      rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                        with h3 | h4
                      · exact Finset.mem_union_left _ h3
                      · exact Finset.mem_union_right _
                          (Finset.mem_erase.mpr ⟨hn2_e h2 u hu v hv huv, h4⟩))
                    (fun d hd h => hno3 d hd (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_erase_of_mem hc2_4, hS3, hS4] at hle
                  simp [w44, h1, h2]; omega
                · have hle := hpart_le A hA (insert c₂ S3) (S4.erase c₂)
                    (by rw [Finset.card_insert_of_notMem hc2_not3, Finset.card_erase_of_mem hc2_4,
                      hS3, hS4]; omega)
                    (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
                      Disjoint.mono_right (Finset.erase_subset _ _) hdisj⟩)
                    (fun u hu v hv huv => by
                      by_cases hcc : c u v = c₂
                      · exact Finset.mem_union_left _ (hcc ▸ Finset.mem_insert_self _ _)
                      · rcases Finset.mem_union.mp (hcol u (hsubV A hA hu) v (hsubV A hA hv) huv)
                          with h3 | h4
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h3)
                        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcc, h4⟩))
                    (fun d hd h => by
                      rcases Finset.mem_insert.mp hd with rfl | hd3
                      · exact hn2_t h2 h
                      · exact hno3 d hd3 (hasClique_mono (hsubV A hA) h))
                    (fun d hd h => hno4 d (Finset.mem_erase.mp hd).2
                      (hasClique_mono (hsubV A hA) h))
                  rw [Finset.card_insert_of_notMem hc2_not3,
                    Finset.card_erase_of_mem hc2_4, hS3, hS4] at hle
                  simp [w44, h1, h2]; omega
                · exact absurd ⟨h1, h2⟩ hA_no33
              have hsum := Finset.sum_le_sum hpart_w
              rw [← Finset.mul_sum, ← Finset.sum_mul, ← hVcard_sum] at hsum
              have hle51 : (∑ A ∈ P, w44 (a₁ A) (a₂ A)) * M s (t - 2) ≤ 51 * M s (t - 2) :=
                Nat.mul_le_mul_right _ hw_sum
              omega

theorem BR.solution : Boundless.Problems.Curated.GallaiRamseyCompleteGraphs.SmallT := by
  intro k t hk ht3 ht4 n hlt c hc
  by_contra hno
  push Not at hno
  rcases hno with ⟨hnor, hnom⟩
  have hnr : NoRainbow (Finset.univ : Finset (Fin n)) c := by
    intro x _ y _ z _ hxy hyz hxz
    by_contra h
    push Not at h
    exact hnor ⟨x, y, z, hxy, hyz, hxz, h.1, h.2.1, h.2.2⟩
  have hsym : SymCol (Finset.univ : Finset (Fin n)) c := fun u _ v _ => hc u v
  have ht_cases : t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl
  · have hM_eq : extremalOrder k 3 = M k 0 := by
      unfold extremalOrder M M3
      rw [ramsey_three]
      by_cases he : k % 2 = 0
      · simp [he]
      · have hd : (k - 1) / 2 = k / 2 := by omega
        simp [he, hd]
    have hle := gallai_mixed_bound k k 0 (by omega) Finset.univ c Finset.univ ∅
      (by simp) (by simp) (Finset.disjoint_empty_right _) hsym hnr
      (fun u _ v _ _ => Finset.mem_union_left _ (Finset.mem_univ _))
      (fun col _ ⟨S, _, hcard, hS⟩ => hnom ⟨S, hcard, col, hS⟩)
      (fun col hc => absurd hc (Finset.notMem_empty _))
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    rw [hM_eq] at hlt
    omega
  · have hM_eq : extremalOrder k 4 = M 0 k := by
      unfold extremalOrder M M3
      rw [ramsey_four]
      by_cases he : k % 2 = 0
      · simp [he]
      · have hd : (k - 1) / 2 = k / 2 := by omega
        simp [he, hd]
    have hle := gallai_mixed_bound (2 * k) 0 k (by omega) Finset.univ c ∅ Finset.univ
      (by simp) (by simp) (Finset.disjoint_empty_left _) hsym hnr
      (fun u _ v _ _ => Finset.mem_union_right _ (Finset.mem_univ _))
      (fun col hc => absurd hc (Finset.notMem_empty _))
      (fun col _ ⟨S, _, hcard, hS⟩ => hnom ⟨S, hcard, col, hS⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    rw [hM_eq] at hlt
    omega

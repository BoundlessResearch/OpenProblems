import Boundless.Problems.Curated.ObliviousLocalSetAgreementRadius

open Boundless.Problems.Curated.ObliviousLocalSetAgreementRadius in
theorem BR.solution : Boundless.Problems.Curated.ObliviousLocalSetAgreementRadius.Goal := by
  -- components consist of correct nodes
  have hsc : ∀ {t : ℕ} (G : SimpleGraph (Fin 4)) (φ : CrashPattern 4 t) (c v : Fin 4),
      SameComponent G φ c v → v ∉ φ.faulty := by
    intro t G φ c v h
    obtain ⟨hc, hr⟩ := h
    induction hr with
    | refl => exact hc
    | tail _ hbc _ => exact hbc.2.1
  -- validity of the smallest-index rule
  have hval : ∀ (x : Fin 4 → ℕ) (w : Fin 4 → Option ℕ),
      (∀ u, w u = none ∨ w u = some (x u)) → (∃ v, w v ≠ none) →
      ∃ u, (w 0).getD ((w 1).getD ((w 2).getD ((w 3).getD 0))) = x u := by
    intro x w h hex
    rcases h 0 with h0 | h0
    · rcases h 1 with h1 | h1
      · rcases h 2 with h2 | h2
        · rcases h 3 with h3 | h3
          · exfalso
            obtain ⟨v, hv⟩ := hex
            rcases v with ⟨_ | _ | _ | _ | k, hk⟩ <;>
              first | exact hv h0 | exact hv h1 | exact hv h2 | exact hv h3 | omega
          · exact ⟨3, by simp [h0, h1, h2, h3]⟩
        · exact ⟨2, by simp [h0, h1, h2]⟩
      · exact ⟨1, by simp [h0, h1]⟩
    · exact ⟨0, by simp [h0]⟩
  refine ⟨4, ⊤, SimpleGraph.connected_top, 2, 2, 1, by decide, ?_,
    fun _ w => (w 0).getD ((w 1).getD ((w 2).getD ((w 3).getD 0))), ?_⟩
  · -- radius(K4, 2, 2) > 1
    rintro ⟨S, ⟨s, hs⟩, hcard, h⟩
    have h2 : 1 < (Finset.univ \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp at this; omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 h2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hc hd
    have hF : (Finset.univ \ ({c, d} : Finset (Fin 4))).card ≤ 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({c, d} : Finset (Fin 4)))
      rw [Finset.card_pair hcd] at this; simp at this; omega
    have hsc' : s ≠ c := fun e => hc (e ▸ hs)
    have hsd : s ≠ d := fun e => hd (e ▸ hs)
    have key := h ⟨Finset.univ \ {c, d}, hF, fun _ => 1, fun _ => {c}⟩ c
    have hcF : c ∉ (Finset.univ \ ({c, d} : Finset (Fin 4))) := by simp
    have hdF : d ∉ (Finset.univ \ ({c, d} : Finset (Fin 4))) := by simp
    have hSF : ∀ u ∈ S, u ∈ (Finset.univ \ ({c, d} : Finset (Fin 4))) := by
      intro u hu
      have : u ≠ c := fun e => hc (e ▸ hu)
      have : u ≠ d := fun e => hd (e ▸ hu)
      simp [*]
    have hfl2 : Floods (⊤ : SimpleGraph (Fin 4)) S
        ⟨Finset.univ \ {c, d}, hF, fun _ => 1, fun _ => {c}⟩ c 2 := by
      intro v hv
      have hvF := hsc _ _ _ _ hv
      have hv' : v = c ∨ v = d := by
        by_contra hh
        have hh' := not_or.1 hh
        exact hvF (by simp [hh'.1, hh'.2])
      have h1 : heard (⊤ : SimpleGraph (Fin 4))
          (⟨Finset.univ \ {c, d}, hF, fun _ => 1, fun _ => {c}⟩ : CrashPattern 4 2) 1 s c :=
        Or.inr ⟨s, rfl, (SimpleGraph.top_adj s c).2 hsc',
          Or.inr (Or.inr ⟨rfl, Finset.mem_singleton_self c⟩)⟩
      refine ⟨s, hs, ?_⟩
      rcases hv' with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr ⟨c, h1, (SimpleGraph.top_adj c v).2 hcd, Or.inl hcF⟩
    have hfl1 := key ⟨2, hfl2⟩
    have hcd' : SameComponent (⊤ : SimpleGraph (Fin 4))
        (⟨Finset.univ \ {c, d}, hF, fun _ => 1, fun _ => {c}⟩ : CrashPattern 4 2) c d :=
      ⟨hcF, Relation.ReflTransGen.single ⟨hcF, hdF, (SimpleGraph.top_adj c d).2 hcd⟩⟩
    obtain ⟨s', hs', hh⟩ := hfl1 d hcd'
    rcases hh with h0 | ⟨w, hw, hdel⟩
    · exact hd (h0 ▸ hs')
    · have hw' : s' = w := hw
      subst hw'
      rcases hdel.2 with h | h | h
      · exact h (hSF s' hs')
      · exact absurd h (lt_irrefl 1)
      · exact Ne.symm hcd (Finset.mem_singleton.1 h.2)
  · intro x φ
    have hcorr : ∀ v u, u ∉ φ.faulty → heard (⊤ : SimpleGraph (Fin 4)) φ 1 u v := by
      intro v u hu
      by_cases huv : u = v
      · subst huv; exact Or.inl rfl
      · exact Or.inr ⟨u, rfl, (SimpleGraph.top_adj u v).2 huv, Or.inl hu⟩
    refine ⟨fun v _ => ?_, fun c _ => ?_⟩
    · apply hval x
      · intro u
        unfold view
        split_ifs <;> simp
      · refine ⟨v, ?_⟩
        have : heard (⊤ : SimpleGraph (Fin 4)) φ 1 v v := Or.inl rfl
        simp [view, this]
    · by_cases hF : 2 ≤ φ.faulty.card
      · refine ⟨(Finset.univ \ φ.faulty).image
          (fun v => ((view ⊤ φ 1 x v) 0).getD (((view ⊤ φ 1 x v) 1).getD
            (((view ⊤ φ 1 x v) 2).getD (((view ⊤ φ 1 x v) 3).getD 0)))), ?_, ?_⟩
        · refine Finset.card_image_le.trans ?_
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ φ.faulty)
          simp at this; omega
        · intro v hv
          exact Finset.mem_image_of_mem _ (by simpa using hsc _ _ _ _ hv)
      · have hle : φ.faulty.card ≤ 1 := by omega
        let full : Fin 4 → Option ℕ := fun u => some (x u)
        let part : Fin 4 → Option ℕ := fun u => if u ∈ φ.faulty then none else some (x u)
        refine ⟨{(full 0).getD ((full 1).getD ((full 2).getD ((full 3).getD 0))),
          (part 0).getD ((part 1).getD ((part 2).getD ((part 3).getD 0)))}, ?_, ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · intro v hv
          have hvc := hsc _ _ _ _ hv
          have hview : view ⊤ φ 1 x v = full ∨ view ⊤ φ 1 x v = part := by
            by_cases hall : ∀ u, heard (⊤ : SimpleGraph (Fin 4)) φ 1 u v
            · left; funext u; simp [view, hall u, full]
            · right
              obtain ⟨u0, hu0⟩ := not_forall.1 hall
              have hu0F : u0 ∈ φ.faulty := by
                by_contra hh; exact hu0 (hcorr v u0 hh)
              funext u
              by_cases hu : u ∈ φ.faulty
              · have : u = u0 := Finset.card_le_one.1 hle u hu u0 hu0F
                subst this
                simp [view, hu0, hu, part]
              · simp [view, hcorr v u hu, hu, part]
          rcases hview with e | e
          · simp only [e]; exact Finset.mem_insert_self _ _
          · simp only [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

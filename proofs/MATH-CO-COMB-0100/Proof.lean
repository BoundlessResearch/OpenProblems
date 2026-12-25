import Boundless.Problems.ReserveLean.W45GraphicsPqLinearDensity

namespace BRPQ
open BoundlessResearch.Round45

def inside {n : Nat} (G : FiniteGraph n) (W : Finset (Fin n)) : FiniteGraph n :=
  G.filter (fun e => e.val.1 ∈ W ∧ e.val.2 ∈ W)

theorem top_subset {n : Nat} (rank : Fin n ≃ Fin n) (U : Finset (Fin n)) :
    ∀ m, m ≤ U.card → ∃ Z ⊆ U, Z.card = m ∧ ∀ a ∈ U, a ∉ Z → ∀ b ∈ Z, rank a < rank b := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨Z, hZU, hZc, hZ⟩ := ih (by omega)
    have hne : (U \ Z).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_eq_card hZU
      omega
    obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image (U \ Z) rank hne
    rw [Finset.mem_sdiff] at hc
    refine ⟨insert c Z, Finset.insert_subset hc.1 hZU, ?_, ?_⟩
    · simp [hc.2, hZc]
    · intro a ha haZ b hb
      rw [Finset.mem_insert, not_or] at haZ
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact lt_of_le_of_ne (hcmax a (Finset.mem_sdiff.mpr ⟨ha, haZ.2⟩))
          (fun h => haZ.1 (rank.injective h))
      · exact hZ a ha haZ.2 b hb

theorem hall_step {n : Nat} (G : FiniteGraph n) (β : Type) [Fintype β] [DecidableEq β]
    (U : Finset (Fin n))
    (hmax : ∀ W : Finset (Fin n), ((inside G W).card : ℤ) - (Fintype.card β) * W.card
        ≤ (inside G U).card - (Fintype.card β) * U.card) :
    ∃ F : {u // u ∈ U} × β → Edge n, Function.Injective F ∧
      ∀ x, F x ∈ inside G U ∧ ((F x).val.1 = x.1.val ∨ (F x).val.2 = x.1.val) := by
  classical
  let T : {u // u ∈ U} × β → Finset (Edge n) := fun x =>
    (inside G U).filter (fun e => e.val.1 = x.1.val ∨ e.val.2 = x.1.val)
  have hall : ∀ s : Finset ({u // u ∈ U} × β), s.card ≤ (s.biUnion T).card := by
    intro s
    let S : Finset (Fin n) := s.image (fun x => x.1.val)
    have h1 : s.card ≤ Fintype.card β * S.card := by
      apply Finset.card_le_mul_card_image
      intro b _
      calc (s.filter (fun a => a.1.val = b)).card ≤ (Finset.univ : Finset β).card := by
            apply Finset.card_le_card_of_injOn (fun a => a.2)
            · intro a _; simp
            · intro a ha a' ha' h
              have ha := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
              have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha')
              exact Prod.ext (Subtype.ext (ha.2.trans ha'.2.symm)) h
        _ = Fintype.card β := Finset.card_univ
    have hSU : S ⊆ U := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact x.1.2
    have h2 := hmax (U \ S)
    have hc := Finset.card_sdiff_add_card_eq_card hSU
    have h3 : inside G U ⊆ s.biUnion T ∪ inside G (U \ S) := by
      intro e he
      have he' := he
      simp only [inside, Finset.mem_filter] at he'
      rw [Finset.mem_union]
      by_cases h1 : e.val.1 ∈ S
      · left
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h1
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨he, Or.inl hxe.symm⟩⟩
      · by_cases h2 : e.val.2 ∈ S
        · left
          obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h2
          exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨he, Or.inr hxe.symm⟩⟩
        · right
          simp only [inside, Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨he'.1, ⟨he'.2.1, h1⟩, ⟨he'.2.2, h2⟩⟩
    have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 : ((U \ S).card : ℤ) = U.card - S.card := by omega
    rw [h5] at h2
    have h1' : (s.card : ℤ) ≤ Fintype.card β * S.card := by exact_mod_cast h1
    have h4' : ((inside G U).card : ℤ) ≤ (s.biUnion T).card + (inside G (U \ S)).card := by
      exact_mod_cast h4
    have : (s.card : ℤ) ≤ (s.biUnion T).card := by nlinarith
    exact_mod_cast this
  obtain ⟨F, hF1, hF2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hall
  refine ⟨F, hF1, fun x => ?_⟩
  have := hF2 x
  simp only [T, Finset.mem_filter] at this
  exact this


theorem endpoints_lr {n : Nat} (rank : Fin n ≃ Fin n) (e : Edge n) (x z : Fin n)
    (h : (e.val.1 = x ∧ e.val.2 = z) ∨ (e.val.1 = z ∧ e.val.2 = x)) (hxz : rank x < rank z) :
    left rank e = rank x ∧ right rank e = rank z := by
  unfold left right
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact ⟨min_eq_left hxz.le, max_eq_right hxz.le⟩
  · rw [h1, h2]; exact ⟨min_eq_right hxz.le, max_eq_left hxz.le⟩

theorem other_inj {n : Nat} (z : Fin n) (e e' : Edge n)
    (he : e.val.1 = z ∨ e.val.2 = z) (he' : e'.val.1 = z ∨ e'.val.2 = z)
    (h : (if e.val.1 = z then e.val.2 else e.val.1) = (if e'.val.1 = z then e'.val.2 else e'.val.1)) :
    e = e' := by
  have l1 := e.2
  have l2 := e'.2
  apply Subtype.ext
  by_cases h1 : e.val.1 = z <;> by_cases h2 : e'.val.1 = z <;> split_ifs at h
  · exact Prod.ext (h1.trans h2.symm) h
  · have h2' : e'.val.2 = z := he'.resolve_left h2
    exfalso
    have : e.val.1 < e.val.1 := by
      calc e.val.1 < e.val.2 := l1
        _ = e'.val.1 := h
        _ < e'.val.2 := l2
        _ = e.val.1 := h2'.trans h1.symm
    exact lt_irrefl _ this
  · have h1' : e.val.2 = z := he.resolve_left h1
    exfalso
    have : e'.val.1 < e'.val.1 := by
      calc e'.val.1 < e'.val.2 := l2
        _ = e.val.1 := h.symm
        _ < e.val.2 := l1
        _ = e'.val.1 := h1'.trans h2.symm
    exact lt_irrefl _ this
  · exact Prod.ext h ((he.resolve_left h1).trans (he'.resolve_left h2).symm)

end BRPQ

open BoundlessResearch.Round45 BRPQ in
theorem BR.solution : PriorityQueueLinearDensity := by
  classical
  refine ⟨fun k => (k + 1) * (k + 1), ?_⟩
  intro n G k hPQ
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨U, -, hU⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun W => ((inside G W).card : ℤ) - (Fintype.card (Fin (k + 1) × Fin (k + 1)) : ℕ) * W.card)
    ⟨Finset.univ, Finset.mem_univ _⟩
  have hcardβ : Fintype.card (Fin (k + 1) × Fin (k + 1)) = (k + 1) * (k + 1) := by simp
  have hUpos : ((inside G U).card : ℤ) > (k + 1) * (k + 1) * U.card := by
    have h := hU Finset.univ (Finset.mem_univ _)
    have hin : inside G Finset.univ = G := by
      ext e; simp [inside]
    rw [hin, hcardβ] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have : ((k + 1) * (k + 1) * n : ℤ) < G.card := by exact_mod_cast hlt
    push_cast at h
    linarith
  have hUcard : k + 1 ≤ U.card := by
    by_contra hc
    rw [not_le] at hc
    have hsq : (inside G U).card ≤ U.card * U.card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun e => e.val)
      · intro e he
        have he := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨he.2.1, he.2.2⟩)
      · intro a _ b _ h; exact Subtype.ext h
    have h1 : ((inside G U).card : ℤ) ≤ U.card * U.card := by exact_mod_cast hsq
    have h2 : (U.card : ℤ) ≤ k := by exact_mod_cast (by omega : U.card ≤ k)
    have h3 : (0 : ℤ) ≤ U.card := by positivity
    have h4 : (U.card : ℤ) * U.card ≤ k * U.card := mul_le_mul_of_nonneg_right h2 h3
    have h5 : (k : ℤ) * U.card ≤ (k + 1) * (k + 1) * U.card := by nlinarith
    linarith
  obtain ⟨F, hFinj, hFmem⟩ := hall_step G (Fin (k + 1) × Fin (k + 1)) U
    (fun W => hU W (Finset.mem_univ _))
  -- colour of an edge
  let col : Edge n → ℕ := fun e => if h : ∃ x, F x = e then ((Classical.choose h).2.1 : ℕ) else 0
  have hcol : ∀ x, col (F x) = (x.2.1 : ℕ) := by
    intro x
    have h : ∃ y, F y = F x := ⟨x, rfl⟩
    simp only [col]
    split
    · next h' => rw [hFinj (Classical.choose_spec h')]
    · next h' => exact absurd h h'
  let weight : PresentEdge G → ℝ := fun e => -((col e.val : ℕ) : ℝ)
  obtain ⟨rank, page, hval⟩ := hPQ weight
  obtain ⟨Z, hZU, hZc, hZtop⟩ := top_subset rank U (k + 1) hUcard
  let pos : Fin n → ℕ := fun z => (Z.filter (fun z' => rank z' < rank z)).card
  have hposlt : ∀ z ∈ Z, pos z ≤ k := by
    intro z hz
    have : (Z.filter (fun z' => rank z' < rank z)) ⊂ Z := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hz' : z ∈ Z.filter (fun z' => rank z' < rank z) := by rw [h]; exact hz
      simp at hz'
    have := Finset.card_lt_card this
    simp only [pos]; omega
  have hposmono : ∀ a ∈ Z, ∀ b ∈ Z, rank a < rank b → pos a < pos b := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => ?_⟩
    · intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans hab⟩
    · have : a ∈ Z.filter (fun z' => rank z' < rank b) := by simp [ha, hab]
      rw [← h] at this
      simp at this
  let posF : Fin n → Fin (k + 1) := fun z => ⟨min (pos z) k, by omega⟩
  -- key claim: each z ∈ Z has an edge of colour pos z to U \ Z
  have claim : ∀ z ∈ Z, ∃ e : Edge n, e ∈ G ∧ col e = pos z ∧
      ∃ x ∈ U, x ∉ Z ∧ ((e.val.1 = x ∧ e.val.2 = z) ∨ (e.val.1 = z ∧ e.val.2 = x)) := by
    intro z hz
    let E : Fin (k + 1) → Edge n := fun s => F (⟨z, hZU hz⟩, posF z, s)
    let oth : Fin (k + 1) → Fin n := fun s =>
      if (E s).val.1 = z then (E s).val.2 else (E s).val.1
    have hinc : ∀ s, (E s).val.1 = z ∨ (E s).val.2 = z := fun s => (hFmem _).2
    have hothU : ∀ s, oth s ∈ U := by
      intro s
      have h := (hFmem (⟨z, hZU hz⟩, posF z, s)).1
      simp only [inside, Finset.mem_filter] at h
      simp only [oth]
      split_ifs
      · exact h.2.2
      · exact h.2.1
    have hothne : ∀ s, oth s ≠ z := by
      intro s h
      have l := (E s).2
      simp only [oth] at h
      split_ifs at h with h1
      · rw [h1, h] at l; exact lt_irrefl _ l
      · rcases hinc s with h2 | h2
        · exact h1 h2
        · rw [h, h2] at l; exact lt_irrefl _ l
    by_cases hall : ∀ s, oth s ∈ Z
    · exfalso
      have hlt' : (Z.erase z).card < (Finset.univ : Finset (Fin (k + 1))).card := by
        rw [Finset.card_erase_of_mem hz, hZc]; simp
      obtain ⟨s, -, s', -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt'
        (f := oth) (fun s _ => Finset.mem_erase.mpr ⟨hothne s, hall s⟩)
      apply hne
      have := other_inj z (E s) (E s') (hinc s) (hinc s') heq
      have := hFinj this
      simp only [Prod.mk.injEq] at this
      exact this.2.2
    · obtain ⟨s, hs⟩ := not_forall.mp hall
      refine ⟨E s, ?_, ?_, oth s, hothU s, hs, ?_⟩
      · have h := (hFmem (⟨z, hZU hz⟩, posF z, s)).1
        simp only [inside, Finset.mem_filter] at h
        exact h.1
      · show col (F _) = pos z
        rw [hcol]
        show min (pos z) k = pos z
        have := hposlt z hz
        omega
      · simp only [oth]
        split_ifs with h1
        · exact Or.inr ⟨h1, rfl⟩
        · exact Or.inl ⟨rfl, (hinc s).resolve_left h1⟩
  choose g hgG hgcol x hxU hxZ hgends using claim
  let pg : {z // z ∈ Z} → Fin k := fun z => page ⟨g z.1 z.2, hgG z.1 z.2⟩
  have key : ∀ a b : {z // z ∈ Z}, rank a.1 < rank b.1 → pg a ≠ pg b := by
    intro a b hab hpg
    have hxa := hZtop (x a.1 a.2) (hxU a.1 a.2) (hxZ a.1 a.2) a.1 a.2
    have hxb := hZtop (x b.1 b.2) (hxU b.1 b.2) (hxZ b.1 b.2) a.1 a.2
    have hxb' := hZtop (x b.1 b.2) (hxU b.1 b.2) (hxZ b.1 b.2) b.1 b.2
    obtain ⟨-, hra⟩ := endpoints_lr rank (g a.1 a.2) _ _ (hgends a.1 a.2) hxa
    obtain ⟨hlb, hrb⟩ := endpoints_lr rank (g b.1 b.2) _ _ (hgends b.1 b.2) hxb'
    apply hval ⟨g a.1 a.2, hgG a.1 a.2⟩ ⟨g b.1 b.2, hgG b.1 b.2⟩ hpg
    refine ⟨?_, ?_, ?_⟩
    · simp only [weight, hgcol]
      have := hposmono a.1 a.2 b.1 b.2 hab
      have : ((pos a.1 : ℕ) : ℝ) < (pos b.1 : ℝ) := by exact_mod_cast this
      linarith
    · simp only [hra, hrb]; exact hab
    · simp only [hra, hlb]; exact hxb
  have hlt2 : (Finset.univ : Finset (Fin k)).card < Z.attach.card := by
    simp [hZc]
  obtain ⟨a, -, b, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt2
    (f := pg) (fun _ _ => Finset.mem_univ _)
  rcases lt_trichotomy (rank a.1) (rank b.1) with h | h | h
  · exact key a b h heq
  · exact hne (Subtype.ext (rank.injective h))
  · exact key b a h heq.symm

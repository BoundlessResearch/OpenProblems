import Boundless.Problems.Curated.ErdosRothschildBooks
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

namespace ErdosRothschildBooksLower

open SimpleGraph Finset
open Boundless.Problems.Curated.ErdosRothschildBooks

private lemma edgeFinset_card_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ n ^ 2 := by
  have h1 : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  have h2 : Fintype.card (Sym2 (Fin n)) = n * (n + 1) / 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have h3 : n * (n + 1) / 2 ≤ n ^ 2 := by
    rw [sq]
    rcases n with _ | k
    · simp
    · have hk : (k + 1) * (k + 2) ≤ 2 * ((k + 1) * (k + 1)) := by nlinarith
      exact Nat.div_le_of_le_mul hk
  exact h1.trans (h2.le.trans h3)

private lemma nonDiag_sym2_card_le_three {α : Type*} [DecidableEq α] {t : Finset α}
    (ht : t.card = 3) : (t.sym2.filter (fun e => ¬ e.IsDiag)).card ≤ 3 := by
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp ht
  have hsub :
      ({a, b, c} : Finset α).sym2.filter (fun e => ¬ e.IsDiag) ⊆
        {s(a, b), s(a, c), s(b, c)} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_insert,
      Finset.mem_singleton] at he
    obtain ⟨hmem, hnd⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hx := hmem x (Sym2.mem_mk_left x y)
      have hy := hmem y (Sym2.mem_mk_right x y)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; rfl
      · right; left; rfl
      · left; exact Sym2.eq_swap
      · exact absurd rfl hxy
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; exact Sym2.eq_swap
      · exact absurd rfl hxy
  exact (Finset.card_le_card hsub).trans (by
    calc ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 α)).card
        ≤ ({s(a, c), s(b, c)} : Finset (Sym2 α)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({s(b, c)} : Finset (Sym2 α)).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp)

private lemma triangles_containing_edge_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    ((G.cliqueFinset 3).filter (fun t => s(u, v) ∈ t.sym2)).card ≤ bookSize G u v := by
  classical
  have hsub :
      (G.cliqueFinset 3).filter (fun t => s(u, v) ∈ t.sym2) ⊆
        (G.neighborSet u ∩ G.neighborSet v).toFinset.image
          (fun w => ({u, v, w} : Finset (Fin n))) := by
    intro t ht
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff,
      Finset.mem_sym2_iff] at ht
    obtain ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hmem⟩ := ht
    have hu : u ∈ ({a, b, c} : Finset (Fin n)) := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ ({a, b, c} : Finset (Fin n)) := hmem v (Sym2.mem_mk_right u v)
    have hne : u ≠ v := huv.ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    simp only [Finset.mem_image, Set.mem_toFinset, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨c, ⟨hac, hbc⟩, rfl⟩
    · exact ⟨b, ⟨hab, hbc.symm⟩, by ext x; simp [or_comm]⟩
    · exact ⟨c, ⟨hbc, hac⟩, by ext x; simp [or_left_comm]⟩
    · exact absurd rfl hne
    · exact ⟨a, ⟨hab.symm, hac.symm⟩, by ext x; simp [or_left_comm, or_comm]⟩
    · exact ⟨b, ⟨hbc.symm, hab⟩, by ext x; simp [or_left_comm, or_comm]⟩
    · exact ⟨a, ⟨hac.symm, hab.symm⟩, by ext x; simp [or_left_comm, or_comm]⟩
    · exact absurd rfl hne
  have hcard :
      ((G.cliqueFinset 3).filter (fun t => s(u, v) ∈ t.sym2)).card ≤
        (G.neighborSet u ∩ G.neighborSet v).toFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa [bookSize, Set.ncard_eq_toFinset_card'] using hcard

private lemma triangles_containing_sym2_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {m : ℕ} (hbook : ∀ u v : Fin n, G.Adj u v → bookSize G u v ≤ m)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    ((G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)).card ≤ m := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    exact (triangles_containing_edge_le G huv).trans (hbook u v huv)

private lemma cliqueFinset_card_le {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hbook : ∀ u v : Fin n, G.Adj u v → bookSize G u v ≤ m) :
    (G.cliqueFinset 3).card ≤ m * n ^ 2 := by
  have hsub :
      G.cliqueFinset 3 ⊆
        G.edgeFinset.biUnion (fun e => (G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)) := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht
    refine Finset.mem_biUnion.mpr ⟨s(a, b), G.mem_edgeFinset.mpr hab, ?_⟩
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_sym2_iff]
    refine ⟨(SimpleGraph.is3Clique_iff).mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
    intro x hx
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  have h1 :
      (G.cliqueFinset 3).card ≤
        ∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 :
      ∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun t => e ∈ t.sym2)).card ≤
        ∑ _e ∈ G.edgeFinset, m :=
    Finset.sum_le_sum (fun e he => triangles_containing_sym2_le G hbook he)
  have h3 : ∑ _e ∈ G.edgeFinset, m = G.edgeFinset.card * m := by simp
  calc (G.cliqueFinset 3).card ≤ G.edgeFinset.card * m := h1.trans (h2.trans h3.le)
    _ = m * G.edgeFinset.card := Nat.mul_comm _ _
    _ ≤ m * n ^ 2 := Nat.mul_le_mul_left m (edgeFinset_card_le_sq G)

private def EdgeDisj {n : ℕ} (T : Finset (Finset (Fin n))) : Prop :=
  ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∀ e : Sym2 (Fin n), ¬ e.IsDiag → e ∈ t₁.sym2 → e ∉ t₂.sym2

private lemma exists_large_edgeDisj {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : EveryEdgeInTriangle G)
    (hbook : ∀ u v : Fin n, G.Adj u v → bookSize G u v ≤ m) :
    ∃ T ⊆ G.cliqueFinset 3, EdgeDisj T ∧ G.edgeFinset.card ≤ 9 * m * T.card := by
  classical
  let valid : Finset (Finset (Finset (Fin n))) :=
    (G.cliqueFinset 3).powerset.filter (fun T => EdgeDisj T)
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro t₁ ht₁
    exact (Finset.notMem_empty t₁ ht₁).elim
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image valid Finset.card hne
  have hTsub : T ⊆ G.cliqueFinset 3 :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hTmem).1
  have hTdisj : EdgeDisj T := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, hTsub, hTdisj, ?_⟩
  let S : Finset (Sym2 (Fin n)) :=
    T.biUnion (fun t => t.sym2.filter (fun e => ¬ e.IsDiag))
  have hSsub : S ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨t, htT, het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hemem, hnd⟩ := Finset.mem_filter.mp het
    have ht3 : G.IsNClique 3 t := (SimpleGraph.mem_cliqueFinset_iff).mp (hTsub htT)
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hx : x ∈ t := (Finset.mem_sym2_iff.mp hemem) x (Sym2.mem_mk_left x y)
      have hy : y ∈ t := (Finset.mem_sym2_iff.mp hemem) y (Sym2.mem_mk_right x y)
      exact G.mem_edgeFinset.mpr (ht3.1 hx hy hxy)
  have hScard : S.card ≤ 3 * T.card := by
    calc S.card ≤ ∑ t ∈ T, (t.sym2.filter (fun e => ¬ e.IsDiag)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, 3 := Finset.sum_le_sum (fun t ht =>
          nonDiag_sym2_card_le_three ((SimpleGraph.mem_cliqueFinset_iff).mp (hTsub ht)).2)
      _ = 3 * T.card := by simp [Nat.mul_comm]
  have hEsub :
      G.edgeFinset ⊆
        S.biUnion (fun e' =>
          ((G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2)).biUnion
            (fun t => t.sym2.filter (fun e => ¬ e.IsDiag))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      obtain ⟨w, huw, hvw⟩ := htri u v huv
      let t₀ : Finset (Fin n) := {u, v, w}
      have ht₀ : t₀ ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
        exact ⟨u, v, w, huv, huw, hvw, rfl⟩
      have he_in_t₀ : s(u, v) ∈ t₀.sym2 := by
        rw [Finset.mem_sym2_iff]
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp [t₀]
      have hnd_e : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by
        simpa [Sym2.mk_isDiag_iff] using huv.ne
      have hshare : ∃ e' ∈ S, e' ∈ t₀.sym2 := by
        by_cases ht₀T : t₀ ∈ T
        · exact ⟨s(u, v), Finset.mem_biUnion.mpr ⟨t₀, ht₀T,
            Finset.mem_filter.mpr ⟨he_in_t₀, hnd_e⟩⟩, he_in_t₀⟩
        · by_contra hno
          push Not at hno
          have hdisj' : EdgeDisj (insert t₀ T) := by
            intro t₁ ht₁ t₂ ht₂ hne e' hnd' he'₁ he'₂
            rcases Finset.mem_insert.mp ht₁ with rfl | ht₁T <;>
              rcases Finset.mem_insert.mp ht₂ with rfl | ht₂T
            · exact hne rfl
            · exact hno e' (Finset.mem_biUnion.mpr ⟨t₂, ht₂T,
                Finset.mem_filter.mpr ⟨he'₂, hnd'⟩⟩) he'₁
            · exact hno e' (Finset.mem_biUnion.mpr ⟨t₁, ht₁T,
                Finset.mem_filter.mpr ⟨he'₁, hnd'⟩⟩) he'₂
            · exact hTdisj t₁ ht₁T t₂ ht₂T hne e' hnd' he'₁ he'₂
          have hins_mem : insert t₀ T ∈ valid :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ht₀ hTsub),
              hdisj'⟩
          have hle := hTmax (insert t₀ T) hins_mem
          rw [Finset.card_insert_of_notMem ht₀T] at hle
          omega
      obtain ⟨e', he'S, he't₀⟩ := hshare
      refine Finset.mem_biUnion.mpr ⟨e', he'S, Finset.mem_biUnion.mpr ⟨t₀, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨ht₀, he't₀⟩
      · exact Finset.mem_filter.mpr ⟨he_in_t₀, hnd_e⟩
  have h1 :
      G.edgeFinset.card ≤
        ∑ e' ∈ S,
          (((G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2)).biUnion
            (fun t => t.sym2.filter (fun e => ¬ e.IsDiag))).card :=
    (Finset.card_le_card hEsub).trans Finset.card_biUnion_le
  have h2 :
      ∀ e' ∈ S,
        (((G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2)).biUnion
          (fun t => t.sym2.filter (fun e => ¬ e.IsDiag))).card ≤ 3 * m := by
    intro e' he'S
    calc (((G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2)).biUnion
            (fun t => t.sym2.filter (fun e => ¬ e.IsDiag))).card
        ≤ ∑ t ∈ (G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2),
            (t.sym2.filter (fun e => ¬ e.IsDiag)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ (G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2), 3 :=
          Finset.sum_le_sum (fun t ht =>
            nonDiag_sym2_card_le_three
              ((SimpleGraph.mem_cliqueFinset_iff).mp (Finset.mem_filter.mp ht).1).2)
      _ = ((G.cliqueFinset 3).filter (fun t => e' ∈ t.sym2)).card * 3 := by simp
      _ ≤ m * 3 := Nat.mul_le_mul_right 3
          (triangles_containing_sym2_le G hbook (hSsub he'S))
      _ = 3 * m := Nat.mul_comm _ _
  calc G.edgeFinset.card
      ≤ ∑ _e' ∈ S, (3 * m) := h1.trans (Finset.sum_le_sum h2)
    _ = S.card * (3 * m) := by simp
    _ ≤ (3 * T.card) * (3 * m) := Nat.mul_le_mul_right (3 * m) hScard
    _ = 9 * m * T.card := by ring

private lemma edgeDisj_card_le_deleted {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hGG' : G' ≤ G) (hfree : G'.CliqueFree 3)
    {T : Finset (Finset (Fin n))} (hTsub : T ⊆ G.cliqueFinset 3) (hTdisj : EdgeDisj T) :
    T.card ≤ G.edgeFinset.card - G'.edgeFinset.card := by
  classical
  rcases Finset.eq_empty_or_nonempty T with rfl | ⟨t₀, ht₀⟩
  · simp
  have hsubE : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hGG'
  have hmiss :
      ∀ t ∈ T, ∃ e ∈ t.sym2, ¬ e.IsDiag ∧ e ∈ G.edgeFinset \ G'.edgeFinset := by
    intro t htT
    have ht3 : G.IsNClique 3 t := (SimpleGraph.mem_cliqueFinset_iff).mp (hTsub htT)
    have hnot : ¬ G'.IsNClique 3 t := hfree t
    have hnot_clq : ¬ G'.IsClique (t : Set (Fin n)) := fun hc => hnot ⟨hc, ht3.2⟩
    have hex : ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬ G'.Adj x y := by
      by_contra h_all
      push Not at h_all
      exact hnot_clq (fun x hx y hy hxy => h_all x hx y hy hxy)
    obtain ⟨x, hx, y, hy, hxy, hnot_adj⟩ := hex
    refine ⟨s(x, y), ?_, ?_, ?_⟩
    · rw [Finset.mem_sym2_iff]
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · simpa [Sym2.mk_isDiag_iff] using hxy
    · rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      exact ⟨ht3.1 hx hy hxy, hnot_adj⟩
  let e₀ : Sym2 (Fin n) := (hmiss t₀ ht₀).choose
  let φ : Finset (Fin n) → Sym2 (Fin n) := fun t =>
    if h : t ∈ T then (hmiss t h).choose else e₀
  have hcard_le : T.card ≤ (G.edgeFinset \ G'.edgeFinset).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro t ht
      have ht' : t ∈ T := Finset.mem_coe.mp ht
      have hφ : φ t = (hmiss t ht').choose := by simp [φ, ht']
      rw [hφ]
      exact (hmiss t ht').choose_spec.2.2
    · intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have ht₁' : t₁ ∈ T := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ T := Finset.mem_coe.mp ht₂
      have hφ₁ : φ t₁ = (hmiss t₁ ht₁').choose := by simp [φ, ht₁']
      have hφ₂ : φ t₂ = (hmiss t₂ ht₂').choose := by simp [φ, ht₂']
      rw [hφ₁, hφ₂] at heq
      have h1 := (hmiss t₁ ht₁').choose_spec
      have h2 := (hmiss t₂ ht₂').choose_spec
      exact hTdisj t₁ ht₁' t₂ ht₂' hne _ h1.2.1 h1.1 (heq ▸ h2.1)
  rwa [Finset.card_sdiff_of_subset hsubE] at hcard_le

end ErdosRothschildBooksLower

theorem BR.solution : Boundless.Problems.Curated.ErdosRothschildBooks.Lower := by
  classical
  intro c hc m
  by_cases hm : m = 0
  · refine ⟨1, fun n hn G hcard _ => ?_⟩
    have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcn : (0 : ℝ) < c * (n : ℝ) ^ 2 := by positivity
      linarith
    have hncard_pos : 0 < G.edgeSet.ncard := by exact_mod_cast hpos
    have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨u, v, he, by omega⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let ε : ℝ := c / (9 * (m : ℝ))
    have hε : 0 < ε := by positivity
    let δ : ℝ := SimpleGraph.triangleRemovalBound ε
    have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε
    let N : ℕ := max 1 (⌈(m : ℝ) / δ⌉₊ + 1)
    refine ⟨N, fun n hn G hcard htri => ?_⟩
    by_contra hno
    push Not at hno
    have hbook : ∀ u v : Fin n, G.Adj u v →
        Boundless.Problems.Curated.ErdosRothschildBooks.bookSize G u v ≤ m :=
      fun u v huv => (hno u v huv).le
    have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hcard_eq] at hcard
    have hn_ge_1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_gt : (m : ℝ) / δ < (n : ℝ) := by
      have h1 : ⌈(m : ℝ) / δ⌉₊ + 1 ≤ n := (le_max_right 1 _).trans hn
      have h2 : (m : ℝ) / δ ≤ (⌈(m : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(m : ℝ) / δ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hm_lt : (m : ℝ) < δ * (n : ℝ) := by
      have h := (div_lt_iff₀ hδ).mp hn_gt
      linarith
    have hclq_nat := ErdosRothschildBooksLower.cliqueFinset_card_le G hbook
    have hclq : ((G.cliqueFinset 3).card : ℝ) < δ * (Fintype.card (Fin n) : ℝ) ^ 3 := by
      rw [Fintype.card_fin]
      have hclq_r : ((G.cliqueFinset 3).card : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 := by
        exact_mod_cast hclq_nat
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      calc ((G.cliqueFinset 3).card : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 := hclq_r
        _ < (δ * (n : ℝ)) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hm_lt hn2_pos
        _ = δ * (n : ℝ) ^ 3 := by ring
    obtain ⟨G', hGG', hdec', hdel, hfree⟩ := SimpleGraph.triangle_removal hclq
    obtain ⟨T, hTsub, hTdisj, hE_le⟩ :=
      ErdosRothschildBooksLower.exists_large_edgeDisj G htri hbook
    have hT_le := ErdosRothschildBooksLower.edgeDisj_card_le_deleted hGG' hfree hTsub hTdisj
    have hsubE : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hGG'
    have hE_ge_G' : G'.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsubE
    have hdel_cast : (T.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
      have hnat : T.card + G'.edgeFinset.card ≤ G.edgeFinset.card := by omega
      have hreal : (T.card : ℝ) + (G'.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hE_le_r : (G.edgeFinset.card : ℝ) ≤ 9 * (m : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hE_le
    have hε_le : ε * (n : ℝ) ^ 2 ≤ (T.card : ℝ) := by
      have h9m : (0 : ℝ) < 9 * (m : ℝ) := by positivity
      rw [show ε * (n : ℝ) ^ 2 = c * (n : ℝ) ^ 2 / (9 * (m : ℝ)) by
        simp only [ε]; ring]
      rw [div_le_iff₀ h9m]
      linarith
    have hdel' : (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) < ε * (n : ℝ) ^ 2 := by
      simpa [Fintype.card_fin] using hdel
    linarith

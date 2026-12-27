import Boundless.Problems.FC.WowiiConjecture40
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
Auxiliary results for Written on the Wall II, Conjecture 40.
The parameters and the ceiling expression are taken from the curated module.
-/

open SimpleGraph
open Boundless.Problems.FC.WowiiConjecture40

namespace Wowii40

variable {α : Type} {G : SimpleGraph α}

section Forests
variable [Fintype α]

theorem forest_lower {s : Finset α} (hf : (G.induce (s : Set α)).IsAcyclic) :
    s.card ≤ largestInducedForestSize G := by
  unfold largestInducedForestSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨t, _, rfl⟩
    exact Finset.card_le_univ t
  · exact ⟨s, hf, rfl⟩

theorem bipartite_upper (G : SimpleGraph α) :
    largestInducedBipartiteSubgraphSize G ≤ Fintype.card α := by
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le'
  rintro n ⟨s, _, rfl⟩
  exact Finset.card_le_univ s

theorem add_vertex_to_independent [Nontrivial α] (hc : G.Connected) (s : Finset α)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y) :
    s.card + 1 ≤ largestInducedForestSize G := by
  classical
  obtain ⟨z⟩ := (inferInstance : Nonempty α)
  obtain ⟨w, hzw⟩ := hc.preconnected.exists_adj_of_nontrivial z
  have ho : ∃ a, a ∉ s := by
    by_cases hz : z ∈ s
    · exact ⟨w, fun hw => hi z hz w hw hzw⟩
    · exact ⟨z, hz⟩
  obtain ⟨a, ha⟩ := ho
  let T : Set α := ↑(insert a s : Finset α)
  let c : T := ⟨a, Finset.mem_insert_self a s⟩
  have hle : G.induce T ≤ starGraph c := by
    intro x y hxy
    refine starGraph_adj.mpr ⟨hxy.ne, ?_⟩
    rcases Finset.mem_insert.mp x.property with hx | hx
    · exact Or.inl (Subtype.ext hx)
    rcases Finset.mem_insert.mp y.property with hy | hy
    · exact Or.inr (Subtype.ext hy)
    exact False.elim (hi x hx y hy hxy)
  rw [← Finset.card_insert_of_notMem ha]
  exact forest_lower (s := insert a s) ((isAcyclic_starGraph c).anti hle)

end Forests

theorem partition_of_bipartite [DecidableEq α] {s : Finset α}
    (hs : (G.induce (s : Set α)).IsBipartite) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = s ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y) := by
  obtain ⟨c⟩ := hs
  let col : α → Fin 2 := fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0
  have proper : ∀ x ∈ s, ∀ y ∈ s, col x = col y → ¬G.Adj x y := by
    intro x hx y hy he hxy
    have hne := c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
    exact hne (by simpa only [col, dite_eq_left hx, dite_eq_left hy] using he)
  refine ⟨s.filter (fun x => col x = 0), s.filter (fun x => ¬col x = 0), ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  · ext x
    by_cases h : col x = 0 <;> simp [h]
  · intro x hx y hy
    obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hyc⟩ := Finset.mem_filter.mp hy
    exact proper x hxs y hys (hxc.trans hyc.symm)
  · have one : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
    intro x hx y hy
    obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys, hyc⟩ := Finset.mem_filter.mp hy
    exact proper x hxs y hys ((one _ hxc).trans (one _ hyc).symm)

theorem max_bipartite [Fintype α] (G : SimpleGraph α) :
    ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧
      s.card = largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  apply Nat.sSup_mem (s := {n : ℕ | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n})
  · refine ⟨0, ∅, ?_, Finset.card_empty⟩
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro x y hxy
    exact False.elim (Finset.notMem_empty x.val x.property)
  · refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨s, _, rfl⟩
    exact Finset.card_le_univ s

theorem two_colors [Fintype α] [Nontrivial α] (hc : G.Connected) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsBipartite) :
    s.card + 2 ≤ 2 * largestInducedForestSize G := by
  classical
  obtain ⟨A, B, hdis, rfl, ha, hb⟩ := partition_of_bipartite hs
  rw [Finset.card_union_of_disjoint hdis]
  have h0 := add_vertex_to_independent hc A ha
  have h1 := add_vertex_to_independent hc B hb
  omega

theorem bipartite_forest_bound [Fintype α] [Nontrivial α] (hc : G.Connected) :
    largestInducedBipartiteSubgraphSize G + 2 ≤ 2 * largestInducedForestSize G := by
  obtain ⟨s, hs, hcard⟩ := max_bipartite G
  rw [← hcard]
  exact two_colors hc hs

theorem balanced_of_equality [Fintype α] [DecidableEq α] [Nontrivial α] (hc : G.Connected)
    (he : largestInducedBipartiteSubgraphSize G + 2 = 2 * largestInducedForestSize G) :
    ∃ A B : Finset α, Disjoint A B ∧
      A.card + 1 = largestInducedForestSize G ∧ B.card + 1 = largestInducedForestSize G ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y) := by
  obtain ⟨s, hs, hcard⟩ := max_bipartite G
  obtain ⟨A, B, hdis, hAB, ha, hb⟩ := partition_of_bipartite hs
  rw [← hAB, Finset.card_union_of_disjoint hdis] at hcard
  have h0 := add_vertex_to_independent hc A ha
  have h1 := add_vertex_to_independent hc B hb
  exact ⟨A, B, hdis, by omega, by omega, ha, hb⟩

section Covers
variable [Fintype α] [DecidableEq α]

theorem ceiling_iff (G : SimpleGraph α) :
    (⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G) ↔
    pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤
      2 * largestInducedForestSize G := by
  rw [b, Int.ceil_le, Int.cast_natCast, div_le_iff₀ (show (0 : ℝ) < 2 from zero_lt_two),
    mul_comm (largestInducedForestSize G : ℝ)]
  norm_cast

theorem of_one_path [Nontrivial α] (hc : G.Connected) (hp : pathCoverNumber G ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  apply (ceiling_iff G).mpr
  have := bipartite_forest_bound hc
  omega

theorem covering_bound {u v : α} (w : G.Walk u v) (hw : w.IsPath) :
    pathCoverNumber G + w.support.toFinset.card ≤ Fintype.card α + 1 := by
  let s : Finset α := w.support.toFinset
  let rest : Finset α := Finset.univ \ s
  let singles := rest.image (fun x => ({x} : Finset α))
  let P : Finset (Finset α) := insert s singles
  have single : ∀ t ∈ singles, ∃ x, x ∉ s ∧ t = ({x} : Finset α) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨x, (Finset.mem_sdiff.mp hx).2, rfl⟩
  have cover : IsPathCover G P := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht r hr hne
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · exact False.elim (hne rfl)
        obtain ⟨x, hx, rfl⟩ := single r hr
        exact Finset.disjoint_singleton_right.mpr hx
      obtain ⟨x, hx, rfl⟩ := single t ht
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.disjoint_singleton_left.mpr hx
      obtain ⟨y, _, rfl⟩ := single r hr
      exact Finset.disjoint_singleton_left.mpr (by
        intro h
        exact hne (by rw [Finset.mem_singleton.mp h]))
    · intro x _
      apply Finset.mem_biUnion.mpr
      by_cases hx : x ∈ s
      · exact ⟨s, Finset.mem_insert_self _ _, hx⟩
      have hrest : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hrest),
        Finset.mem_singleton_self x⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨u, v, w, hw, rfl⟩
      obtain ⟨x, _, rfl⟩ := single t ht
      exact ⟨x, x, .nil, Walk.IsPath.nil, by simp⟩
  have hp : pathCoverNumber G ≤ P.card := Nat.sInf_le ⟨P, rfl, cover⟩
  have hcard : P.card ≤ rest.card + 1 :=
    (Finset.card_insert_le s singles).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hd : rest.card = Fintype.card α - s.card := by
    rw [show rest = Finset.univ \ s from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_univ]
  change pathCoverNumber G + s.card ≤ _
  have := Finset.card_le_univ s
  omega

theorem of_spanning_path [Nontrivial α] (hc : G.Connected) {u v : α}
    (w : G.Walk u v) (hw : w.IsPath) (hall : ∀ x : α, x ∈ w.support) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  apply of_one_path hc
  have hs : w.support.toFinset = Finset.univ := by ext x; simp [hall]
  have h := covering_bound w hw
  rw [hs, Finset.card_univ] at h
  omega

theorem of_acyclic [Nontrivial α] (hc : G.Connected) (hf : G.IsAcyclic) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  apply (ceiling_iff G).mpr
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  obtain ⟨y, hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
  have hp := covering_bound hxy.toWalk hxy.isPath_toWalk
  have hsize : hxy.toWalk.support.toFinset.card = 2 := by
    rw [hxy.support_toWalk]
    simp [hxy.ne]
  rw [hsize] at hp
  have hn := forest_lower (s := Finset.univ) (hf.induce (↑(Finset.univ : Finset α) : Set α))
  rw [Finset.card_univ] at hn
  have hb := bipartite_upper G
  omega

theorem failure_two_paths [Nontrivial α] (hc : G.Connected) (hp : pathCoverNumber G = 2)
    (hfail : ¬ ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G) :
    largestInducedBipartiteSubgraphSize G + 2 = 2 * largestInducedForestSize G := by
  rw [ceiling_iff] at hfail
  have := bipartite_forest_bound hc
  omega

end Covers

section Neighborhoods

/-- A least-ranked vertex on a cycle has two distinct neighbors of at least its rank. -/
theorem acyclic_by_rank (rank : α → ℕ)
    (h : ∀ v x y, G.Adj v x → G.Adj v y → rank v ≤ rank x → rank v ≤ rank y → x = y) :
    G.IsAcyclic := by
  classical
  intro v w hw
  have hne : w.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ rank hne
  have hu' := List.mem_toFinset.mp hu
  let q := w.rotate u hu'
  have hq : q.IsCycle := (Walk.isCycle_rotate hu').mpr hw
  have hle : ∀ i, rank u ≤ rank (q.getVert i) := fun i =>
    hmin _ (List.mem_toFinset.mpr ((w.mem_support_rotate_iff u hu').mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate
    (h u q.snd q.penultimate (Walk.adj_snd hq.not_nil) (Walk.adj_penultimate hq.not_nil).symm
      (hle 1) (hle (q.length - 1)))

/-- On the left, all vertices except a designated center have at most one neighbor. -/
theorem one_center [DecidableEq α] (L R : Finset α) (c : α)
    (hl : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (hr : ∀ u ∈ R, ∀ v ∈ R, ¬G.Adj u v)
    (hleaf : ∀ u ∈ L, u ≠ c → ∀ x ∈ R, ∀ y ∈ R, G.Adj u x → G.Adj u y → x = y) :
    (G.induce (↑(L ∪ R) : Set α)).IsAcyclic := by
  let T : Set α := ↑(L ∪ R)
  let rank : T → ℕ := fun v => if v.val = c then 2 else if v.val ∈ L then 0 else 1
  apply acyclic_by_rank (G := G.induce T) rank
  intro v x y h1 h2 hx hy
  apply Subtype.ext
  have high : ∀ z : T, 1 ≤ rank v → rank v ≤ rank z → G.Adj v z → v.val ∈ R →
      z.val = c := by
    intro z hv hz ha hvr
    have hzl : z.val ∈ L := (Finset.mem_union.mp z.property).resolve_right
      (fun hzr => hr _ hvr _ hzr ha)
    by_contra hzc
    have : rank z = 0 := by simp [rank, hzc, hzl]
    omega
  by_cases hvc : v.val = c
  · have htop : rank v = 2 := by simp [rank, hvc]
    have hxn : x.val ≠ c := fun he => h1.ne (Subtype.ext (hvc.trans he.symm))
    have hsmall : rank x ≤ 1 := by
      by_cases hlx : x.val ∈ L <;> simp [rank, hxn, hlx]
    omega
  by_cases hvl : v.val ∈ L
  · have hxr : x.val ∈ R := (Finset.mem_union.mp x.property).resolve_left
      (fun hxl => hl _ hvl _ hxl h1)
    have hyr : y.val ∈ R := (Finset.mem_union.mp y.property).resolve_left
      (fun hyl => hl _ hvl _ hyl h2)
    exact hleaf _ hvl hvc _ hxr _ hyr h1 h2
  · have hvr : v.val ∈ R := (Finset.mem_union.mp v.property).resolve_left hvl
    have hv : 1 ≤ rank v := by simp [rank, hvc, hvl]
    exact (high x hv hx h1 hvr).trans (high y hv hy h2 hvr).symm

variable [Fintype α] [DecidableEq α]

/-- Any set containing all left vertices with two or more right neighbors has this
lower bound, provided the whole bipartite graph is too large to be a forest. -/
theorem repeated_neighbor_bound {L R S : Finset α}
    (hd : Disjoint L R) (hs : S ⊆ L)
    (hl : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (hr : ∀ u ∈ R, ∀ v ∈ R, ¬G.Adj u v)
    (hsmall : ∀ u ∈ L, u ∉ S → ∀ x ∈ R, ∀ y ∈ R, G.Adj u x → G.Adj u y → x = y)
    (hbig : largestInducedForestSize G < L.card + R.card) :
    L.card + R.card + 1 ≤ largestInducedForestSize G + S.card := by
  have hne : S.Nonempty := by
    by_contra h
    have hn : (L ∪ R).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_union_of_disjoint hd]
      omega)
    obtain ⟨a, _⟩ := hn
    have hforest := one_center L R a hl hr
      (fun u hu _ => hsmall u hu (fun hu' => h ⟨u, hu'⟩))
    have hsize := forest_lower (s := L ∪ R) hforest
    rw [Finset.card_union_of_disjoint hd] at hsize
    omega
  obtain ⟨c, hc⟩ := hne
  let T := L \ S.erase c
  have ht : T ⊆ L := Finset.sdiff_subset
  have hforest := one_center T R c (G := G) (fun x hx y hy => hl x (ht hx) y (ht hy)) hr (by
    intro x hx hxc
    exact hsmall x (ht hx) (fun hh =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mpr ⟨hxc, hh⟩)))
  have hsize := forest_lower (s := T ∪ R) hforest
  have hd' : Disjoint T R := Disjoint.mono_left ht hd
  rw [Finset.card_union_of_disjoint hd'] at hsize
  have hcard : T.card = L.card - (S.card - 1) := by
    unfold T
    rw [Finset.card_sdiff_of_subset ((Finset.erase_subset _ _).trans hs),
      Finset.card_erase_of_mem hc]
  have : 0 < S.card := Finset.card_pos.mpr ⟨c, hc⟩
  omega


/-- Two nonadjacent vertices outside an independent set of order f - 1
have at least two common neighbors there. -/
theorem two_common_neighbors {A : Finset α} {x y : α}
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (hcard : A.card + 1 = largestInducedForestSize G)
    (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) (hxy : ¬G.Adj x y) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b := by
  classical
  let R : Finset α := {x, y}
  let S := A.filter fun v => G.Adj x v ∧ G.Adj y v
  have hR : R.card = 2 := Finset.card_pair hne
  have hdis : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro a h1 h2
    rcases (show a = x ∨ a = y by simpa [R] using h2) with rfl | rfl
    · exact hx h1
    · exact hy h1
  have hr : ∀ u ∈ R, ∀ v ∈ R, ¬G.Adj u v := by
    intro u hu v hv huv
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.ne rfl
    · exact hxy huv
    · exact hxy huv.symm
    · exact huv.ne rfl
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hsize := repeated_neighbor_bound hdis hs ha hr (by
    intro u hu hnot i hi j hj hui huj
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hu, hui.symm, huj.symm⟩))
    · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hu, huj.symm, hui.symm⟩))
    · rfl) (by omega)
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨haA, hxa, hya⟩ := Finset.mem_filter.mp haS
  obtain ⟨hbA, hxb, hyb⟩ := Finset.mem_filter.mp hbS
  exact ⟨a, haA, b, hbA, hab, hxa, hya, hxb, hyb⟩

/-- If an extra vertex can be added to the representatives while keeping them
independent, their neighborhood on the specified side has strictly larger size. -/
theorem strict_expansion {A X N : Finset α} {z : α}
    (ha : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (hcard : A.card + 1 = largestInducedForestSize G)
    (hi : ∀ u ∈ insert z X, ∀ v ∈ insert z X, ¬G.Adj u v)
    (hd : Disjoint (insert z X) A) (hz : z ∉ X) (hX : X.Nonempty)
    (hn : N ⊆ A) (hcov : ∀ x ∈ X, ∀ a ∈ A, G.Adj x a → a ∈ N) :
    X.card < N.card := by
  have hne : N.Nonempty := by
    by_contra h
    have hf := one_center (insert z X) A z hi ha (by
      intro x hx hxz a hA b _ hxa _
      exact False.elim (h ⟨a, hcov x ((Finset.mem_insert.mp hx).resolve_left hxz) a hA hxa⟩))
    have hsize := forest_lower (s := insert z X ∪ A) hf
    rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hz] at hsize
    have := Finset.card_pos.mpr hX
    omega
  obtain ⟨c, hc⟩ := hne
  let R := A \ N.erase c
  have hr : R ⊆ A := Finset.sdiff_subset
  have hunique : ∀ x ∈ X, ∀ y ∈ R, G.Adj x y → y = c := by
    intro x hx y hy hxy
    by_contra hyc
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr ⟨hyc, hcov x hx y (hr hy) hxy⟩)
  have hf := one_center (insert z X) R z hi (fun x hx y hy => ha x (hr hx) y (hr hy)) (by
    intro x hx hxz a hA b hB hxa hxb
    have hx' := (Finset.mem_insert.mp hx).resolve_left hxz
    exact (hunique x hx' a hA hxa).trans (hunique x hx' b hB hxb).symm)
  have hsize := forest_lower (s := insert z X ∪ R) hf
  have hdis : Disjoint (insert z X) R := Disjoint.mono_right hr hd
  rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hz] at hsize
  have hrc : R.card = A.card - (N.card - 1) := by
    unfold R
    rw [Finset.card_sdiff_of_subset ((Finset.erase_subset _ _).trans hn),
      Finset.card_erase_of_mem hc]
  have := Finset.card_pos.mpr (show N.Nonempty from ⟨c, hc⟩)
  omega

/-- The first structural obstruction for a counterexample with two covering paths. -/
theorem two_path_obstruction [Nontrivial α] (hc : G.Connected) (hp : pathCoverNumber G = 2)
    (hfail : ¬ ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G) :
    ∃ A B : Finset α, Disjoint A B ∧
      A.card + 1 = largestInducedForestSize G ∧ B.card + 1 = largestInducedForestSize G ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) := by
  obtain ⟨A, B, hd, hA, hB, ha, hb⟩ :=
    balanced_of_equality hc (failure_two_paths hc hp hfail)
  refine ⟨A, B, hd, hA, hB, ha, hb, ?_, ?_⟩
  · intro x hx y hy hn
    exact two_common_neighbors ha hA (Finset.disjoint_left.mp hd.symm hx)
      (Finset.disjoint_left.mp hd.symm hy) hn (hb x hx y hy)
  · intro x hx y hy hn
    exact two_common_neighbors hb hB (Finset.disjoint_left.mp hd hx)
      (Finset.disjoint_left.mp hd hy) hn (ha x hx y hy)

end Neighborhoods

section MinimumCovers
variable [DecidableEq α]

/-- Any vertex of a path whose ends coincide or are adjacent can be made a first vertex
without changing its vertex set. This includes the one-vertex and two-vertex cases. -/
theorem rotate_closed_path {u v x : α} (p : G.Walk u v) (hp : p.IsPath)
    (h : u = v ∨ G.Adj u v) (hx : x ∈ p.support) :
    ∃ (y : α) (q : G.Walk x y), q.IsPath ∧ p.support.toFinset = q.support.toFinset := by
  by_cases hxu : x = u
  · subst x
    exact ⟨v, p, hp, rfl⟩
  by_cases hxv : x = v
  · subst x
    exact ⟨u, p.reverse, hp.reverse, by ext; simp⟩
  have huv : u ≠ v := by
    intro he
    subst v
    rw [Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp hp)] at hx
    exact hxu (by simpa using hx)
  have hl : 2 ≤ p.length := by
    have hs : ({u, v, x} : Finset α) ⊆ p.support.toFinset := by
      simp [Finset.insert_subset_iff, p.start_mem_support, p.end_mem_support, hx]
    have c := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm hxu]),
      Finset.card_pair (Ne.symm hxv), List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_support] at c
    omega
  let c : G.Walk v v := Walk.cons (h.resolve_left huv).symm p
  have hc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using hp, by simp [c]; omega⟩
  have hxc : x ∈ c.support := by simp [c, hx]
  let q := c.rotate x hxc
  have hq : q.IsCycle := (Walk.isCycle_rotate hxc).mpr hc
  refine ⟨_, q.tail.reverse, hq.isPath_tail.reverse, ?_⟩
  ext w
  rw [List.mem_toFinset, List.mem_toFinset, Walk.support_reverse, List.mem_reverse,
    Walk.support_tail_of_not_nil q hq.not_nil]
  have he : w ∈ q.support ↔ w ∈ p.support := by
    rw [show q = c.rotate x hxc from rfl, Walk.mem_support_rotate_iff]
    simp only [c, Walk.support_cons, List.mem_cons]
    exact or_iff_right_of_imp (fun h => h ▸ p.end_mem_support)
  rw [← he, q.mem_support_iff]
  exact or_iff_right_of_imp (fun h => h ▸ q.end_mem_tail_support hq.not_nil)

variable [Fintype α]

theorem minimum_cover (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = pathCoverNumber G ∧ IsPathCover G P := by
  apply Nat.sInf_mem (s := {k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P})
  let P := Finset.univ.image fun x : α => ({x} : Finset α)
  refine ⟨_, P, rfl, ?_, ?_, ?_⟩
  · intro a ha b hb hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_singleton_left.mpr (by
      intro hm
      exact hn (by rw [Finset.mem_singleton.mp hm]))
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨{x}, Finset.mem_image_of_mem _ hx, Finset.mem_singleton_self x⟩
  · intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, x, .nil, Walk.IsPath.nil, by simp⟩

/-- Joining two cover paths would contradict minimality. -/
theorem separate_ends {P : Finset (Finset α)} (hc : IsPathCover G P)
    (hmin : P.card = pathCoverNumber G) {s t : Finset α} (hs : s ∈ P) (ht : t ∈ P)
    (hne : s ≠ t) {x y u v : α} {p : G.Walk x u} {q : G.Walk y v}
    (hp : p.IsPath) (hq : q.IsPath) (he : s = p.support.toFinset)
    (hf : t = q.support.toFinset) : ¬G.Adj x y := by
  intro hxy
  let r := p.reverse.append (Walk.cons hxy q)
  have hd := hc.1 s hs t ht hne
  have hpath : r.IsPath := by
    rw [Walk.isPath_def]
    simp only [r, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
    refine ⟨hp.reverse.support_nodup, hq.support_nodup, List.disjoint_left.mpr ?_⟩
    intro z hz hz'
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Finset.disjoint_left.mp hd (he.symm ▸ List.mem_toFinset.mpr hz)
      (hf.symm ▸ List.mem_toFinset.mpr hz')
  have hu : s ∪ t = r.support.toFinset := by
    ext z
    simp [he, hf, r, Walk.support_append]
  let T := (P.erase s).erase t
  have sub : T ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have clear : ∀ a ∈ T, Disjoint (s ∪ t) a := by
    intro a ha
    obtain ⟨hat, has⟩ := Finset.mem_erase.mp ha
    exact Finset.disjoint_union_left.mpr
      ⟨hc.1 _ hs _ (sub ha) (Finset.mem_erase.mp has).1.symm, hc.1 _ ht _ (sub ha) hat.symm⟩
  let Q := insert (s ∪ t) T
  have hcover : IsPathCover G Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · exact False.elim (hab rfl)
      · exact clear b hb
      · exact (clear a ha).symm
      · exact hc.1 _ (sub ha) _ (sub hb) hab
    · intro z hz
      obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp (hc.2.1 hz)
      apply Finset.mem_biUnion.mpr
      by_cases has : a = s
      · subst a
        exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_union_left _ hza⟩
      by_cases hat : a = t
      · subst a
        exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_union_right _ hza⟩
      exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hat, Finset.mem_erase.mpr ⟨has, ha⟩⟩), hza⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨_, _, r, hpath, hu⟩
      exact hc.2.2 a (sub ha)
  have hle : pathCoverNumber G ≤ Q.card := Nat.sInf_le ⟨Q, rfl, hcover⟩
  have hcard : Q.card ≤ T.card + 1 := Finset.card_insert_le _ _
  have htm : t ∈ P.erase s := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
  have hpos := Finset.card_pos.mpr (show (P.erase s).Nonempty from ⟨_, htm⟩)
  unfold T at hcard
  rw [Finset.card_erase_of_mem htm, Finset.card_erase_of_mem hs] at hcard
  rw [Finset.card_erase_of_mem hs] at hpos
  omega

/-- In a connected graph, some member of every minimum cover of size at least
two has distinct nonadjacent ends. -/
theorem open_member {P : Finset (Finset α)} (hc : IsPathCover G P)
    (hmin : P.card = pathCoverNumber G) (hg : G.Connected) (hp : 1 < pathCoverNumber G) :
    ∃ s ∈ P, ∃ (x y : α) (p : G.Walk x y),
      p.IsPath ∧ s = p.support.toFinset ∧ x ≠ y ∧ ¬G.Adj x y := by
  by_contra hn
  have first : ∀ s ∈ P, ∀ x ∈ s, ∃ (z : α) (p : G.Walk x z),
      p.IsPath ∧ s = p.support.toFinset := by
    intro s hs x hx
    obtain ⟨u, v, p, hpath, he⟩ := hc.2.2 _ hs
    have hor : u = v ∨ G.Adj u v := by
      by_cases heq : u = v
      · exact Or.inl heq
      exact Or.inr (of_not_not (fun h => hn ⟨s, hs, u, v, p, hpath, he, heq, h⟩))
    rw [he] at hx ⊢
    exact rotate_closed_path p hpath hor (List.mem_toFinset.mp hx)
  have closed : ∀ s ∈ P, ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s := by
    intro s hs x hx y hxy
    obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.mp (hc.2.1 (Finset.mem_univ y))
    by_cases he : s = t
    · exact he.symm ▸ (show y ∈ t from hy)
    obtain ⟨u, p, hpath, ha⟩ := first s hs x hx
    obtain ⟨v, q, hq, hb⟩ := first t ht y hy
    exact False.elim (separate_ends hc hmin hs ht he hpath hq ha hb hxy)
  have propagate : ∀ s ∈ P, ∀ x y : α, G.Walk x y → x ∈ s → y ∈ s := by
    intro s hs x y w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (closed s hs _ hx _ h)
  have hle : P.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    by_contra hst
    obtain ⟨x, _, p, _, he⟩ := hc.2.2 _ hs
    obtain ⟨y, _, q, _, hf⟩ := hc.2.2 _ ht
    obtain ⟨w⟩ := hg x y
    have hx : x ∈ s := by rw [he]; exact List.mem_toFinset.mpr p.start_mem_support
    have hy : y ∈ t := by rw [hf]; exact List.mem_toFinset.mpr q.start_mem_support
    exact Finset.disjoint_left.mp (hc.1 _ hs _ ht hst) (propagate s hs _ _ w hx) hy
  omega

/-- Choose the two ends of one nonclosable path and an end of each other path. -/
theorem extra_representative (hg : G.Connected) (hp : 1 < pathCoverNumber G) :
    ∃ A : Finset α, A.card = pathCoverNumber G + 1 ∧
      ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v := by
  obtain ⟨P, hmin, hc⟩ := minimum_cover G
  obtain ⟨s, hs, x, y, p, hpath, he, hne, hxy⟩ := open_member hc hmin hg hp
  let T := P.erase s
  have ht : ∀ a : T, a.val ∈ P := fun a => (Finset.mem_erase.mp a.property).2
  have hst : ∀ a : T, s ≠ a.val := fun a => (Finset.mem_erase.mp a.property).1.symm
  let f : T → α := fun a => Classical.choose (hc.2.2 a.val (ht a))
  have spec : ∀ a : T, ∃ (v : α) (q : G.Walk (f a) v), q.IsPath ∧
      a.val = q.support.toFinset := fun a => Classical.choose_spec (hc.2.2 a.val (ht a))
  have mem : ∀ a : T, f a ∈ a.val := by
    intro a
    obtain ⟨_, q, _, ha⟩ := spec a
    rw [ha]
    exact List.mem_toFinset.mpr q.start_mem_support
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hn
    exact Finset.disjoint_left.mp (hc.1 _ (ht a) _ (ht b) (fun h => hn (Subtype.ext h)))
      (mem a) (hab.symm ▸ mem b)
  let U := T.attach.image f
  have hu : ∀ z ∈ U, z ∉ s ∧ ¬G.Adj x z ∧ ¬G.Adj y z := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, q, hq, ha⟩ := spec a
    have hr : s = p.reverse.support.toFinset := by rw [he]; ext; simp
    exact ⟨fun h => Finset.disjoint_left.mp (hc.1 _ hs _ (ht a) (hst a)) h (mem a),
      separate_ends hc hmin hs (ht a) (hst a) hpath hq he ha,
      separate_ends hc hmin hs (ht a) (hst a) hpath.reverse hq hr ha⟩
  have independent : ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, q, hq, ha⟩ := spec a
    obtain ⟨_, r, hr, hb⟩ := spec b
    exact separate_ends hc hmin (ht a) (ht b)
      (fun h => huv.ne (congrArg f (Subtype.ext h))) hq hr ha hb huv
  have hx : x ∉ U := fun h => (hu x h).1 (by rw [he]; exact List.mem_toFinset.mpr p.start_mem_support)
  have hy : y ∉ U := fun h => (hu y h).1 (by rw [he]; exact List.mem_toFinset.mpr p.end_mem_support)
  refine ⟨insert x (insert y U), ?_, ?_⟩
  · have hsize : U.card = P.card - 1 := by
      rw [show U = T.attach.image f from rfl, Finset.card_image_of_injective _ inj,
        Finset.card_attach]
      exact Finset.card_erase_of_mem hs
    rw [Finset.card_insert_of_notMem (by simp [hne, hx]), Finset.card_insert_of_notMem hy]
    omega
  · intro u h1 v h2 huv
    simp only [Finset.mem_insert] at h1 h2
    rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
    · exact huv.ne rfl
    · exact hxy huv
    · exact (hu v h2).2.1 huv
    · exact hxy huv.symm
    · exact huv.ne rfl
    · exact (hu v h2).2.2 huv
    · exact (hu u h1).2.1 huv.symm
    · exact (hu u h1).2.2 huv.symm
    · exact independent _ h1 _ h2 huv

theorem forest_vs_cover [Nontrivial α] (hg : G.Connected) (hp : 1 < pathCoverNumber G) :
    pathCoverNumber G + 2 ≤ largestInducedForestSize G := by
  obtain ⟨A, he, hi⟩ := extra_representative hg hp
  have h := add_vertex_to_independent hg A hi
  omega

/-- Conjecture 40 when the bipartite parameter exceeds the forest parameter by at most one. -/
theorem of_bipartite_gap [Nontrivial α] (hg : G.Connected)
    (hb : largestInducedBipartiteSubgraphSize G ≤ largestInducedForestSize G + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  by_cases hp : pathCoverNumber G ≤ 1
  · exact of_one_path hg hp
  apply (ceiling_iff G).mpr
  have := forest_vs_cover hg (Nat.lt_of_not_ge hp)
  omega

end MinimumCovers

section Squares
variable [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If the proposed inequality fails with at most three paths, or with f at most p + 2,
there is an induced cycle of length four. Opposite pairs are x,y and u,v. -/
theorem induced_square_of_failure (hg : G.Connected)
    (hsmall : pathCoverNumber G ≤ 3 ∨ largestInducedForestSize G ≤ pathCoverNumber G + 2)
    (hfail : ¬ ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G) :
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧ ¬G.Adj x y ∧ ¬G.Adj u v ∧
      G.Adj x u ∧ G.Adj x v ∧ G.Adj y u ∧ G.Adj y v := by
  have hp : 1 < pathCoverNumber G := lt_of_not_ge (fun h => hfail (of_one_path hg h))
  have hb : largestInducedForestSize G + 1 < largestInducedBipartiteSubgraphSize G :=
    lt_of_not_ge (fun h => hfail (of_bipartite_gap hg h))
  obtain ⟨s, hs, hsize⟩ := max_bipartite G
  obtain ⟨L, R, hd, he, hl, hr⟩ := partition_of_bipartite hs
  rw [← he, Finset.card_union_of_disjoint hd] at hsize
  have htight : ∃ A : Finset α, A.card + 1 = largestInducedForestSize G ∧
      ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v := by
    rcases hsmall with h | h
    · have h₁ := add_vertex_to_independent hg L hl
      have h₂ := add_vertex_to_independent hg R hr
      rw [ceiling_iff] at hfail
      by_cases heq : L.card + 1 = largestInducedForestSize G
      · exact ⟨L, heq, hl⟩
      exact ⟨R, by omega, hr⟩
    · obtain ⟨A, ha, hi⟩ := extra_representative hg hp
      have := forest_vs_cover hg hp
      exact ⟨A, by omega, hi⟩
  obtain ⟨A, hcard, ha⟩ := htight
  have hcount : (L \ A).card + (R \ A).card + A.card ≥ L.card + R.card := by
    have hsub : (L ∩ A) ∪ (R ∩ A) ⊆ A :=
      Finset.union_subset (Finset.inter_subset_right) (Finset.inter_subset_right)
    have hd' : Disjoint (L ∩ A) (R ∩ A) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd
    have hbound := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd'] at hbound
    have hL := Finset.card_sdiff_add_card_inter L A
    have hR := Finset.card_sdiff_add_card_inter R A
    omega
  have hpair : ∃ x y : α, x ∉ A ∧ y ∉ A ∧ x ≠ y ∧ ¬G.Adj x y := by
    by_cases h : 1 < (L \ A).card
    · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
      obtain ⟨hxL, hxA⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyL, hyA⟩ := Finset.mem_sdiff.mp hy
      exact ⟨x, y, hxA, hyA, hne, hl x hxL y hyL⟩
    have h' : 1 < (R \ A).card := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h'
    obtain ⟨hxR, hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyR, hyA⟩ := Finset.mem_sdiff.mp hy
    exact ⟨x, y, hxA, hyA, hne, hr x hxR y hyR⟩
  obtain ⟨x, y, hx, hy, hne, hn⟩ := hpair
  obtain ⟨u, hu, v, hv, huv, hxu, hyu, hxv, hyv⟩ :=
    two_common_neighbors ha hcard hx hy hne hn
  exact ⟨x, y, u, v, hne, huv, hn, ha u hu v hv, hxu, hxv, hyu, hyv⟩

theorem of_no_induced_square (hg : G.Connected)
    (hfree : ∀ x y u v : α, x ≠ y → u ≠ v → ¬G.Adj x y → ¬G.Adj u v →
      G.Adj x u → G.Adj x v → G.Adj y u → ¬G.Adj y v)
    (hsmall : pathCoverNumber G ≤ 3 ∨ largestInducedForestSize G ≤ pathCoverNumber G + 2) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ largestInducedForestSize G := by
  by_contra hfail
  obtain ⟨x, y, u, v, hxy, huv, h₁, h₂, hxu, hxv, hyu, hyv⟩ :=
    induced_square_of_failure hg hsmall hfail
  exact hfree x y u v hxy huv h₁ h₂ hxu hxv hyu hyv

end Squares
end Wowii40

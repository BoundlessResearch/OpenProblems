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

section Induced
variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem bip_lower {s : Finset α} (hs : (G.induce (s : Set α)).IsBipartite) :
    s.card ≤ largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨t, _, rfl⟩
    exact Finset.card_le_univ t
  exact ⟨s, hs, rfl⟩

theorem induce_forest_le (G : SimpleGraph α) (U : Finset α) :
    largestInducedForestSize (G.induce (U : Set α)) ≤ largestInducedForestSize G := by
  unfold largestInducedForestSize
  apply csSup_le'
  rintro n ⟨S, hs, rfl⟩
  let T := S.image (fun x => x.val)
  have mem : ∀ x ∈ T, x ∈ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  let φ : G.induce (T : Set α) →g (G.induce (U : Set α)).induce (S : Set ↥(U : Set α)) :=
    { toFun := fun x => ⟨⟨x.val, mem x.val x.property⟩, by
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp x.property
        exact (show y = (⟨x.val, mem x.val x.property⟩ : ↥(U : Set α)) from
          Subtype.ext he) ▸ hy⟩
      map_rel' := fun {_ _} h => h }
  have hinj : Function.Injective φ := fun _ _ h =>
    Subtype.ext (congrArg (fun z => z.val.val) h)
  have h := forest_lower (s := T) (SimpleGraph.IsAcyclic.comap φ hinj hs)
  rw [show T.card = S.card from Finset.card_image_of_injective _ Subtype.val_injective] at h
  exact h

omit [Fintype α] in
theorem induce_bip_lower {U s : Finset α}
    (hs : (G.induce (s : Set α)).IsBipartite) (hsub : s ⊆ U) :
    s.card ≤ largestInducedBipartiteSubgraphSize (G.induce (U : Set α)) := by
  let j : ↥(s : Set α) → ↥(U : Set α) := fun x => ⟨x.val, hsub x.property⟩
  let S := s.attach.image j
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : ↥(U : Set α) => z.val) h)
  have hc : S.card = s.card := (Finset.card_image_of_injective _ hj).trans Finset.card_attach
  have mem : ∀ x ∈ S, x.val ∈ s := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  obtain ⟨c⟩ := hs
  rw [← hc]
  apply bip_lower (s := S)
  refine ⟨Coloring.mk (fun x => c ⟨x.val.val, mem x.val x.property⟩) ?_⟩
  intro x y h
  exact c.valid (v := ⟨x.val.val, mem x.val x.property⟩)
    (w := ⟨y.val.val, mem y.val y.property⟩) h

omit [Fintype α] in
/-- The vertex set of a path in an induced graph can also be used in the ambient graph. -/
theorem lifted_path {U : Finset α} {x y : ↥(U : Set α)}
    (q : (G.induce (U : Set α)).Walk x y) (hq : q.IsPath) :
    ∃ p : G.Walk x.val y.val, p.IsPath ∧
      q.support.toFinset.image Subtype.val = p.support.toFinset := by
  let φ : G.induce (U : Set α) →g G := (SimpleGraph.Embedding.induce _).toHom
  refine ⟨q.map φ, hq.map (show Function.Injective φ from Subtype.val_injective), ?_⟩
  have he : (q.map φ).support = q.support.map Subtype.val := Walk.support_map φ q
  refine Eq.trans ?_ (congrArg List.toFinset he.symm)
  ext z
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- Adjoin a path on the complementary vertices to a cover in an induced graph. -/
theorem cover_plus_path {U : Finset α} {x y : α} {w : G.Walk x y} (hw : w.IsPath)
    (hU : ∀ z, z ∈ U ↔ z ∉ w.support)
    {P : Finset (Finset ↥(U : Set α))} (hc : IsPathCover (G.induce (U : Set α)) P) :
    IsPathCover G (insert w.support.toFinset (P.image fun s => s.image Subtype.val)) := by
  let lift := fun s : Finset ↥(U : Set α) => s.image Subtype.val
  have outside : ∀ s : Finset ↥(U : Set α), Disjoint w.support.toFinset (lift s) := by
    intro s
    apply Finset.disjoint_left.mpr
    intro z hz hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact (hU v.val).mp v.property (List.mem_toFinset.mp hz)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact False.elim (hne rfl)
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
      exact outside s
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      exact (outside s).symm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have hd := hc.1 s hs t ht (fun h => hne (congrArg lift h))
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, h⟩ := Finset.mem_image.mp hz'
    exact Finset.disjoint_left.mp hd hu (show u ∈ t from (Subtype.ext h : v = u) ▸ hv)
  · intro z _
    apply Finset.mem_biUnion.mpr
    by_cases hz : z ∈ w.support
    · exact ⟨_, Finset.mem_insert_self _ _, List.mem_toFinset.mpr hz⟩
    let u : ↥(U : Set α) := ⟨z, (hU _).mpr hz⟩
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.mp (hc.2.1 (Finset.mem_univ u))
    exact ⟨lift s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hs),
      Finset.mem_image.mpr ⟨u, hus, rfl⟩⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨_, _, w, hw, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨u, v, q, hq, rfl⟩ := hc.2.2 t ht
    obtain ⟨p, hp, he⟩ := lifted_path q hq
    exact ⟨u.val, v.val, p, hp, he⟩

theorem cover_number_plus_path {U : Finset α} {x y : α} {w : G.Walk x y} (hw : w.IsPath)
    (hU : ∀ z, z ∈ U ↔ z ∉ w.support) :
    pathCoverNumber G ≤ pathCoverNumber (G.induce (U : Set α)) + 1 := by
  obtain ⟨P, hm, hc⟩ := minimum_cover (G.induce (U : Set α))
  have h := cover_plus_path hw hU hc
  have hle : pathCoverNumber G ≤
      (insert w.support.toFinset (P.image fun s => s.image Subtype.val)).card :=
    Nat.sInf_le ⟨_, rfl, h⟩
  rw [← hm]
  exact hle.trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

/-- If deleting a path saves a whole member of a minimum cover, an end of
the deleted path cannot meet any attainable end in the remainder. -/
theorem inaccessible_after_drop {U : Finset α} {x y : α} {w : G.Walk x y} (hw : w.IsPath)
    (hU : ∀ z, z ∈ U ↔ z ∉ w.support)
    (hdrop : pathCoverNumber G = pathCoverNumber (G.induce (U : Set α)) + 1)
    {P : Finset (Finset ↥(U : Set α))} (hc : IsPathCover (G.induce (U : Set α)) P)
    (hm : P.card = pathCoverNumber (G.induce (U : Set α)))
    {u v : ↥(U : Set α)} {q : (G.induce (U : Set α)).Walk u v} (hq : q.IsPath)
    (hmem : q.support.toFinset ∈ P) : ¬G.Adj x u.val := by
  let lift := fun s : Finset ↥(U : Set α) => s.image Subtype.val
  let Q := insert w.support.toFinset (P.image lift)
  have hcover : IsPathCover G Q := cover_plus_path hw hU hc
  have hmin : Q.card = pathCoverNumber G := by
    apply Nat.le_antisymm
    · rw [hdrop, ← hm]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    exact Nat.sInf_le ⟨Q, rfl, hcover⟩
  have hqQ : lift q.support.toFinset ∈ Q :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hmem)
  have hne : w.support.toFinset ≠ lift q.support.toFinset := by
    intro he
    have hx : x ∈ lift q.support.toFinset := he ▸ List.mem_toFinset.mpr w.start_mem_support
    obtain ⟨a, _, hax⟩ := Finset.mem_image.mp hx
    have hxU : x ∈ U := hax ▸ (show a.val ∈ U from a.property)
    exact (hU x).mp hxU w.start_mem_support
  obtain ⟨p, hp, he⟩ := lifted_path q hq
  exact separate_ends hcover hmin (Finset.mem_insert_self _ _) hqQ hne hw hp rfl he

/-- When the deleted path avoids a maximum induced bipartite subgraph,
any valid bound on the remainder becomes an equality in a counterexample. -/
theorem deletion_equalities {U s : Finset α} {x y : α} {w : G.Walk x y} (hw : w.IsPath)
    (hU : ∀ z, z ∈ U ↔ z ∉ w.support)
    (hs : (G.induce (s : Set α)).IsBipartite)
    (hsize : s.card = largestInducedBipartiteSubgraphSize G) (hsub : s ⊆ U)
    (hbad : 2 * largestInducedForestSize G ≤
      pathCoverNumber G + largestInducedBipartiteSubgraphSize G)
    (hgood : pathCoverNumber (G.induce (U : Set α)) +
      largestInducedBipartiteSubgraphSize (G.induce (U : Set α)) + 1 ≤
        2 * largestInducedForestSize (G.induce (U : Set α))) :
    2 * largestInducedForestSize G = pathCoverNumber G + largestInducedBipartiteSubgraphSize G ∧
    largestInducedForestSize (G.induce (U : Set α)) = largestInducedForestSize G ∧
    largestInducedBipartiteSubgraphSize (G.induce (U : Set α)) =
      largestInducedBipartiteSubgraphSize G ∧
    pathCoverNumber G = pathCoverNumber (G.induce (U : Set α)) + 1 ∧
    2 * largestInducedForestSize (G.induce (U : Set α)) =
      pathCoverNumber (G.induce (U : Set α)) +
      largestInducedBipartiteSubgraphSize (G.induce (U : Set α)) + 1 := by
  have hf := induce_forest_le G U
  have hb := induce_bip_lower hs hsub
  have hp := cover_number_plus_path hw hU
  omega

end Induced

/-- Minimize among finite graphs violating the inequality and having a gap of
at least two between the bipartite and forest parameters. The gap condition
is hereditary under deletion away from a maximum bipartite vertex set. -/
theorem minimal_failure (h : ¬Goal) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      largestInducedForestSize G + 2 ≤ largestInducedBipartiteSubgraphSize G ∧
      2 * largestInducedForestSize G ≤ pathCoverNumber G + largestInducedBipartiteSubgraphSize G ∧
      ∀ U : Finset V, U.card < Fintype.card V →
        largestInducedForestSize (G.induce (U : Set V)) + 2 ≤
          largestInducedBipartiteSubgraphSize (G.induce (U : Set V)) →
        pathCoverNumber (G.induce (U : Set V)) +
          largestInducedBipartiteSubgraphSize (G.induce (U : Set V)) + 1 ≤
            2 * largestInducedForestSize (G.induce (U : Set V)) := by
  classical
  let bad := fun n : ℕ => ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    Fintype.card V = n ∧
    largestInducedForestSize G + 2 ≤ largestInducedBipartiteSubgraphSize G ∧
    2 * largestInducedForestSize G ≤ pathCoverNumber G + largestInducedBipartiteSubgraphSize G
  have hex : ∃ n, bad n := by
    by_contra hnone
    apply h
    intro α instF instD instN G hg _
    by_cases hb : largestInducedBipartiteSubgraphSize G ≤ largestInducedForestSize G + 1
    · exact of_bipartite_gap hg hb
    rw [ceiling_iff]
    by_contra hh
    exact hnone ⟨Fintype.card α, α, instF, instD, G, rfl, by omega, by omega⟩
  obtain ⟨V, instF, instD, G, hcard, hgap, hf⟩ := Nat.find_spec hex
  refine ⟨V, instF, instD, G, hgap, hf, ?_⟩
  intro U hu hh
  by_contra hbad
  have hsm : bad U.card :=
    ⟨↥(U : Set V), inferInstance, inferInstance, G.induce (U : Set V),
      Fintype.card_coe U, hh, by omega⟩
  exact Nat.find_min hex (hcard ▸ hu) hsm

section Critical
variable [Fintype α] [DecidableEq α]

/-- Each color must occur on neighbors of an omitted vertex. Otherwise that
vertex could be assigned the missing color, enlarging the bipartite subgraph. -/
theorem neighbor_of_each_color {s : Finset α} {x : α}
    (hx : x ∉ s) (hmax : s.card = largestInducedBipartiteSubgraphSize G)
    (c : (G.induce (s : Set α)).Coloring (Fin 2)) (i : Fin 2) :
    ∃ u : ↥(s : Set α), c u = i ∧ G.Adj x u.val := by
  by_contra hn
  let col := fun z : α => if h : z ∈ s then c ⟨z, h⟩ else i
  have hcol : ∀ z ∈ s, G.Adj x z → i ≠ col z := by
    intro z hz ha he
    refine hn ⟨⟨z, hz⟩, ?_, ha⟩
    simpa only [col, dite_eq_left hz] using he.symm
  have hxi : col x = i := dite_eq_right hx
  have hi : (G.induce (↑(insert x s) : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun a => col a.val) ?_⟩
    intro u v huv
    have hadj : G.Adj u.val v.val := huv
    rcases Finset.mem_insert.mp u.property with hu | hu <;>
      rcases Finset.mem_insert.mp v.property with hv | hv
    · exact False.elim (hadj.ne (hu.trans hv.symm))
    · rw [hu, hxi]
      exact hcol _ hv (Eq.mp (congrArg (fun z => G.Adj z v.val) hu) hadj)
    · rw [hv, hxi]
      exact Ne.symm (hcol _ hu (Eq.mp (congrArg (fun z => G.Adj z u.val) hv) hadj.symm))
    · simpa only [col, dite_eq_left hu, dite_eq_left hv] using
        c.valid (v := ⟨u.val, hu⟩) (w := ⟨v.val, hv⟩) hadj
  have := bip_lower (s := insert x s) hi
  rw [Finset.card_insert_of_notMem hx] at this
  omega

/-- A vertex that can start some path in a minimum cover. -/
def Attainable (H : SimpleGraph α) (x : α) : Prop :=
  ∃ P : Finset (Finset α), IsPathCover H P ∧ P.card = pathCoverNumber H ∧
    ∃ (y : α) (q : H.Walk x y), q.IsPath ∧ q.support.toFinset ∈ P

/-- If the complement of a deleted path retains a maximum bipartite vertex set,
then deleting the path exposes two distinct vertices that cannot start any
member of any minimum cover of the remainder, provided the cover number drops. -/
theorem missed_pair {U s : Finset α} {x y : α} {w : G.Walk x y} (hw : w.IsPath)
    (hU : ∀ z, z ∈ U ↔ z ∉ w.support)
    (hs : (G.induce (s : Set α)).IsBipartite)
    (hmax : s.card = largestInducedBipartiteSubgraphSize G) (hsub : s ⊆ U)
    (hdrop : pathCoverNumber G = pathCoverNumber (G.induce (U : Set α)) + 1) :
    ∃ a b : ↥(U : Set α), a ≠ b ∧ a.val ∈ s ∧ b.val ∈ s ∧
      ¬Attainable (G.induce (U : Set α)) a ∧ ¬Attainable (G.induce (U : Set α)) b := by
  have hx : x ∉ s := fun h => (hU x).mp (hsub h) w.start_mem_support
  have hmiss : ∀ a : ↥(U : Set α), G.Adj x a.val → ¬Attainable (G.induce (U : Set α)) a := by
    rintro a hax ⟨P, hc, hm, v, q, hq, hmem⟩
    exact inaccessible_after_drop hw hU hdrop hc hm hq hmem hax
  obtain ⟨c⟩ := hs
  obtain ⟨a, hae, hax⟩ := neighbor_of_each_color hx hmax c 0
  obtain ⟨b, hbe, hbx⟩ := neighbor_of_each_color hx hmax c 1
  let u : ↥(U : Set α) := ⟨a.val, hsub a.property⟩
  let v : ↥(U : Set α) := ⟨b.val, hsub b.property⟩
  refine ⟨u, v, ?_, a.property, b.property, hmiss u hax, hmiss v hbx⟩
  intro he
  have hab : a = b := Subtype.ext (congrArg (fun z : ↥(U : Set α) => z.val) he)
  have hn : (0 : Fin 2) ≠ 1 := by decide
  exact hn (hae.symm.trans ((congrArg c hab).trans hbe))

end Critical

/-- A failure of the unrestricted statement forces one of two obstructions.
The second is an equality case with two unattainable vertices. Neither
alternative imposes an upper bound on the order or on the cover number. -/
theorem failure_dichotomy (h : ¬Goal) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      largestInducedForestSize G + 2 ≤ largestInducedBipartiteSubgraphSize G ∧
      ((G.IsBipartite ∧ 2 * largestInducedForestSize G ≤ pathCoverNumber G + Fintype.card V) ∨
       (2 * largestInducedForestSize G =
          pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ∧
        ∃ a b : V, a ≠ b ∧ ¬Attainable G a ∧ ¬Attainable G b)) := by
  obtain ⟨V, instF, instD, G, hgap, hbad, hmin⟩ := minimal_failure h
  obtain ⟨s, hs, hmax⟩ := max_bipartite G
  by_cases he : s = Finset.univ
  · have hg : G.IsBipartite := by
      subst s
      obtain ⟨c⟩ := hs
      refine ⟨Coloring.mk (fun x => c ⟨x, Finset.mem_univ x⟩) ?_⟩
      intro u v huv
      exact c.valid (v := ⟨u, Finset.mem_univ u⟩) (w := ⟨v, Finset.mem_univ v⟩) huv
    have := bipartite_upper G
    exact ⟨V, instF, instD, G, hgap, Or.inl ⟨hg, by omega⟩⟩
  have hout : ∃ x, x ∉ s := by
    by_contra hn
    exact he (Finset.eq_univ_of_forall (fun x => of_not_not fun hx => hn ⟨x, hx⟩))
  obtain ⟨x, hx⟩ := hout
  let U := Finset.univ.erase x
  let w : G.Walk x x := .nil
  have hU : ∀ z, z ∈ U ↔ z ∉ w.support := by simp [U, w]
  have hsub : s ⊆ U := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hz), Finset.mem_univ z⟩
  have hu : U.card < Fintype.card V := Finset.card_lt_univ_of_notMem (Finset.notMem_erase x _)
  have hh := induce_forest_le G U
  have hb := induce_bip_lower hs hsub
  have hgap' : largestInducedForestSize (G.induce (U : Set V)) + 2 ≤
      largestInducedBipartiteSubgraphSize (G.induce (U : Set V)) := by omega
  have hw : w.IsPath := Walk.IsPath.nil
  obtain ⟨_, _, _, hdrop, heq⟩ := deletion_equalities hw hU hs hmax hsub hbad (hmin U hu hgap')
  obtain ⟨a, b, hne, _, _, ha, hb'⟩ := missed_pair hw hU hs hmax hsub hdrop
  exact ⟨↥(U : Set V), inferInstance, inferInstance, G.induce (U : Set V), hgap',
    Or.inr ⟨heq, a, b, hne, ha, hb'⟩⟩


section Attachments

variable [DecidableEq α]

/-- Start with two independent sets T,L, with at most one T-neighbor per vertex
of L. After inserting c, the only possible cycles are triangles or squares
through c and a vertex of T. -/
theorem add_to_stars {T L : Finset α} {c : α}
    (ht : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (hl : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (hd : Disjoint T L) (hct : c ∉ T) (hcl : c ∉ L)
    (hone : ∀ z ∈ L, ∀ x ∈ T, ∀ y ∈ T, G.Adj z x → G.Adj z y → x = y)
    (htri : ∀ t ∈ T, ∀ a ∈ L, G.Adj t a → G.Adj c a → ¬G.Adj c t)
    (hsq : ∀ t ∈ T, ∀ a ∈ L, ∀ b ∈ L, G.Adj t a → G.Adj t b →
      G.Adj c a → G.Adj c b → a = b) :
    (G.induce (↑(insert c (T ∪ L)) : Set α)).IsAcyclic := by
  classical
  let V : Set α := ↑(insert c (T ∪ L))
  let r : α → ℕ := fun a =>
    if a = c then 3 else if a ∈ T then 1 else if G.Adj c a then 2 else 0
  have rc : r c = 3 := by simp [r]
  have rt : ∀ x ∈ T, r x = 1 := by
    intro x hx
    have hn : x ≠ c := fun e => hct (e ▸ hx)
    simp [r, hn, hx]
  have rl : ∀ x ∈ L, r x = if G.Adj c x then 2 else 0 := by
    intro x hx
    have hn : x ≠ c := fun e => hcl (e ▸ hx)
    simp [r, hn, Finset.disjoint_left.mp hd.symm hx]
  have top : ∀ z : V, 2 < r z.val → z.val = c := by
    intro z hz
    rcases Finset.mem_insert.mp z.property with h | h
    · exact h
    rcases Finset.mem_union.mp h with ht | hl
    · rw [rt _ ht] at hz
      omega
    · rw [rl _ hl] at hz
      split at hz <;> omega
  apply acyclic_by_rank (G := G.induce V) (fun x => r x.val)
  intro v x y hvx hvy hx hy
  change G.Adj v.val x.val at hvx
  change G.Adj v.val y.val at hvy
  change r v.val ≤ r x.val at hx
  change r v.val ≤ r y.val at hy
  apply Subtype.ext
  rcases Finset.mem_insert.mp v.property with hvc | hv
  · rw [hvc, rc] at hx hy
    exact (top x hx).trans (top y hy).symm
  rcases Finset.mem_union.mp hv with hvt | hvl
  · have classify : ∀ z : V, G.Adj v.val z.val → r v.val ≤ r z.val →
        z.val = c ∨ (z.val ∈ L ∧ G.Adj c z.val) := by
      intro z hz hr
      rcases Finset.mem_insert.mp z.property with he | hm
      · exact Or.inl he
      have hzl := (Finset.mem_union.mp hm).resolve_left (fun h => ht _ hvt _ h hz)
      refine Or.inr ⟨hzl, ?_⟩
      by_contra hn
      rw [rt _ hvt, rl _ hzl, ite_eq_right hn] at hr
      omega
    rcases classify x hvx hx with ex | ⟨hlx, hcx⟩ <;>
      rcases classify y hvy hy with ey | ⟨hly, hcy⟩
    · exact ex.trans ey.symm
    · exact False.elim (htri _ hvt _ hly hvy hcy (ex ▸ hvx.symm))
    · exact False.elim (htri _ hvt _ hlx hvx hcx (ey ▸ hvy.symm))
    exact hsq _ hvt _ hlx _ hly hvx hvy hcx hcy
  · have classify : ∀ z : V, G.Adj v.val z.val → z.val = c ∨ z.val ∈ T := by
      intro z hz
      rcases Finset.mem_insert.mp z.property with he | hm
      · exact Or.inl he
      exact Or.inr ((Finset.mem_union.mp hm).resolve_right (fun h => hl _ hvl _ h hz))
    rw [rl _ hvl] at hx hy
    by_cases hadj : G.Adj c v.val
    · rw [ite_eq_left hadj] at hx hy
      have hh : ∀ z : V, G.Adj v.val z.val → 2 ≤ r z.val → z.val = c := by
        intro z hz hr
        rcases classify z hz with he | hm
        · exact he
        rw [rt _ hm] at hr
        omega
      exact (hh _ hvx hx).trans (hh _ hvy hy).symm
    have hh : ∀ z : V, G.Adj v.val z.val → z.val ∈ T := fun z hz =>
      (classify z hz).resolve_left (fun he => hadj (he ▸ hz.symm))
    exact hone _ hvl _ (hh _ hvx) _ (hh _ hvy) hvx hvy

variable [Fintype α]

/-- If the star forest is maximum and triangles through c are impossible,
two of its leaves sharing a center must be neighbors of c. -/
theorem forced_square {T L : Finset α} {c : α}
    (ht : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (hl : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (hd : Disjoint T L) (hct : c ∉ T) (hcl : c ∉ L)
    (hone : ∀ z ∈ L, ∀ x ∈ T, ∀ y ∈ T, G.Adj z x → G.Adj z y → x = y)
    (htri : ∀ t ∈ T, ∀ a ∈ L, G.Adj t a → G.Adj c a → ¬G.Adj c t)
    (hf : largestInducedForestSize G ≤ T.card + L.card) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ G.Adj c a ∧ G.Adj c b ∧
      ∃ t ∈ T, G.Adj t a ∧ G.Adj t b := by
  by_contra hn
  have h := add_to_stars ht hl hd hct hcl hone htri (by
    intro t ht a ha b hb hta htb hca hcb
    by_contra hne
    exact hn ⟨a, ha, b, hb, hne, hca, hcb, t, ht, hta, htb⟩)
  have hsize := forest_lower (s := insert c (T ∪ L)) h
  rw [Finset.card_insert_of_notMem (by simp [hct, hcl]), Finset.card_union_of_disjoint hd] at hsize
  omega

omit [Fintype α] [DecidableEq α] in
/-- A bipartite induced graph excludes a triangle on any three of its vertices. -/
theorem no_triangle_inside {W : Finset α} (hw : (G.induce (W : Set α)).IsBipartite)
    {x y z : α} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hxy : G.Adj x y) (hzy : G.Adj z y) (hzx : G.Adj z x) : False := by
  obtain ⟨c⟩ := hw
  have h₁ := c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
  have h₂ := c.valid (v := ⟨z, hz⟩) (w := ⟨y, hy⟩) hzy
  have h₃ := c.valid (v := ⟨z, hz⟩) (w := ⟨x, hx⟩) hzx
  have h : ∀ a b d : Fin 2, a ≠ b → d ≠ b → d ≠ a → False := by decide
  exact h _ _ _ h₁ h₂ h₃

/-- The forest estimate used with the simple 2-matching formula. L and R are the
two color classes left after removing the cut and the vertices with two or more
neighbors in T. K records which remaining vertices meet T in each component.
Here d counts unused pairs of incidences, e counts omitted cut vertices. -/
theorem attachment_bound [Nontrivial α] (hg : G.Connected)
    {W T L R : Finset α} (K : α → Finset α) (d e : ℕ)
    (hw : (G.induce (W : Set α)).IsBipartite)
    (hbig : largestInducedForestSize G + 2 ≤ W.card)
    (hsub : L ∪ R ⊆ W) (hfull : e = 0 → T ⊆ W)
    (ht : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (hl : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (hr : ∀ u ∈ R, ∀ v ∈ R, ¬G.Adj u v)
    (hdt : Disjoint T (L ∪ R)) (hdr : Disjoint L R) (hord : R.card ≤ L.card)
    (hone : ∀ z ∈ L ∪ R, ∀ x ∈ T, ∀ y ∈ T, G.Adj z x → G.Adj z y → x = y)
    (hatt : ∀ z ∈ L ∪ R, ∀ x ∈ T, G.Adj x z → z ∈ K z)
    (hcomp : ∀ a ∈ L ∪ R, ∀ b ∈ L ∪ R, G.Adj a b → K a = K b)
    (hcap : ∀ z ∈ L ∪ R, (K z).card ≤ 2 * d + 1) :
    2 * T.card + L.card + R.card + 2 ≤ 2 * largestInducedForestSize G + d + e := by
  have hT := add_vertex_to_independent hg T ht
  have hL : L ⊆ L ∪ R := Finset.subset_union_left
  have hR : R ⊆ L ∪ R := Finset.subset_union_right
  have htl := Disjoint.mono_right hL hdt
  have htr := Disjoint.mono_right hR hdt
  have hleaf := fun z hz => hone z (hL hz)
  have hleaf' := fun z hz => hone z (hR hz)
  obtain ⟨c⟩ := (inferInstance : Nonempty α)
  have hforest := one_center L T c hl ht (fun z hz _ => hleaf z hz)
  have hsize := forest_lower (s := L ∪ T) hforest
  rw [Finset.card_union_of_disjoint htl.symm] at hsize
  by_contra hbad
  have htri : ∀ t ∈ T, ∀ a ∈ L ∪ R, ∀ b ∈ L ∪ R,
      G.Adj t a → G.Adj b a → ¬G.Adj b t := by
    intro t ht a ha b hb hta hba hbt
    by_cases he : e = 0
    · exact no_triangle_inside hw (hfull he ht) (hsub ha) (hsub hb) hta hba hbt
    have hsmall : (K b).card ≤ 1 := by have := hcap b hb; omega
    have haK := hatt a ha t ht hta
    rw [← hcomp _ hb _ ha hba] at haK
    exact hba.ne (Finset.card_le_one.mp hsmall b (hatt b hb t ht hbt.symm) a haK)
  have hnon : R.Nonempty := by
    by_contra hn
    have hr0 : R.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hl1 : L.card = 1 := by omega
    have htw : T ⊆ W := hfull (by omega)
    obtain ⟨z, hz, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (T ∪ L).card < W.card by rw [Finset.card_union_of_disjoint htl]; omega)
    have hct : z ∉ T := fun h => hnot (Finset.mem_union_left _ h)
    have hcl : z ∉ L := fun h => hnot (Finset.mem_union_right _ h)
    have hh : ∀ t ∈ T, ∀ b ∈ L, G.Adj t b → G.Adj z b → ¬G.Adj z t :=
      fun _ ht _ hb htb hzb hzt => no_triangle_inside hw (htw ht) (hsub (hL hb)) hz htb hzb hzt
    obtain ⟨u, hu, v, hv, hne, _⟩ := forced_square ht hl htl hct hcl hleaf hh (by omega)
    exact hne (Finset.card_le_one.mp hl1.le u hu v hv)
  obtain ⟨z, hz⟩ := hnon
  have hzT := Finset.disjoint_left.mp htr.symm hz
  have hzL := Finset.disjoint_left.mp hdr.symm hz
  obtain ⟨a, ha, b, hb, hab, hza, hzb, x, hx, hxa, hxb⟩ :=
    forced_square ht hl htl hzT hzL hleaf
      (fun t ht u hu => htri t ht u (hL hu) z (hR hz)) (by omega)
  have haK := hatt _ (hL ha) _ hx hxa
  have hbK := hatt _ (hL hb) _ hx hxb
  rw [← hcomp _ (hR hz) _ (hL ha) hza] at haK
  rw [← hcomp _ (hR hz) _ (hL hb) hzb] at hbK
  have hge : 1 < (K z).card := Finset.one_lt_card.mpr ⟨a, haK, b, hbK, hab⟩
  have hle := hcap z (hR hz)
  have haT := Finset.disjoint_left.mp htl.symm ha
  have haR := Finset.disjoint_left.mp hdr ha
  obtain ⟨u, hu, v, hv, huv, hau, hav, y, hy, hyu, hyv⟩ :=
    forced_square ht hr htr haT haR hleaf'
      (fun t ht r hr => htri t ht r (hR hr) a (hL ha)) (by omega)
  have huK := hatt _ (hR hu) _ hy hyu
  have hvK := hatt _ (hR hv) _ hy hyv
  rw [← hcomp _ (hL ha) _ (hR hu) hau, ← hcomp _ (hR hz) _ (hL ha) hza] at huK
  rw [← hcomp _ (hL ha) _ (hR hv) hav, ← hcomp _ (hR hz) _ (hL ha) hza] at hvK
  have hp : ({a,b} : Finset α) ⊆ L := by simp [Finset.insert_subset_iff, ha, hb]
  have hq : ({u,v} : Finset α) ⊆ R := by simp [Finset.insert_subset_iff, hu, hv]
  have hs : ({a,b} : Finset α) ∪ {u,v} ⊆ K z := by
    apply Finset.union_subset <;> simp [Finset.insert_subset_iff, haK, hbK, huK, hvK]
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (Disjoint.mono hp hq hdr), Finset.card_pair hab,
    Finset.card_pair huv] at hc
  omega

end Attachments

section Cuts
variable [Fintype α] [DecidableEq α]

/-- Cut estimate for the minimum formula for a simple 2-matching.
U and T are the cut sets, H contains the vertices of W outside them with
at least two neighbors in T, and D contains the remaining vertices of W.
The bound on K accounts for the pairs of incidences already used by H. -/
theorem cut_estimate [Nontrivial α] (hg : G.Connected)
    {W T U H D : Finset α} (K : α → Finset α) (q : ℕ)
    (hw : (G.induce (W : Set α)).IsBipartite)
    (hbig : largestInducedForestSize G + 2 ≤ W.card)
    (hut : Disjoint U T) (ht : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (hh : H ⊆ W \ (U ∪ T)) (hd : D = (W \ (U ∪ T)) \ H)
    (hone : ∀ z ∈ D, ∀ x ∈ T, ∀ y ∈ T, G.Adj z x → G.Adj z y → x = y)
    (hatt : ∀ z ∈ D, ∀ x ∈ T, G.Adj x z → z ∈ K z)
    (hcomp : ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → K a = K b)
    (hcharge : H.card ≤ q) (hcap : ∀ z ∈ D, (K z).card + 2 * H.card ≤ 2 * q + 1) :
    W.card + T.card + 2 ≤ 2 * largestInducedForestSize G + U.card + q := by
  let S := U ∪ T
  let e := (S \ W).card
  have hs : S.card = U.card + T.card := Finset.card_union_of_disjoint hut
  have hsub : D ⊆ W := by
    intro z hz
    rw [hd] at hz
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  have hfull : e = 0 → T ⊆ W := by
    intro he z hz
    by_contra hn
    have hm : z ∈ S \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hz, hn⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨z, hm⟩)) he
  have hdt : Disjoint T D := by
    apply Finset.disjoint_left.mpr
    intro z hz hzd
    rw [hd] at hzd
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzd).1).2 (Finset.mem_union_right _ hz)
  have hD : (G.induce (D : Set α)).IsBipartite := by
    obtain ⟨c⟩ := hw
    refine ⟨Coloring.mk (fun v => c ⟨v.val, hsub v.property⟩) ?_⟩
    intro x y hxy
    exact c.valid (v := ⟨x.val, hsub x.property⟩) (w := ⟨y.val, hsub y.property⟩) hxy
  have splitD : ∃ L R : Finset α, Disjoint L R ∧ L ∪ R = D ∧ R.card ≤ L.card ∧
      (∀ x ∈ L, ∀ y ∈ L, ¬G.Adj x y) ∧ (∀ x ∈ R, ∀ y ∈ R, ¬G.Adj x y) := by
    obtain ⟨L, R, hlr, he, hl, hr⟩ := partition_of_bipartite hD
    rcases le_total R.card L.card with h | h
    · exact ⟨L, R, hlr, he, h, hl, hr⟩
    exact ⟨R, L, hlr.symm, (Finset.union_comm _ _).trans he, h, hr, hl⟩
  have hcount : D.card + H.card + S.card = W.card + e := by
    have hcut := Finset.card_sdiff_add_card_inter W S
    have hrev := Finset.card_sdiff_add_card_inter S W
    rw [Finset.inter_comm S W] at hrev
    have heq : D.card = (W \ S).card - H.card := by
      rw [hd]
      exact Finset.card_sdiff_of_subset hh
    have hle : H.card ≤ (W \ S).card := Finset.card_le_card hh
    change D.card + H.card + S.card = W.card + (S \ W).card
    omega
  obtain ⟨L, R, hlr, rfl, hord, hl, hr⟩ := splitD
  rw [Finset.card_union_of_disjoint hlr] at hcount
  have h := attachment_bound hg K (q - H.card) e hw hbig hsub hfull ht hl hr hdt hlr hord
    hone hatt hcomp (by intro z hz; have := hcap z hz; omega)
  omega

end Cuts

section Extension

/-- In a forest the neighbors of a vertex are independent. -/
theorem forest_no_triangle (hf : G.IsAcyclic) {x u v : α}
    (hu : G.Adj x u) (hv : G.Adj x v) : ¬G.Adj u v := by
  intro h
  have hp : (SimpleGraph.Walk.cons hu h.toWalk).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨h.isPath_toWalk, by simp [h.support_toWalk, hu.ne, hv.ne]⟩
  have he := hf.eq_snd_of_adj_start hp hv (by simp [h.support_toWalk])
  exact h.ne he.symm

/-- Two distinct vertices in a forest have at most one common neighbor. -/
theorem forest_shared (hf : G.IsAcyclic) {x z u v : α} (hx : x ≠ z)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hzu : G.Adj z u) (hzv : G.Adj z v) : u = v := by
  have hp : (SimpleGraph.Walk.cons hxu hzu.symm.toWalk).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hzu.symm.isPath_toWalk, by simp [hzu.symm.support_toWalk, hxu.ne, hx]⟩
  have hq : (SimpleGraph.Walk.cons hxv hzv.symm.toWalk).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hzv.symm.isPath_toWalk, by simp [hzv.symm.support_toWalk, hxv.ne, hx]⟩
  have he := (hf.subsingleton_path x z).elim ⟨_, hp⟩ ⟨_, hq⟩
  exact congrArg (fun w : G.Path x z => w.val.snd) he

variable [DecidableEq α]

/-- F is a largest induced forest in U. If adding x outside U preserves
acyclicity and x sees all of U except possibly the independent set A, then
F contains A and has independent centers with disjoint neighborhoods in A. -/
theorem extension_forces_stars {U A F : Finset α} {x : α}
    (ha : A ⊆ U) (hi : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
    (hsub : F ⊆ U) (hx : x ∉ U)
    (hmax : ∀ S : Finset α, S ⊆ U → (G.induce (S : Set α)).IsAcyclic → S.card ≤ F.card)
    (hadj : ∀ u ∈ U, u ∉ A → G.Adj x u)
    (hf : (G.induce (↑(insert x F) : Set α)).IsAcyclic) :
    A ⊆ F ∧ (∀ u ∈ F \ A, ∀ v ∈ F \ A, ¬G.Adj u v) ∧
      (∀ z ∈ A, ∀ u ∈ F \ A, ∀ v ∈ F \ A, G.Adj z u → G.Adj z v → u = v) := by
  let V : Set α := ↑(insert x F)
  let X : V := ⟨x, Finset.mem_insert_self _ _⟩
  let j : ∀ u ∈ F, V := fun u hu => ⟨u, Finset.mem_insert_of_mem hu⟩
  have link : ∀ u ∈ F \ A, G.Adj x u := fun u hu =>
    hadj _ (hsub (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2
  have hc : ∀ u ∈ F \ A, ∀ v ∈ F \ A, ¬G.Adj u v := by
    intro u hu v hv
    exact forest_no_triangle hf (x := X) (u := j u (Finset.mem_sdiff.mp hu).1)
      (v := j v (Finset.mem_sdiff.mp hv).1) (link _ hu) (link _ hv)
  have hleaf : ∀ z ∈ F, ∀ u ∈ F \ A, ∀ v ∈ F \ A, G.Adj z u → G.Adj z v → u = v := by
    intro z hz u hu v hv hzu hzv
    have hne : X ≠ j z hz := by
      intro he
      exact hx ((show x = z from congrArg Subtype.val he).symm ▸ hsub hz)
    have he := forest_shared hf hne (u := j u (Finset.mem_sdiff.mp hu).1)
      (v := j v (Finset.mem_sdiff.mp hv).1) (link _ hu) (link _ hv) hzu hzv
    exact congrArg Subtype.val he
  have hall : A ⊆ F := by
    intro z hz
    by_contra hm
    let L := insert z (F ∩ A)
    have hl : L ⊆ A := Finset.insert_subset hz Finset.inter_subset_right
    have hfore := one_center L (F \ A) z
      (fun u hu v hv => hi _ (hl hu) _ (hl hv)) hc (by
        intro u hu hne
        exact hleaf u (Finset.mem_inter.mp ((Finset.mem_insert.mp hu).resolve_left hne)).1)
    have heq : L ∪ (F \ A) = insert z F := by
      ext y
      simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [heq] at hfore
    have h := hmax _ (Finset.insert_subset (ha hz) hsub) hfore
    rw [Finset.card_insert_of_notMem hm] at h
    omega
  exact ⟨hall, hc, fun z hz => hleaf z (hall hz)⟩

/-- Two new vertices of the same color leave at most one forest vertex
outside that color class. -/
theorem same_side_bound {S L : Finset α} {x y : α} (hne : x ≠ y) (hx : x ∈ S)
    (hy : y ∈ S) (hf : (G.induce (S : Set α)).IsAcyclic)
    (hadj : ∀ z ∈ S, z ∉ L → G.Adj x z ∧ G.Adj y z) :
    S.card ≤ L.card + 1 := by
  let j : ∀ u ∈ S, ↥(S : Set α) := fun u hu => ⟨u, hu⟩
  have hn : j x hx ≠ j y hy := fun h => hne (congrArg Subtype.val h)
  have hcap : (S \ L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨huS, huL⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvS, hvL⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hxu, hyu⟩ := hadj u huS huL
    obtain ⟨hxv, hyv⟩ := hadj v hvS hvL
    have he := forest_shared hf hn (u := j u huS) (v := j v hvS) hxu hxv hyu hyv
    exact congrArg Subtype.val he
  have hi : (S ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
  have he := Finset.card_sdiff_add_card_inter S L
  omega

omit [DecidableEq α] in
/-- If a forest contains an edge xy and all remaining vertices see x or y,
the remaining vertices are independent. -/
theorem opposite_sides {S U : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (hf : (G.induce (S : Set α)).IsAcyclic)
    (hs : U ⊆ S) (hxU : x ∉ U) (hyU : y ∉ U)
    (hadj : ∀ z ∈ U, G.Adj x z ∨ G.Adj y z) :
    ∀ u ∈ U, ∀ v ∈ U, ¬G.Adj u v := by
  let j : ∀ u ∈ S, ↥(S : Set α) := fun u hu => ⟨u, hu⟩
  have neX : ∀ v ∈ U, x ≠ v := fun v hv h => hxU (h.symm ▸ hv)
  have neY : ∀ u ∈ U, y ≠ u := fun u hu h => hyU (h.symm ▸ hu)
  have cross : ∀ u ∈ U, ∀ v ∈ U, G.Adj x u → G.Adj y v → ¬G.Adj u v := by
    intro u hu v hv hxu hyv huv
    have hn : j x hx ≠ j v (hs hv) := fun h => neX v hv (congrArg Subtype.val h)
    have he := forest_shared hf hn (u := j y hy) (v := j u (hs hu)) hxy hxu hyv.symm huv.symm
    exact neY u hu (congrArg Subtype.val he)
  intro u hu v hv huv
  rcases hadj u hu with hxu | hyu <;> rcases hadj v hv with hxv | hyv
  · exact forest_no_triangle hf (x := j x hx) (u := j u (hs hu))
      (v := j v (hs hv)) hxu hxv huv
  · exact cross u hu v hv hxu hyv huv
  · exact cross v hv u hu hxv hyu huv.symm
  · exact forest_no_triangle hf (x := j y hy) (u := j u (hs hu))
      (v := j v (hs hv)) hyu hyv huv

end Extension

end Wowii40

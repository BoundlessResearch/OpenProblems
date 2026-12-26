import Boundless.Problems.FC.WowII72

namespace BR.WowII72CE

open SimpleGraph Boundless.Problems.FC.WowII72

universe u

/-- Vertex classes: 0 hub, 1 2 first pair, 3 first clique, 4 5 second pair, 6 second clique. -/
def clsL : List (Fin 7) := [0, 1, 2, 4, 5, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6]

def cls (i : Fin 19) : Fin 7 := clsL.getD i.val 0

def E : List (Fin 7 × Fin 7) := [(0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (2, 3), (4, 6), (5, 6)]

def R (i j : Fin 7) : Bool :=
  (i == j && (i == 3 || i == 6)) || E.contains (i, j) || E.contains (j, i)

/-- A 1-Lipschitz potential on classes. -/
def F (i : Fin 7) : ℕ := [2, 1, 1, 0, 3, 3, 4].getD i.val 0

theorem R_symm : ∀ i j, R i j = true → R j i = true := by decide

theorem F_lip : ∀ i j, R i j = true → F i ≤ F j + 1 := by decide

theorem F_two : ∀ i, F i = 2 → i = 0 := by decide

theorem cls_twin : ∀ a b : Fin 19, a ≠ b → cls a = cls b → R (cls a) (cls a) = true := by decide

theorem near : ∀ a : Fin 19, a = 0 ∨ (a ≠ 0 ∧ R (cls 0) (cls a) = true) ∨
    ∃ b : Fin 19, b ≠ 0 ∧ b ≠ a ∧ R (cls 0) (cls b) = true ∧ R (cls b) (cls a) = true := by
  decide

theorem nbr_indep : ∀ a b : Fin 19, R (cls 0) (cls a) = true → R (cls 0) (cls b) = true →
    R (cls a) (cls b) = false := by decide

theorem classes6 (T : Finset (Fin 7)) (hT : 6 ≤ T.card) :
    (0 ∈ T ∧ 1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T) ∨ (0 ∈ T ∧ 4 ∈ T ∧ 5 ∈ T ∧ 6 ∈ T) ∨
      (0 ∉ T ∧ 1 ∈ T ∧ 4 ∈ T) := by
  have pair : ∀ i j : Fin 7, i ≠ j → i ∈ T ∨ j ∈ T := by
    intro i j hij
    by_contra h
    rw [not_or] at h
    have hsub : T ⊆ (Finset.univ.erase i).erase j := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e => h.2 (e ▸ hx), fun e => h.1 (e ▸ hx)⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hij]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin] at h1
    omega
  by_cases h0 : (0 : Fin 7) ∈ T
  · by_cases h123 : (1 : Fin 7) ∈ T ∧ (2 : Fin 7) ∈ T ∧ (3 : Fin 7) ∈ T
    · exact Or.inl ⟨h0, h123⟩
    · right; left
      simp only [not_and_or] at h123
      rcases h123 with h | h | h <;>
        exact ⟨h0, (pair _ 4 (by decide)).resolve_left h, (pair _ 5 (by decide)).resolve_left h,
          (pair _ 6 (by decide)).resolve_left h⟩
  · exact Or.inr (Or.inr ⟨h0, (pair 0 1 (by decide)).resolve_left h0,
      (pair 0 4 (by decide)).resolve_left h0⟩)

abbrev V := ULift.{u} (Fin 19)

def G : SimpleGraph V.{u} where
  Adj x y := x ≠ y ∧ R (cls x.down) (cls y.down) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, R_symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (G.{u}).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ R (cls x.down) (cls y.down) = true))

theorem adj_iff {x y : V.{u}} : G.Adj x y ↔ x ≠ y ∧ R (cls x.down) (cls y.down) = true := Iff.rfl

theorem adj_of_cls {x y : V.{u}} {i j : Fin 7} (hx : cls x.down = i) (hy : cls y.down = j)
    (hij : i ≠ j) (hR : R i j = true) : G.Adj x y := by
  refine ⟨?_, by rw [hx, hy]; exact hR⟩
  rintro rfl
  exact hij (hx.symm.trans hy)

theorem connected : G.{u}.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0⟩, fun w => ?_⟩
  rcases near w.down with h | ⟨h1, h2⟩ | ⟨b, hb0, hbw, h1, h2⟩
  · have : w = ⟨0⟩ := ULift.ext h
    subst this; rfl
  · exact Adj.reachable (adj_iff.mpr ⟨fun h => h1 (by rw [← h]), h2⟩)
  · have e1 : G.Adj (⟨0⟩ : V.{u}) ⟨b⟩ := adj_iff.mpr ⟨fun h => hb0 (by
      rw [show b = (⟨b⟩ : V.{u}).down from rfl, ← h]), h1⟩
    have e2 : G.Adj (⟨b⟩ : V.{u}) w := adj_iff.mpr ⟨fun h => hbw (by
      rw [show b = (⟨b⟩ : V.{u}).down from rfl, h]), h2⟩
    exact e1.reachable.trans e2.reachable

theorem walk_F {x y : V.{u}} (p : G.Walk x y) :
    F (cls x.down) ≤ F (cls y.down) + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := F_lip _ _ h.2
    rw [Walk.length_cons]
    omega

theorem ecc_ge (x y : V.{u}) :
    F (cls x.down) - F (cls y.down) ≤ (G.eccent x).toNat ∧
      F (cls y.down) - F (cls x.down) ≤ (G.eccent x).toNat := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_edist x y
  have h1 := walk_F p
  have h2 := walk_F p.reverse
  rw [Walk.length_reverse] at h2
  have hle : (p.length : ℕ∞) ≤ G.eccent x := hp ▸ edist_le_eccent
  have hne : G.eccent x ≠ ⊤ := by
    obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite x
    rw [← hw]
    exact edist_ne_top_iff_reachable.mpr (connected.preconnected x w)
  have : p.length ≤ (G.eccent x).toNat := by
    have := ENat.toNat_le_toNat hle hne
    simpa using this
  omega

def g (i : Fin 19) : ℕ := max (F (cls i)) (4 - F (cls i))

theorem g_sum : ∑ i : Fin 19, g i = 70 := by decide

theorem ecc_sum : 70 ≤ ∑ x : V.{u}, (G.eccent x).toNat := by
  calc 70 = ∑ i : Fin 19, g i := g_sum.symm
    _ = ∑ x : V.{u}, g x.down := (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
        have h5 := (ecc_ge x ⟨5⟩).1
        have h12 := (ecc_ge x ⟨12⟩).2
        have e5 : F (cls 5) = 0 := rfl
        have e12 : F (cls 12) = 4 := rfl
        simp only [e5, e12] at h5 h12
        unfold g
        omega

theorem avg_ge : (70 : ℝ) / 19 ≤ averageEccentricity G.{u} := by
  unfold averageEccentricity
  rw [Fintype.card_ulift, Fintype.card_fin]
  have : ((70 : ℕ) : ℝ) ≤ ((∑ x : V.{u}, (G.eccent x).toNat : ℕ) : ℝ) := by
    exact_mod_cast ecc_sum
  push_cast at this ⊢
  gcongr

theorem lam_ge : 4 ≤ indepNeighborsCard G.{u} ⟨0⟩ := by
  unfold indepNeighborsCard
  have hI : (G.induce (G.neighborSet ⟨0⟩)).IsIndepSet
      ((Finset.univ : Finset (G.neighborSet ⟨0⟩)) : Set (G.neighborSet ⟨0⟩)) := by
    intro a _ b _ _ hab
    have ha : R (cls 0) (cls a.1.down) = true := a.2.2
    have hb : R (cls 0) (cls b.1.down) = true := b.2.2
    have := nbr_indep _ _ ha hb
    have h2 : R (cls a.1.down) (cls b.1.down) = true := hab.2
    rw [this] at h2
    exact absurd h2 (by decide)
  have := hI.card_le_indepNum
  refine le_trans ?_ this
  rw [Finset.card_univ]
  decide

theorem ne_of_cls {x y : V.{u}} {i j : Fin 7} (hx : cls x.down = i) (hy : cls y.down = j)
    (hij : i ≠ j) : x ≠ y := by
  rintro rfl
  exact hij (hx.symm.trans hy)

theorem no_tri {S : Set V.{u}} (hA : (G.induce S).IsAcyclic) {x y z : V.{u}} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hA (v := (⟨x, hx⟩ : ↥S)) (w := (⟨y, hy⟩ : ↥S)) hxy
  rw [isBridge_iff_forall_walk_mem_edges] at hb
  have h := hb (Walk.cons (u := (⟨x, hx⟩ : ↥S)) (v := (⟨z, hz⟩ : ↥S)) hzx.symm
    (Walk.cons (v := (⟨y, hy⟩ : ↥S)) hyz.symm Walk.nil))
  have n1 := hxy.ne
  have n2 := hyz.ne
  have n3 := hzx.ne
  have h' : s((⟨x, hx⟩ : ↥S), ⟨y, hy⟩) ∈ [s((⟨x, hx⟩ : ↥S), ⟨z, hz⟩), s((⟨z, hz⟩ : ↥S), ⟨y, hy⟩)] := h
  simp [n1, n2, n1.symm, n3.symm] at h'

theorem no_c4 {S : Set V.{u}} (hA : (G.induce S).IsAcyclic) {x y z w : V.{u}} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hwx : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hA (v := (⟨x, hx⟩ : ↥S)) (w := (⟨y, hy⟩ : ↥S)) hxy
  rw [isBridge_iff_forall_walk_mem_edges] at hb
  have h := hb (Walk.cons (u := (⟨x, hx⟩ : ↥S)) (v := (⟨w, hw⟩ : ↥S)) hwx.symm
    (Walk.cons (v := (⟨z, hz⟩ : ↥S)) hzw.symm (Walk.cons (v := (⟨y, hy⟩ : ↥S)) hyz.symm Walk.nil)))
  have n1 := hxy.ne
  have n2 := hyz.ne
  have n3 := hzw.ne
  have n4 := hwx.ne
  have h' : s((⟨x, hx⟩ : ↥S), ⟨y, hy⟩) ∈ [s((⟨x, hx⟩ : ↥S), ⟨w, hw⟩), s((⟨w, hw⟩ : ↥S), ⟨z, hz⟩),
    s((⟨z, hz⟩ : ↥S), ⟨y, hy⟩)] := h
  simp [n1, n2, n1.symm, n4.symm, hxz, hyw] at h'

theorem twin {S : Set V.{u}} (hT : (G.induce S).IsTree) {x x' y : V.{u}} (hx : x ∈ S)
    (hx' : x' ∈ S) (hy : y ∈ S) (hne : x ≠ x') (hc : cls x.down = cls x'.down) (hyx : y ≠ x)
    (hyx' : y ≠ x') : False := by
  obtain ⟨p⟩ := hT.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {a | a.1 = x ∨ a.1 = x'} (Or.inl rfl)
    (by simp [hyx, hyx'])
  have hadj : G.Adj d.fst.1 d.snd.1 := d.adj
  have hz1 : d.snd.1 ≠ x := fun h => hd2 (Or.inl h)
  have hz2 : d.snd.1 ≠ x' := fun h => hd2 (Or.inr h)
  have hcf : cls d.fst.1.down = cls x.down := by
    rcases hd1 with h | h
    · rw [h]
    · rw [h, hc]
  have hR : R (cls x.down) (cls d.snd.1.down) = true := hcf ▸ hadj.2
  have a1 : G.Adj x d.snd.1 := ⟨hz1.symm, hR⟩
  have a2 : G.Adj x' d.snd.1 := ⟨hz2.symm, hc ▸ hR⟩
  have hdn : x.down ≠ x'.down := fun h => hne (ULift.ext h)
  have a3 : G.Adj x x' := ⟨hne, by rw [← hc]; exact cls_twin _ _ hdn hc⟩
  exact no_tri hT.isAcyclic hx hx' d.snd.2 a3 a2 a1.symm

theorem tree_le (s : Finset V.{u}) (hs : (G.induce (s : Set V.{u})).IsTree) : s.card ≤ 5 := by
  by_contra hlt
  rw [not_le] at hlt
  by_cases htw : ∃ x ∈ s, ∃ x' ∈ s, x ≠ x' ∧ cls x.down = cls x'.down
  · obtain ⟨x, hx, x', hx', hne, hc⟩ := htw
    have hsub : s ⊆ {x, x'} := by
      intro y hy
      by_contra hy'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      exact twin hs hx hx' hy hne hc hy'.1 hy'.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le x ({x'} : Finset V.{u})
    rw [Finset.card_singleton] at h2
    omega
  · have hinj : Set.InjOn (fun x : V.{u} => cls x.down) s := by
      intro a ha b hb h
      by_contra hab
      exact htw ⟨a, ha, b, hb, hab, h⟩
    have hcard := Finset.card_image_of_injOn hinj
    have h6 : 6 ≤ (s.image fun x : V.{u} => cls x.down).card := by omega
    have hmem : ∀ i, i ∈ s.image (fun x : V.{u} => cls x.down) → ∃ x ∈ s, cls x.down = i := by
      intro i hi
      simpa using hi
    rcases classes6 _ h6 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h4, h5, h6'⟩ | ⟨h0, h1, h4⟩
    · obtain ⟨a, ha, ca⟩ := hmem 0 h0
      obtain ⟨b, hb, cb⟩ := hmem 1 h1
      obtain ⟨c, hc, cc⟩ := hmem 3 h3
      obtain ⟨d, hd, cd⟩ := hmem 2 h2
      exact no_c4 hs.isAcyclic (S := (s : Set V.{u})) ha hb hc hd
        (adj_of_cls ca cb (by decide) (by decide)) (adj_of_cls cb cc (by decide) (by decide))
        (adj_of_cls cc cd (by decide) (by decide)) (adj_of_cls cd ca (by decide) (by decide))
        (ne_of_cls ca cc (by decide)) (ne_of_cls cb cd (by decide))
    · obtain ⟨a, ha, ca⟩ := hmem 0 h0
      obtain ⟨b, hb, cb⟩ := hmem 4 h4
      obtain ⟨c, hc, cc⟩ := hmem 6 h6'
      obtain ⟨d, hd, cd⟩ := hmem 5 h5
      exact no_c4 hs.isAcyclic (S := (s : Set V.{u})) ha hb hc hd
        (adj_of_cls ca cb (by decide) (by decide)) (adj_of_cls cb cc (by decide) (by decide))
        (adj_of_cls cc cd (by decide) (by decide)) (adj_of_cls cd ca (by decide) (by decide))
        (ne_of_cls ca cc (by decide)) (ne_of_cls cb cd (by decide))
    · obtain ⟨a, ha, ca⟩ := hmem 1 h1
      obtain ⟨b, hb, cb⟩ := hmem 4 h4
      obtain ⟨p⟩ := hs.connected.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {z | F (cls z.1.down) ≤ 1}
        (by show F (cls a.down) ≤ 1; rw [ca]; decide)
        (by show ¬ F (cls b.down) ≤ 1; rw [cb]; decide)
      have hadj : G.Adj d.fst.1 d.snd.1 := d.adj
      have hl := F_lip _ _ (R_symm _ _ hadj.2)
      have hd1' : F (cls d.fst.1.down) ≤ 1 := hd1
      have hd2' : ¬ F (cls d.snd.1.down) ≤ 1 := hd2
      have h2 : F (cls d.snd.1.down) = 2 := by omega
      exact h0 (Finset.mem_image.mpr ⟨d.snd.1, d.snd.2, F_two _ h2⟩)

theorem tree_size : largestInducedTreeSize G.{u} ≤ 5 := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro _ ⟨s, rfl, hs⟩
  exact tree_le s hs

theorem not_goal : ¬ Goal.{u} := by
  intro h
  have key := @h V.{u} _ _ _ G connected
  dsimp only at key
  have hc := (Int.le_ceil _).trans key
  have key2 : ∀ M : ℕ, 4 ≤ M →
      averageEccentricity G.{u} + (M : ℝ) / 3 ≤ (largestInducedTreeSize G.{u} : ℝ) → False := by
    intro M hM h'
    have hA := avg_ge.{u}
    have hT : (largestInducedTreeSize G.{u} : ℝ) ≤ 5 := by exact_mod_cast tree_size.{u}
    have hM' : (4 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  exact key2 _ (le_trans lam_ge (Finset.le_max' _ _ (Finset.mem_image_of_mem _
    (Finset.mem_univ _)))) hc

end BR.WowII72CE

theorem BR.solution : ¬ Boundless.Problems.FC.WowII72.Goal := BR.WowII72CE.not_goal

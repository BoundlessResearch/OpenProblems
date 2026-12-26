/-
Boundless Curated CS-B-ROUT-0031 (lower track): integrality gap `>= 2/5` for weighted
unit-demand multicommodity flow (capacitated path packing) in trees.

Formalization of the `2/5` lower bound of Elfarouk Harb (arXiv:2609.07949, 2026),
combining:
1. Iterative LP rounding with `+2` additive edge-capacity violation of Könemann, Parekh,
   and Pritchard (Algorithmica 68(3), 776-804, 2014).
2. Private-leaf 4-copy tree reduction, Packing Lemma A.1, and 10-coloring recursion on
   attached stars (Harb, Theorem 5.2).
3. Degree-choosability (Borodin 1977; Erdős, Rubin, and Taylor 1980) and its line-graph
   edge-precoloring specialization (Edwards, Girão, van den Heuvel, Kang, Puleo, and
   Sereni, Electron. J. Combin. 25(3), P3.1, 2018, Theorem 9; Harb, Lemma 5.1).
-/
import Boundless.Problems.Curated.TreeMulticommodityFlowGap
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace CsBRout0031Lower

open Classical Finset SimpleGraph
open Boundless.Problems.Curated.TreeMulticommodityFlowGap

/-! ### Part 1: Tree paths, edge usage, connected components, and walk parity -/

private def UsesTree {V : Type*} (T : SimpleGraph V) (e : Sym2 V) (s t : V) : Prop :=
  ¬ (T.deleteEdges {e}).Reachable s t

private lemma usesTree_self {V : Type*} (T : SimpleGraph V) (e : Sym2 V) (v : V) :
    ¬ UsesTree T e v v := fun h => h (Reachable.refl v)

private lemma usesTree_symm {V : Type*} (T : SimpleGraph V) (e : Sym2 V) (s t : V) :
    UsesTree T e s t ↔ UsesTree T e t s :=
  ⟨fun h hr => h hr.symm, fun h hr => h hr.symm⟩

private lemma usesTree_mem_edgeSet {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} {s t : V} (h : UsesTree T e s t) : e ∈ T.edgeSet := by
  by_contra hne
  have hde : T.deleteEdges {e} = T := by
    ext u v
    simp only [deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro hadj heq
    exact hne (heq ▸ hadj)
  exact h (hde.symm ▸ hT.connected s t)

private noncomputable def uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (s t : V) : T.Walk s t :=
  (hT.existsUnique_path s t).choose

private lemma uniquePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (s t : V) :
    (uniquePath hT s t).IsPath :=
  (hT.existsUnique_path s t).choose_spec.1

private lemma uniquePath_eq_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s t : V} {p : T.Walk s t} (hp : p.IsPath) : p = uniquePath hT s t :=
  (hT.existsUnique_path s t).choose_spec.2 p hp

private lemma usesTree_iff_mem_edges_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (e : Sym2 V) (s t : V) :
    UsesTree T e s t ↔ e ∈ (uniquePath hT s t).edges := by
  constructor
  · intro h
    by_contra hne
    have hmem : ∀ e' ∈ (uniquePath hT s t).edges, e' ∉ ({e} : Set (Sym2 V)) := by
      intro e' he' hEq; rw [Set.mem_singleton_iff] at hEq; exact hne (hEq ▸ he')
    exact h ⟨(uniquePath hT s t).toDeleteEdges {e} hmem⟩
  · intro hmem ⟨q⟩
    let q' : T.Walk s t := q.map (Hom.ofLE (deleteEdges_le {e}))
    have hnot_q' : e ∉ q'.edges := by
      rw [Walk.edges_map]
      intro hIn
      obtain ⟨e', he', hEq⟩ := List.mem_map.mp hIn
      have heq : e' = e := by simpa using hEq
      have hadj : e' ∈ (T.deleteEdges {e}).edgeSet := Walk.edges_subset_edgeSet q he'
      rw [edgeSet_deleteEdges] at hadj
      exact hadj.2 (heq ▸ Set.mem_singleton e)
    let hpath := q'.toPath
    have hsub : hpath.1.edges ⊆ q'.edges := Walk.edges_toPath_subset_edges q'
    have hEq := uniquePath_eq_of_isPath hT hpath.2
    exact hnot_q' (hsub (hEq ▸ hmem))

private lemma uniquePath_length_eq_card_uses {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (s t : V) :
    (uniquePath hT s t).length = (T.edgeFinset.filter (fun e => UsesTree T e s t)).card := by
  have hnodup : (uniquePath hT s t).edges.Nodup := (uniquePath_isPath hT s t).edges_nodup
  have hlen : (uniquePath hT s t).length = (uniquePath hT s t).edges.length :=
    (Walk.length_edges _).symm
  rw [hlen, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext e
  simp only [List.mem_toFinset, mem_filter, mem_edgeFinset, usesTree_iff_mem_edges_uniquePath hT]
  exact ⟨fun h => ⟨Walk.edges_subset_edgeSet _ h, h⟩, fun h => h.2⟩

private lemma leaf_unique_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {a v : V} (hadj : T.Adj a v) (hdeg : T.degree a = 1) :
    ∀ u, T.Adj a u → u = v := by
  intro u hu
  have hv_mem : v ∈ T.neighborFinset a := (T.mem_neighborFinset a v).mpr hadj
  have hu_mem : u ∈ T.neighborFinset a := (T.mem_neighborFinset a u).mpr hu
  have hcard : (T.neighborFinset a).card = 1 := hdeg
  obtain ⟨w, hw⟩ := card_eq_one.mp hcard
  rw [hw, mem_singleton] at hv_mem hu_mem
  exact hu_mem.trans hv_mem.symm

private lemma leaf_not_mem_path_support {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {a v x y : V} (hadj : T.Adj a v) (hdeg : T.degree a = 1)
    (hxa : x ≠ a) (hya : y ≠ a) {p : T.Walk x y} (hp : p.IsPath) :
    a ∉ p.support := by
  have huniq := leaf_unique_neighbor hadj hdeg
  intro ha_mem
  have hspec := Walk.take_spec p ha_mem
  have hsup :
      p.support = (p.takeUntil a ha_mem).support ++ (p.dropUntil a ha_mem).support.tail := by
    rw [← Walk.support_append, hspec]
  have hnodup := hp.support_nodup
  rw [hsup] at hnodup
  have hdisj := List.nodup_append.mp hnodup
  have hleft : v ∈ (p.takeUntil a ha_mem).support := by
    have hlen : 0 < (p.takeUntil a ha_mem).reverse.length := by
      rw [Walk.length_reverse]
      cases ht : p.takeUntil a ha_mem with
      | nil => exact absurd rfl hxa
      | cons _ _ => simp
    cases hr : (p.takeUntil a ha_mem).reverse with
    | nil => rw [hr] at hlen; simp at hlen
    | cons ha_prev wprev =>
      rename_i u1
      have hu1 : u1 = v := huniq u1 ha_prev
      have hmem : v ∈ (Walk.cons ha_prev wprev).support := by
        rw [← hu1, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support wprev)
      rw [← hr, Walk.support_reverse, List.mem_reverse] at hmem
      exact hmem
  have hright : v ∈ (p.dropUntil a ha_mem).support.tail := by
    cases hd : p.dropUntil a ha_mem with
    | nil => exact absurd rfl hya.symm
    | cons ha_next wnext =>
      rename_i u2
      have hu2 : u2 = v := huniq u2 ha_next
      rw [Walk.support_cons, List.tail_cons, ← hu2]
      exact Walk.start_mem_support wnext
  exact hdisj.2.2 v hleft v hright rfl

private lemma usesTree_of_leaf_incident {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {a v : V} (hadj : T.Adj a v) (hdeg : T.degree a = 1) :
    (∀ t, t ≠ a → UsesTree T s(a, v) a t) ∧
    (∀ x y, x ≠ a → y ≠ a → ¬ UsesTree T s(a, v) x y) ∧
    (∀ e t, e ≠ s(a, v) → t ≠ a → (UsesTree T e a t ↔ UsesTree T e v t)) := by
  have hpath_at : ∀ t, t ≠ a → uniquePath hT a t = Walk.cons hadj (uniquePath hT v t) := by
    intro t hta
    have hnot : a ∉ (uniquePath hT v t).support :=
      leaf_not_mem_path_support hadj hdeg hadj.ne.symm hta (uniquePath_isPath hT v t)
    have hcons_path : (Walk.cons hadj (uniquePath hT v t)).IsPath :=
      (uniquePath_isPath hT v t).cons hnot
    exact (uniquePath_eq_of_isPath hT hcons_path).symm
  refine ⟨?_, ?_, ?_⟩
  · intro t hta
    rw [usesTree_iff_mem_edges_uniquePath hT, hpath_at t hta]
    simp
  · intro x y hxa hya huse
    rw [usesTree_iff_mem_edges_uniquePath hT] at huse
    have ha_mem : a ∈ (uniquePath hT x y).support :=
      Walk.fst_mem_support_of_mem_edges (uniquePath hT x y) huse
    exact leaf_not_mem_path_support hadj hdeg hxa hya (uniquePath_isPath hT x y) ha_mem
  · intro e t he hta
    rw [usesTree_iff_mem_edges_uniquePath hT, usesTree_iff_mem_edges_uniquePath hT,
      hpath_at t hta, Walk.edges_cons, List.mem_cons]
    exact ⟨fun h => h.resolve_left he, Or.inr⟩

-- Deleting `L ⊆ T.edgeFinset` splits a tree `T` into `L.card + 1` connected components.
private lemma card_components_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ L : Finset (Sym2 V), L ⊆ T.edgeFinset →
      Fintype.card (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent = L.card + 1 := by
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro _
    have hEq : T.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = T := by
      ext u v; simp
    rw [hEq, card_empty, zero_add]
    have hne : Nonempty T.ConnectedComponent := ⟨T.connectedComponentMk hT.connected.nonempty.some⟩
    have hsub : Subsingleton T.ConnectedComponent := by
      constructor; intro c1 c2
      obtain ⟨u, rfl⟩ := c1.exists_rep
      obtain ⟨v, rfl⟩ := c2.exists_rep
      exact ConnectedComponent.eq.mpr (hT.connected u v)
    exact Fintype.card_eq_one_iff.mpr ⟨hne.some, fun c => hsub.elim c hne.some⟩
  | insert e L he_not ih =>
    intro hsub
    have hLsub : L ⊆ T.edgeFinset := subset_trans (subset_insert e L) hsub
    have heT : e ∈ T.edgeSet := mem_edgeFinset.mp (hsub (mem_insert_self e L))
    set G1 := T.deleteEdges (L : Set (Sym2 V))
    set G2 := T.deleteEdges ((insert e L : Finset (Sym2 V)) : Set (Sym2 V))
    have hG2_eq : G2 = G1.deleteEdges {e} := by
      ext u v; simp only [G1, G2, deleteEdges_adj, coe_insert, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]; tauto
    have hle : G2 ≤ G1 := by rw [hG2_eq]; exact deleteEdges_le _
    obtain ⟨x, y⟩ := e
    have hxyT : T.Adj x y := heT
    have hxy1 : G1.Adj x y := deleteEdges_adj.mpr ⟨hxyT, fun h => he_not (mem_coe.mp h)⟩
    have hnot2 : ¬ G2.Reachable x y := by
      intro hr
      have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic heT
      rw [isBridge_iff] at hbr
      have hle' : G2 ≤ T.deleteEdges {s(x, y)} := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        exact ⟨huv.1, fun h => huv.2 (by simp [Set.mem_singleton_iff.mp h])⟩
      exact hbr (hr.mono hle')
    -- Map φ : G2.ConnectedComponent → G1.ConnectedComponent
    let φ : G2.ConnectedComponent → G1.ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE hle)
    have hφ_mk : ∀ u : V, φ (G2.connectedComponentMk u) = G1.connectedComponentMk u := fun _ => rfl
    let C0 : G1.ConnectedComponent := G1.connectedComponentMk x
    let Cx : G2.ConnectedComponent := G2.connectedComponentMk x
    let Cy : G2.ConnectedComponent := G2.connectedComponentMk y
    have hCxCy : Cx ≠ Cy := fun h => hnot2 (ConnectedComponent.eq.mp h)
    -- Every vertex in C0 reaches x or y in G2; vertices outside C0 stay in unique component
    have hreach_or : ∀ u : V, G1.Reachable u x → G2.Reachable u x ∨ G2.Reachable u y := by
      intro u ⟨p⟩
      have hq := p.toPath
      by_cases hmem : s(x, y) ∈ hq.1.edges
      · -- Find first vertex in {x, y} along hq.1
        have hlift : ∀ {a b : V} (w : G1.Walk a b), (x ∈ w.support ∨ y ∈ w.support) →
            G2.Reachable a x ∨ G2.Reachable a y := by
          intro a b w
          induction w with
          | nil =>
            intro hxy; rcases hxy with hx | hy
            · left; rw [Walk.support_nil, List.mem_singleton] at hx
              subst hx; exact Reachable.refl _
            · right; rw [Walk.support_nil, List.mem_singleton] at hy
              subst hy; exact Reachable.refl _
          | @cons a c b hac w ihw =>
            intro hxy
            by_cases hax : a = x
            · left; subst hax; exact Reachable.refl _
            by_cases hay : a = y
            · right; subst hay; exact Reachable.refl _
            have hne_e : s(a, c) ≠ s(x, y) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hax rfl
              · exact hay rfl
            have hac2 : G2.Adj a c := by
              rw [hG2_eq, deleteEdges_adj]; exact ⟨hac, fun h => hne_e (Set.mem_singleton_iff.mp h)⟩
            have hxy' : x ∈ w.support ∨ y ∈ w.support := by
              rcases hxy with hx | hy
              · rw [Walk.support_cons, List.mem_cons] at hx
                exact Or.inl (hx.resolve_left (Ne.symm hax))
              · rw [Walk.support_cons, List.mem_cons] at hy
                exact Or.inr (hy.resolve_left (Ne.symm hay))
            rcases ihw hxy' with hr1 | hr2
            · exact Or.inl (hac2.reachable.trans hr1)
            · exact Or.inr (hac2.reachable.trans hr2)
        exact hlift hq.1 (Or.inl (Walk.end_mem_support hq.1))
      · left
        have havoid : ∀ e' ∈ hq.1.edges, e' ∉ ({s(x, y)} : Set (Sym2 V)) := by
          intro e' he' hEq; rw [Set.mem_singleton_iff] at hEq; exact hmem (hEq ▸ he')
        exact ⟨hG2_eq ▸ hq.1.toDeleteEdges {s(x, y)} havoid⟩
    -- Fibers of φ: fiber(C0) = {Cx, Cy} (card 2), fiber(C ≠ C0) has card 1!
    have hfib : ∀ C : G1.ConnectedComponent,
        (univ.filter (fun D : G2.ConnectedComponent => φ D = C)).card =
          if C = C0 then 2 else 1 := by
      intro C
      by_cases hC0 : C = C0
      · rw [hC0]; simp only [ite_true]
        have heq : (univ.filter (fun D : G2.ConnectedComponent => φ D = C0)) = {Cx, Cy} := by
          ext D; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          obtain ⟨z, hz⟩ := D.exists_rep
          have hz' : G2.connectedComponentMk z = D := hz
          rw [← hz', hφ_mk]
          constructor
          · intro hzx0
            have hr : G1.Reachable z x := ConnectedComponent.eq.mp hzx0
            rcases hreach_or z hr with hzx | hzy
            · exact Or.inl (ConnectedComponent.eq.mpr hzx)
            · exact Or.inr (ConnectedComponent.eq.mpr hzy)
          · rintro (hEq | hEq)
            · rw [← hφ_mk z, hEq]; rfl
            · rw [← hφ_mk z, hEq]; exact ConnectedComponent.eq.mpr hxy1.reachable.symm
        rw [heq, card_pair hCxCy]
      · rw [ite_eq_right (fun hp => absurd hp hC0)]
        obtain ⟨u, hu⟩ := C.exists_rep
        have hu' : G1.connectedComponentMk u = C := hu
        rw [← hu'] at hC0 ⊢
        have heq : (univ.filter (fun D : G2.ConnectedComponent =>
            φ D = G1.connectedComponentMk u)) = {G2.connectedComponentMk u} := by
          ext D; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          obtain ⟨z, hz⟩ := D.exists_rep
          have hz' : G2.connectedComponentMk z = D := hz
          rw [← hz', hφ_mk]
          constructor
          · intro hzu
            obtain ⟨p⟩ := ConnectedComponent.eq.mp hzu
            have havoid : ∀ e' ∈ p.edges, e' ∉ ({s(x, y)} : Set (Sym2 V)) := by
              intro e' he' hEq
              rw [Set.mem_singleton_iff] at hEq
              have hx_mem : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (hEq ▸ he')
              have hux : G1.Reachable u x :=
                (ConnectedComponent.eq.mp hzu).symm.trans ⟨p.takeUntil x hx_mem⟩
              exact hC0 (ConnectedComponent.eq.mpr hux)
            exact ConnectedComponent.eq.mpr ⟨hG2_eq ▸ p.toDeleteEdges {s(x, y)} havoid⟩
          · intro hEq; rw [← hφ_mk z, hEq, hφ_mk]
        rw [heq, card_singleton]
    have hsum : Fintype.card G2.ConnectedComponent =
        ∑ C : G1.ConnectedComponent,
          (univ.filter (fun D : G2.ConnectedComponent => φ D = C)).card := by
      rw [← card_univ, ← card_biUnion]
      · congr 1; ext D; simp
      · intro C1 _ C2 _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro D h1 h2
        rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hsum, sum_congr rfl (fun C _ => hfib C)]
    have hsplit : ∑ C : G1.ConnectedComponent, (if C = C0 then 2 else 1) =
        Fintype.card G1.ConnectedComponent + 1 := by
      have h1 : ∀ C : G1.ConnectedComponent, (if C = C0 then 2 else 1) =
          1 + (if C = C0 then 1 else 0) := fun C => by split_ifs <;> omega
      simp_rw [h1, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
        sum_ite_eq', mem_univ, ite_true]
    rw [hsplit, ih hLsub, card_insert_of_notMem he_not]

-- Incident edges of `L` meeting a connected component `C` of `T \ L`
private noncomputable def incEdges {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (L : Finset (Sym2 V))
    (C : (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent) : Finset (Sym2 V) :=
  L.filter (fun e => ∃ u : V, (T.deleteEdges (L : Set (Sym2 V))).connectedComponentMk u = C ∧ u ∈ e)

-- Walk-parity lemma: crossing `incEdges T L C` flips membership in `C`!
private lemma walk_parity_incEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : Finset (Sym2 V)} (hL : L ⊆ T.edgeFinset)
    (C : (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent) :
    ∀ {a b : V} (w : T.Walk a b),
      (w.edges.filter (fun e => decide (e ∈ incEdges T L C))).length % 2 = 1 ↔
        (((T.deleteEdges (L : Set (Sym2 V))).connectedComponentMk a = C) ↔
          ¬ ((T.deleteEdges (L : Set (Sym2 V))).connectedComponentMk b = C)) := by
  let G' := T.deleteEdges (L : Set (Sym2 V))
  intro a b w
  induction w with
  | nil => simp
  | @cons a c b hac w ih =>
    simp only [Walk.edges_cons, List.filter_cons]
    by_cases hmem : s(a, c) ∈ incEdges T L C
    · have hdec : decide (s(a, c) ∈ incEdges T L C) = true := decide_eq_true hmem
      rw [hdec]; simp only [ite_true, List.length_cons]
      have heL : s(a, c) ∈ L := (mem_filter.mp hmem).1
      -- Since s(a, c) is a bridge in T and in L, mk a ≠ mk c in G'!
      have hne : G'.connectedComponentMk a ≠ G'.connectedComponentMk c := by
        intro heq
        have hr : G'.Reachable a c := ConnectedComponent.eq.mp heq
        have hbr : T.IsBridge s(a, c) :=
          isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (mem_edgeFinset.mp (hL heL))
        rw [isBridge_iff] at hbr
        have hle : G' ≤ T.deleteEdges {s(a, c)} := by
          intro u v huv
          rw [deleteEdges_adj] at huv ⊢
          exact ⟨huv.1, fun h => huv.2 (by rw [Set.mem_singleton_iff.mp h]; exact mem_coe.mpr heL)⟩
        exact hbr (hr.mono hle)
      -- One of a, c lies in C (from mem_filter)
      obtain ⟨u, huC, hu_in⟩ := (mem_filter.mp hmem).2
      have hxor : (G'.connectedComponentMk a = C) ↔ ¬ (G'.connectedComponentMk c = C) := by
        rcases Sym2.mem_iff.mp hu_in with rfl | rfl
        · constructor
          · intro _ hc; exact hne (huC.trans hc.symm)
          · intro _; exact huC
        · constructor
          · intro ha; exact absurd (ha.trans huC.symm) hne
          · intro hnc; exact absurd huC hnc
      have hpar : ((w.edges.filter (fun e => decide (e ∈ incEdges T L C))).length + 1) % 2 = 1 ↔
          ¬ ((w.edges.filter (fun e => decide (e ∈ incEdges T L C))).length % 2 = 1) := by omega
      rw [hpar, ih]
      tauto
    · have hdec : decide (s(a, c) ∈ incEdges T L C) = false := decide_eq_false hmem
      rw [hdec]; simp only [Bool.false_eq_true, ite_false]
      have hsame : (G'.connectedComponentMk a = C) ↔ (G'.connectedComponentMk c = C) := by
        by_cases heL : s(a, c) ∈ L
        · have hna : G'.connectedComponentMk a ≠ C := fun ha =>
            hmem (mem_filter.mpr ⟨heL, a, ha, Sym2.mem_mk_left a c⟩)
          have hnc : G'.connectedComponentMk c ≠ C := fun hc =>
            hmem (mem_filter.mpr ⟨heL, c, hc, Sym2.mem_mk_right a c⟩)
          simp [hna, hnc]
        · have hadj' : G'.Adj a c := deleteEdges_adj.mpr ⟨hac, fun h => heL (mem_coe.mp h)⟩
          have heq : G'.connectedComponentMk a = G'.connectedComponentMk c :=
            ConnectedComponent.eq.mpr hadj'.reachable
          rw [heq]
      rw [ih, hsame]

private lemma usesTree_parity_incEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : Finset (Sym2 V)} (hL : L ⊆ T.edgeFinset)
    (C : (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent) (s t : V) :
    ((incEdges T L C).filter (fun e => UsesTree T e s t)).card % 2 = 1 ↔
      (((T.deleteEdges (L : Set (Sym2 V))).connectedComponentMk s = C) ↔
        ¬ ((T.deleteEdges (L : Set (Sym2 V))).connectedComponentMk t = C)) := by
  have hnodup : (uniquePath hT s t).edges.Nodup := (uniquePath_isPath hT s t).edges_nodup
  have hfnodup : ((uniquePath hT s t).edges.filter
      (fun e => decide (e ∈ incEdges T L C))).Nodup := hnodup.filter _
  have hcard : ((incEdges T L C).filter (fun e => UsesTree T e s t)).card =
      ((uniquePath hT s t).edges.filter (fun e => decide (e ∈ incEdges T L C))).length := by
    rw [← List.toFinset_card_of_nodup hfnodup]
    congr 1; ext e
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      usesTree_iff_mem_edges_uniquePath hT]
    tauto
  rw [hcard]
  exact walk_parity_incEdges hT hL C (uniquePath hT s t)

private lemma sum_card_incEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : Finset (Sym2 V)} (hL : L ⊆ T.edgeFinset) :
    ∑ C : (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent, (incEdges T L C).card =
      2 * L.card := by
  set G' := T.deleteEdges (L : Set (Sym2 V))
  have hcomm : ∑ C : G'.ConnectedComponent, (incEdges T L C).card =
      ∑ e ∈ L, (univ.filter (fun C : G'.ConnectedComponent =>
        ∃ u : V, G'.connectedComponentMk u = C ∧ u ∈ e)).card := by
    simp only [incEdges, card_filter]
    rw [sum_comm]
  rw [hcomm]
  have heach : ∀ e ∈ L, (univ.filter (fun C : G'.ConnectedComponent =>
      ∃ u : V, G'.connectedComponentMk u = C ∧ u ∈ e)).card = 2 := by
    intro e heL
    obtain ⟨x, y⟩ := e
    have heT : s(x, y) ∈ T.edgeSet := mem_edgeFinset.mp (hL heL)
    have hne : G'.connectedComponentMk x ≠ G'.connectedComponentMk y := by
      intro heq
      have hr : G'.Reachable x y := ConnectedComponent.eq.mp heq
      have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic heT
      rw [isBridge_iff] at hbr
      have hle : G' ≤ T.deleteEdges {s(x, y)} := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        exact ⟨huv.1, fun h => huv.2 (by rw [Set.mem_singleton_iff.mp h]; exact mem_coe.mpr heL)⟩
      exact hbr (hr.mono hle)
    have hset : (univ.filter (fun C : G'.ConnectedComponent =>
        ∃ u : V, G'.connectedComponentMk u = C ∧ u ∈ s(x, y))) =
        {G'.connectedComponentMk x, G'.connectedComponentMk y} := by
      ext C; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨u, rfl, hu⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨x, rfl, Sym2.mem_mk_left x y⟩
        · exact ⟨y, rfl, Sym2.mem_mk_right x y⟩
    rw [hset, card_pair hne]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]

private lemma card_incEdges_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : Finset (Sym2 V)} (hL : L ⊆ T.edgeFinset)
    (hLne : L.Nonempty) (C : (T.deleteEdges (L : Set (Sym2 V))).ConnectedComponent) :
    1 ≤ (incEdges T L C).card := by
  let G' := T.deleteEdges (L : Set (Sym2 V))
  have hcard2 : 2 ≤ Fintype.card G'.ConnectedComponent := by
    rw [card_components_deleteEdges hT L hL]
    have := hLne.card_pos; omega
  have hex : ∃ D : G'.ConnectedComponent, D ≠ C := by
    by_contra hall; push Not at hall
    have hsub : Subsingleton G'.ConnectedComponent :=
      ⟨fun a b => (hall a).trans (hall b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨D, hDC⟩ := hex
  obtain ⟨u, rfl⟩ := C.exists_rep
  obtain ⟨v, rfl⟩ := D.exists_rep
  have hpar := usesTree_parity_incEdges hT hL (G'.connectedComponentMk u) u v
  have hrhs : (G'.connectedComponentMk u = G'.connectedComponentMk u) ↔
      ¬ (G'.connectedComponentMk v = G'.connectedComponentMk u) := by
    simp only [true_iff]; exact hDC
  have hodd := hpar.mpr hrhs
  have hpos : 1 ≤ ((incEdges T L (G'.connectedComponentMk u)).filter
      (fun e => UsesTree T e u v)).card := by omega
  exact le_trans hpos (card_le_card (filter_subset _ _))

/-! ### Part 2: Iterative LP Rounding with `+2` Violation (KPP; Theorem 2.1 in Harb's paper) -/

private lemma exists_finset_basis {α β : Type*} [DecidableEq α] [Fintype β]
    (T : Finset α) (v : α → (β → ℝ)) :
    ∃ L ⊆ T, LinearIndependent ℝ (fun e : L => v e.1) ∧
      Submodule.span ℝ (Set.range (fun e : L => v e.1)) =
        Submodule.span ℝ (v '' (T : Set α)) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.refl _, linearIndependent_empty_type, ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨L, hLs, hli, hspan⟩ := ih
    by_cases hmem : v a ∈ Submodule.span ℝ (v '' (s : Set α))
    · refine ⟨L, subset_trans hLs (subset_insert a s), hli, ?_⟩
      rw [hspan, coe_insert, Set.image_insert_eq]
      exact (Submodule.span_insert_eq_span hmem).symm
    · have haL : a ∉ L := fun h => ha (hLs h)
      have hnot_span : v a ∉ Submodule.span ℝ (Set.range (fun e : L => v e.1)) := by
        rwa [hspan]
      refine ⟨insert a L, insert_subset_insert a hLs, ?_, ?_⟩
      · -- Linear independence on `insert a L`
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ e : ↑(insert a L), g e • v e.1 =
            g ⟨a, mem_insert_self a L⟩ • v a +
            ∑ e : L, g ⟨e.1, mem_insert_of_mem e.2⟩ • v e.1 := by
          let g' : α → ℝ := fun x => if h : x ∈ insert a L then g ⟨x, h⟩ else 0
          have h1 : (∑ e : ↑(insert a L), g e • v e.1) = ∑ x ∈ insert a L, g' x • v x := by
            rw [← Finset.sum_coe_sort (insert a L) (fun x => g' x • v x)]
            refine sum_congr rfl fun e _ => ?_; dsimp [g']; simp [e.2]
          have h2 : (∑ e : L, g ⟨e.1, mem_insert_of_mem e.2⟩ • v e.1) = ∑ x ∈ L, g' x • v x := by
            rw [← Finset.sum_coe_sort L (fun x => g' x • v x)]
            refine sum_congr rfl fun e _ => ?_
            dsimp [g']; simp [mem_insert_of_mem e.2]
          have h3 : g' a = g ⟨a, mem_insert_self a L⟩ := by
            dsimp [g']; simp
          rw [h1, sum_insert haL, h3, h2]
        rw [hsplit] at hg
        have hga0 : g ⟨a, mem_insert_self a L⟩ = 0 := by
          by_contra hne
          have hmem' : v a ∈ Submodule.span ℝ (Set.range (fun e : L => v e.1)) := by
            have hlin : v a = (g ⟨a, mem_insert_self a L⟩)⁻¹ •
                (-∑ e : L, g ⟨e.1, mem_insert_of_mem e.2⟩ • v e.1) := by
              have hneg : g ⟨a, mem_insert_self a L⟩ • v a =
                  -∑ e : L, g ⟨e.1, mem_insert_of_mem e.2⟩ • v e.1 := eq_neg_of_add_eq_zero_left hg
              rw [← hneg, inv_smul_smul₀ hne]
            rw [hlin]
            refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
            intro e _
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
          exact hnot_span hmem'
        rw [hga0, zero_smul, zero_add] at hg
        have hrest := Fintype.linearIndependent_iff.mp hli
          (fun e : L => g ⟨e.1, mem_insert_of_mem e.2⟩) hg
        intro ⟨e, he⟩
        rcases mem_insert.mp he with rfl | heL
        · exact hga0
        · exact hrest ⟨e, heL⟩
      · have hset : Set.range (fun e : ↑(insert a L) => v e.1) =
            insert (v a) (Set.range (fun e : L => v e.1)) := by
          ext w
          simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists, mem_insert]
          constructor
          · rintro ⟨e, rfl | heL, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨e, heL, rfl⟩
          · rintro (rfl | ⟨e, heL, rfl⟩)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨e, Or.inr heL, rfl⟩
        rw [hset, Submodule.span_insert, hspan, ← Submodule.span_insert, coe_insert,
          Set.image_insert_eq]

private lemma kpp_no_full_rank_fractional {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (c : Sym2 V → ℕ)
    (src dst : Fin m → V) {F : Finset (Fin m)} (hFne : F.Nonempty)
    {L : Finset (Sym2 V)} (hLsub : L ⊆ T.edgeFinset) (hLF : L.card = F.card)
    {y : Fin m → ℝ} (hy_open : ∀ f ∈ F, 0 < y f ∧ y f < 1)
    (hload : ∀ e ∈ L, c e + 3 ≤ (F.filter (fun f => UsesTree T e (src f) (dst f))).card)
    (htight : ∀ e ∈ L, (∑ f ∈ F.filter (fun f => UsesTree T e (src f) (dst f)), y f) = (c e : ℝ))
    (hli : LinearIndependent ℝ (fun e : L =>
      fun f : F => if UsesTree T e.1 (src f.1) (dst f.1) then (1 : ℝ) else 0)) :
    False := by
  set G' := T.deleteEdges (L : Set (Sym2 V))
  have hLne : L.Nonempty := card_pos.mp (hLF ▸ hFne.card_pos)
  -- Every e ∈ L has c e ≥ 1, so |F_e| ≥ 4!
  have hFe4 : ∀ e ∈ L, 4 ≤ (F.filter (fun f => UsesTree T e (src f) (dst f))).card := by
    intro e heL
    have h3 := hload e heL
    have hne : (F.filter (fun f => UsesTree T e (src f) (dst f))).Nonempty :=
      card_pos.mp (by omega)
    have hpos : (0 : ℝ) < ∑ f ∈ F.filter (fun f => UsesTree T e (src f) (dst f)), y f :=
      sum_pos (fun f hf => (hy_open f (mem_filter.mp hf).1).1) hne
    rw [htight e heL] at hpos
    have hc1 : 1 ≤ c e := by exact_mod_cast hpos
    omega
  -- Define endpoints inside component C: pairs (f, side) with endpoint in C
  let endCount (C : G'.ConnectedComponent) : ℕ :=
    (F.filter (fun f => G'.connectedComponentMk (src f) = C)).card +
    (F.filter (fun f => G'.connectedComponentMk (dst f) = C)).card
  have hsum_end : ∑ C : G'.ConnectedComponent, endCount C = 2 * F.card := by
    simp only [endCount, sum_add_distrib]
    have hpart : ∀ g : Fin m → V,
        ∑ C : G'.ConnectedComponent, (F.filter (fun f => G'.connectedComponentMk (g f) = C)).card =
          F.card := by
      intro g
      rw [← card_biUnion]
      · congr 1; ext f; simp
      · intro C1 _ C2 _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro f h1 h2
        rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hpart src, hpart dst]; omega
  -- Degree-1 components have ≥ 4 endpoints
  have hdeg1 : ∀ C : G'.ConnectedComponent, (incEdges T L C).card = 1 → 4 ≤ endCount C := by
    intro C hC1
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hC1
    have heL : e ∈ L := (mem_filter.mp (he_eq ▸ mem_singleton_self e)).1
    let Fe := F.filter (fun f => UsesTree T e (src f) (dst f))
    have hsub : Fe ⊆ (F.filter (fun f => G'.connectedComponentMk (src f) = C)) ∪
        (F.filter (fun f => G'.connectedComponentMk (dst f) = C)) := by
      intro f hf
      rw [mem_filter] at hf
      have hpar := usesTree_parity_incEdges hT hLsub C (src f) (dst f)
      have hflt : ((incEdges T L C).filter (fun e' => UsesTree T e' (src f) (dst f))).card = 1 := by
        rw [he_eq, filter_singleton]; simp only [hf.2, ↓reduceIte, card_singleton]
      have hxor := hpar.mp (by omega)
      simp only [mem_union, mem_filter]
      by_cases hs : G'.connectedComponentMk (src f) = C
      · exact Or.inl ⟨hf.1, hs⟩
      · exact Or.inr ⟨hf.1, by tauto⟩
    have hle := le_trans (card_le_card hsub) (card_union_le _ _)
    have h4 : 4 ≤ Fe.card := hFe4 e heL
    dsimp [endCount]; omega
  -- Degree-2 components have ≥ 2 endpoints
  have hdeg2 : ∀ C : G'.ConnectedComponent, (incEdges T L C).card = 2 → 2 ≤ endCount C := by
    intro C hC2
    obtain ⟨e1, e2, he12, hpair⟩ := card_eq_two.mp hC2
    have he1L : e1 ∈ L := (mem_filter.mp (hpair ▸ mem_insert_self e1 {e2})).1
    have he2L : e2 ∈ L :=
      (mem_filter.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self e2))).1
    let F1 := F.filter (fun f => UsesTree T e1 (src f) (dst f))
    let F2 := F.filter (fun f => UsesTree T e2 (src f) (dst f))
    let Sdiff := (F1 \ F2) ∪ (F2 \ F1)
    have hne_sets : F1 ≠ F2 := by
      intro heq
      have hvec : (fun f : F => if UsesTree T e1 (src f.1) (dst f.1) then (1 : ℝ) else 0) =
          (fun f : F => if UsesTree T e2 (src f.1) (dst f.1) then (1 : ℝ) else 0) := by
        funext ⟨f, hf⟩
        have hiff : UsesTree T e1 (src f) (dst f) ↔ UsesTree T e2 (src f) (dst f) := by
          have := Finset.ext_iff.mp heq f
          simpa [F1, F2, hf] using this
        simp [hiff]
      have hinj := hli.injective (a₁ := ⟨e1, he1L⟩) (a₂ := ⟨e2, he2L⟩) hvec
      exact he12 (congrArg Subtype.val hinj)
    have hSdiff_pos : 1 ≤ Sdiff.card := by
      apply card_pos.mpr
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hne_sets
      ext f
      have h1 : f ∉ F1 \ F2 := fun h => by
        have : f ∈ Sdiff := mem_union_left _ h
        rw [hemp] at this; exact notMem_empty f this
      have h2 : f ∉ F2 \ F1 := fun h => by
        have : f ∈ Sdiff := mem_union_right _ h
        rw [hemp] at this; exact notMem_empty f this
      simp only [mem_sdiff] at h1 h2; tauto
    have hSdiff_ne1 : Sdiff.card ≠ 1 := by
      intro h1
      obtain ⟨f0, hf0_eq⟩ := card_eq_one.mp h1
      -- Difference of sums over F1 and F2 equals ± y f0 AND equals (c e1 : ℤ) - (c e2 : ℤ)
      have hdiff_eq : (∑ f ∈ F1 \ F2, y f) - (∑ f ∈ F2 \ F1, y f) = (c e1 : ℝ) - (c e2 : ℝ) := by
        have h1s : (∑ f ∈ F1 \ F2, y f) + (∑ f ∈ F1 ∩ F2, y f) = ∑ f ∈ F1, y f := by
          rw [← sum_union (Finset.disjoint_sdiff_inter F1 F2), sdiff_union_inter]
        have h2s : (∑ f ∈ F2 \ F1, y f) + (∑ f ∈ F1 ∩ F2, y f) = ∑ f ∈ F2, y f := by
          rw [inter_comm F1 F2, ← sum_union (Finset.disjoint_sdiff_inter F2 F1), sdiff_union_inter]
        have ht1 := htight e1 he1L
        have ht2 := htight e2 he2L
        linarith
      have hdisj : Disjoint (F1 \ F2) (F2 \ F1) := disjoint_sdiff_sdiff
      have hcard_add : (F1 \ F2).card + (F2 \ F1).card = 1 := by
        rw [← card_union_of_disjoint hdisj]; exact h1
      have hcases : (F1 \ F2 = {f0} ∧ F2 \ F1 = ∅) ∨ (F1 \ F2 = ∅ ∧ F2 \ F1 = {f0}) := by
        have hf0_in : f0 ∈ Sdiff := hf0_eq ▸ mem_singleton_self f0
        rcases mem_union.mp hf0_in with hl | hr
        · left
          have hcardL : (F1 \ F2).card = 1 := by
            have : 1 ≤ (F1 \ F2).card := card_pos.mpr ⟨f0, hl⟩; omega
          have hcardR : (F2 \ F1).card = 0 := by omega
          refine ⟨?_, card_eq_zero.mp hcardR⟩
          have hsubL : F1 \ F2 ⊆ {f0} := by
            intro x hx; rw [← hf0_eq]; exact mem_union_left _ hx
          exact eq_of_subset_of_card_le hsubL (by simp [hcardL])
        · right
          have hcardR : (F2 \ F1).card = 1 := by
            have : 1 ≤ (F2 \ F1).card := card_pos.mpr ⟨f0, hr⟩; omega
          have hcardL : (F1 \ F2).card = 0 := by omega
          refine ⟨card_eq_zero.mp hcardL, ?_⟩
          have hsubR : F2 \ F1 ⊆ {f0} := by
            intro x hx; rw [← hf0_eq]; exact mem_union_right _ hx
          exact eq_of_subset_of_card_le hsubR (by simp [hcardR])
      have hf0F : f0 ∈ F := by
        have hf0_in : f0 ∈ Sdiff := hf0_eq ▸ mem_singleton_self f0
        rcases mem_union.mp hf0_in with hl | hr
        · exact (mem_filter.mp (mem_sdiff.mp hl).1).1
        · exact (mem_filter.mp (mem_sdiff.mp hr).1).1
      have hy0 := hy_open f0 hf0F
      rcases hcases with ⟨hL1, hR0⟩ | ⟨hL0, hR1⟩
      · rw [hL1, hR0, sum_singleton, sum_empty, sub_zero] at hdiff_eq
        have hlt : ((c e2 : ℕ) : ℝ) < ((c e1 : ℕ) : ℝ) := by linarith
        have hltN : c e2 < c e1 := Nat.cast_lt.mp hlt
        have hge : ((c e2 : ℕ) : ℝ) + 1 ≤ ((c e1 : ℕ) : ℝ) := by exact_mod_cast hltN
        linarith
      · rw [hL0, hR1, sum_empty, sum_singleton, zero_sub] at hdiff_eq
        have hlt : ((c e1 : ℕ) : ℝ) < ((c e2 : ℕ) : ℝ) := by linarith
        have hltN : c e1 < c e2 := Nat.cast_lt.mp hlt
        have hge : ((c e1 : ℕ) : ℝ) + 1 ≤ ((c e2 : ℕ) : ℝ) := by exact_mod_cast hltN
        linarith
    have hSdiff2 : 2 ≤ Sdiff.card := by omega
    -- Every f ∈ Sdiff has an endpoint in C by walk parity!
    have hsub : Sdiff ⊆ (F.filter (fun f => G'.connectedComponentMk (src f) = C)) ∪
        (F.filter (fun f => G'.connectedComponentMk (dst f) = C)) := by
      intro f hf
      have hpar := usesTree_parity_incEdges hT hLsub C (src f) (dst f)
      have hfF : f ∈ F := by
        rcases mem_union.mp hf with hl | hr
        · exact (mem_filter.mp (mem_sdiff.mp hl).1).1
        · exact (mem_filter.mp (mem_sdiff.mp hr).1).1
      have hflt : ((incEdges T L C).filter (fun e' => UsesTree T e' (src f) (dst f))).card = 1 := by
        rw [hpair]
        rcases mem_union.mp hf with hl | hr
        · rw [mem_sdiff, mem_filter, mem_filter] at hl
          have h1 : UsesTree T e1 (src f) (dst f) := hl.1.2
          have h2 : ¬ UsesTree T e2 (src f) (dst f) := fun h => hl.2 ⟨hfF, h⟩
          have hset : ({e1, e2} : Finset (Sym2 V)).filter
              (fun e' => UsesTree T e' (src f) (dst f)) = {e1} := by
            ext e'; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hu⟩ => h.resolve_right (fun h' => h2 (h' ▸ hu)),
              fun h => ⟨Or.inl h, h ▸ h1⟩⟩
          rw [hset, card_singleton]
        · rw [mem_sdiff, mem_filter, mem_filter] at hr
          have h2 : UsesTree T e2 (src f) (dst f) := hr.1.2
          have h1 : ¬ UsesTree T e1 (src f) (dst f) := fun h => hr.2 ⟨hfF, h⟩
          have hset : ({e1, e2} : Finset (Sym2 V)).filter
              (fun e' => UsesTree T e' (src f) (dst f)) = {e2} := by
            ext e'; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hu⟩ => h.resolve_left (fun h' => h1 (h' ▸ hu)),
              fun h => ⟨Or.inr h, h ▸ h2⟩⟩
          rw [hset, card_singleton]
      have hxor := hpar.mp (by omega)
      simp only [mem_union, mem_filter]
      by_cases hs : G'.connectedComponentMk (src f) = C
      · exact Or.inl ⟨hfF, hs⟩
      · exact Or.inr ⟨hfF, by tauto⟩
    have hle := le_trans (card_le_card hsub) (card_union_le _ _)
    dsimp [endCount]; omega
  -- Tree handshaking contradiction: 4|V1| + 2|V2| ≥ 2|L| + 6 > 2|L| = 2|F|!
  let V1 := (univ : Finset G'.ConnectedComponent).filter (fun C => (incEdges T L C).card = 1)
  let V2 := (univ : Finset G'.ConnectedComponent).filter (fun C => (incEdges T L C).card = 2)
  let V3 := (univ : Finset G'.ConnectedComponent).filter (fun C => 3 ≤ (incEdges T L C).card)
  have hVtot : V1.card + V2.card + V3.card = L.card + 1 := by
    have hdisj12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]; intro C h1 h2; simp only [V1, V2, mem_filter] at h1 h2; omega
    have hdisj123 : Disjoint (V1 ∪ V2) V3 := by
      rw [Finset.disjoint_left]; intro C h1 h2
      simp only [V1, V2, V3, mem_union, mem_filter] at h1 h2; omega
    have hunion : V1 ∪ V2 ∪ V3 = univ := by
      ext C; simp only [V1, V2, V3, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := card_incEdges_pos hT hLsub hLne C; omega
    rw [← card_union_of_disjoint hdisj12, ← card_union_of_disjoint hdisj123, hunion, card_univ,
      card_components_deleteEdges hT L hLsub]
  have hdeg_lb : V1.card + 2 * V2.card + 3 * V3.card ≤ 2 * L.card := by
    rw [← sum_card_incEdges hT hLsub]
    have hdisj12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]; intro C h1 h2; simp only [V1, V2, mem_filter] at h1 h2; omega
    have hdisj123 : Disjoint (V1 ∪ V2) V3 := by
      rw [Finset.disjoint_left]; intro C h1 h2
      simp only [V1, V2, V3, mem_union, mem_filter] at h1 h2; omega
    have hunion : V1 ∪ V2 ∪ V3 = univ := by
      ext C; simp only [V1, V2, V3, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := card_incEdges_pos hT hLsub hLne C; omega
    rw [← hunion, sum_union hdisj123, sum_union hdisj12]
    have s1 : V1.card ≤ ∑ C ∈ V1, (incEdges T L C).card := by
      calc V1.card = ∑ _C ∈ V1, 1 := by simp
        _ ≤ ∑ C ∈ V1, (incEdges T L C).card := sum_le_sum fun C hC => by
            have := (mem_filter.mp hC).2; omega
    have s2 : 2 * V2.card ≤ ∑ C ∈ V2, (incEdges T L C).card := by
      calc 2 * V2.card = ∑ _C ∈ V2, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ V2, (incEdges T L C).card := sum_le_sum fun C hC => by
            have := (mem_filter.mp hC).2; omega
    have s3 : 3 * V3.card ≤ ∑ C ∈ V3, (incEdges T L C).card := by
      calc 3 * V3.card = ∑ _C ∈ V3, 3 := by simp [mul_comm]
        _ ≤ ∑ C ∈ V3, (incEdges T L C).card := sum_le_sum fun C hC => (mem_filter.mp hC).2
    omega
  have hend_lb : 4 * V1.card + 2 * V2.card ≤ 2 * F.card := by
    rw [← hsum_end]
    have hdisj12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]; intro C h1 h2; simp only [V1, V2, mem_filter] at h1 h2; omega
    have hsub : V1 ∪ V2 ⊆ univ := subset_univ _
    have h1 := sum_le_sum_of_subset hsub (f := endCount)
    rw [sum_union hdisj12] at h1
    have s1 : 4 * V1.card ≤ ∑ C ∈ V1, endCount C := by
      calc 4 * V1.card = ∑ _C ∈ V1, 4 := by simp [mul_comm]
        _ ≤ ∑ C ∈ V1, endCount C := sum_le_sum fun C hC => hdeg1 C (mem_filter.mp hC).2
    have s2 : 2 * V2.card ≤ ∑ C ∈ V2, endCount C := by
      calc 2 * V2.card = ∑ _C ∈ V2, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ V2, endCount C := sum_le_sum fun C hC => hdeg2 C (mem_filter.mp hC).2
    omega
  omega

-- Pure linear-algebra step: any fractional LP solution on heavy edges moves to an integral coord.
private lemma kpp_exists_integral {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (c : Sym2 V → ℕ)
    (src dst : Fin m → V) (w : Fin m → ℝ)
    {F : Finset (Fin m)} (hFne : F.Nonempty)
    {E : Finset (Sym2 V)} (hEsub : E ⊆ T.edgeFinset)
    (hload : ∀ e ∈ E, c e + 3 ≤ (F.filter (fun f => UsesTree T e (src f) (dst f))).card) :
    ∀ k : ℕ, ∀ x : Fin m → ℝ,
      (∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) →
      (∀ e ∈ E, (∑ f ∈ F.filter (fun f => UsesTree T e (src f) (dst f)), x f) ≤ (c e : ℝ)) →
      let Ty := E.filter (fun e =>
        (∑ f ∈ F.filter (fun f => UsesTree T e (src f) (dst f)), x f) = (c e : ℝ))
      let χ : Sym2 V → (F → ℝ) := fun e f => if UsesTree T e (src f.1) (dst f.1) then 1 else 0
      F.card - Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V)))) ≤ k →
      ∃ y : Fin m → ℝ,
        (∀ f ∈ F, 0 ≤ y f ∧ y f ≤ 1) ∧
        (∀ e ∈ E, (∑ f ∈ F.filter (fun f => UsesTree T e (src f) (dst f)), y f) ≤ (c e : ℝ)) ∧
        (∑ f ∈ F, w f * x f) ≤ (∑ f ∈ F, w f * y f) ∧
        ∃ f ∈ F, y f = 0 ∨ y f = 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx01 hcap Ty χ hrank
    by_cases hint : ∃ f ∈ F, x f = 0 ∨ x f = 1
    · exact ⟨x, hx01, hcap, le_rfl, hint⟩
    · exfalso
      push Not at hint
      have hopen : ∀ f ∈ F, 0 < x f ∧ x f < 1 := fun f hf =>
        ⟨lt_of_le_of_ne (hx01 f hf).1 (Ne.symm (hint f hf).1),
         lt_of_le_of_ne (hx01 f hf).2 (hint f hf).2⟩
      obtain ⟨L, hLT, hli, hspan⟩ := exists_finset_basis Ty χ
      have hrank_le : Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V)))) ≤ F.card := by
        have h1 := Submodule.finrank_le (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V))))
        simpa [Module.finrank_fintype_fun_eq_card] using h1
      have hrank_eq : Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V)))) = F.card := by
        omega
      have hLF : L.card = F.card := by
        have h1 := finrank_span_eq_card hli
        rw [hspan, hrank_eq] at h1
        simpa using h1.symm
      have hLsub : L ⊆ T.edgeFinset :=
        subset_trans hLT (subset_trans (filter_subset _ _) hEsub)
      exact kpp_no_full_rank_fractional hT c src dst hFne hLsub hLF hopen
        (fun e he => hload e (mem_filter.mp (hLT he)).1)
        (fun e he => (mem_filter.mp (hLT he)).2) hli
  | succ k ih =>
    intro x hx01 hcap Ty χ hrank
    by_cases hint : ∃ f ∈ F, x f = 0 ∨ x f = 1
    · exact ⟨x, hx01, hcap, le_rfl, hint⟩
    · push Not at hint
      have hopen : ∀ f ∈ F, 0 < x f ∧ x f < 1 := fun f hf =>
        ⟨lt_of_le_of_ne (hx01 f hf).1 (Ne.symm (hint f hf).1),
         lt_of_le_of_ne (hx01 f hf).2 (hint f hf).2⟩
      obtain ⟨L, hLT, hli, hspan⟩ := exists_finset_basis Ty χ
      have hcard_L : L.card =
          Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V)))) := by
        have h1 := finrank_span_eq_card hli
        rw [hspan] at h1; simpa using h1.symm
      by_cases hfull : L.card = F.card
      · exfalso
        have hLsub : L ⊆ T.edgeFinset :=
          subset_trans hLT (subset_trans (filter_subset _ _) hEsub)
        exact kpp_no_full_rank_fractional hT c src dst hFne hLsub hfull hopen
          (fun e he => hload e (mem_filter.mp (hLT he)).1)
          (fun e he => (mem_filter.mp (hLT he)).2) hli
      · have hLlt : L.card < F.card := by
          have h1 := Submodule.finrank_le (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V))))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← hcard_L] at h1
          omega
        -- Linear map A : (F → ℝ) →ₗ[ℝ] (L → ℝ) has nonzero kernel vector d!
        let A : (F → ℝ) →ₗ[ℝ] (L → ℝ) :=
          { toFun := fun d e => ∑ f : F, χ e.1 f * d f
            map_add' := fun d1 d2 => by
              funext e; simp only [Pi.add_apply, mul_add, sum_add_distrib]
            map_smul' := fun r d => by
              funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
              refine sum_congr rfl fun f _ => by ring }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker A
          have hrng : Module.finrank ℝ (LinearMap.range A) ≤ L.card := by
            have := Submodule.finrank_le (LinearMap.range A)
            simpa [Module.finrank_fintype_fun_eq_card] using this
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrk
          omega
        have hker_nt : Nontrivial (LinearMap.ker A) :=
          Module.nontrivial_of_finrank_pos hker_pos
        obtain ⟨⟨d0, hd0_ker⟩, hd0_ne⟩ := exists_ne (0 : LinearMap.ker A)
        have hd0_nz : d0 ≠ 0 := fun h => hd0_ne (Subtype.ext h)
        -- Pick sign so ∑ f : F, w f * d f ≥ 0
        have hd_exists : ∃ d : F → ℝ, d ≠ 0 ∧ 0 ≤ (∑ f : F, w f.1 * d f) ∧
            ∀ e : L, ∑ f : F, χ e.1 f * d f = 0 := by
          have hker0 : ∀ e : L, ∑ f : F, χ e.1 f * d0 f = 0 := fun e =>
            congrFun (LinearMap.mem_ker.mp hd0_ker) e
          by_cases h : 0 ≤ ∑ f : F, w f.1 * d0 f
          · exact ⟨d0, hd0_nz, h, hker0⟩
          · refine ⟨-d0, neg_ne_zero.mpr hd0_nz, ?_, ?_⟩
            · simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]; linarith
            · intro e; simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hker0 e, neg_zero]
        obtain ⟨d, hd_nz, hd_obj, hd_kerL⟩ := hd_exists
        have hd_span : ∀ v ∈ Submodule.span ℝ (Set.range (fun e : L => χ e.1)),
            ∑ f : F, v f * d f = 0 := by
          intro v hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨e, rfl⟩; exact hd_kerL e
          · simp
          · intro u1 u2 _ _ h1 h2
            simp only [Pi.add_apply, add_mul, sum_add_distrib, h1, h2, add_zero]
          · intro r u _ h1
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h1, mul_zero]
        have hd_tight : ∀ e ∈ Ty, ∑ f : F, χ e f * d f = 0 := by
          intro e he
          apply hd_span
          rw [hspan]
          exact Submodule.subset_span ⟨e, he, rfl⟩
        -- Collect all positive step-size limits in a finite set `steps`
        let S1 := (univ : Finset F).filter (fun f => 0 < d f)
        let S2 := (univ : Finset F).filter (fun f => d f < 0)
        let S3 := (E \ Ty).filter (fun e => 0 < ∑ f : F, χ e f * d f)
        let steps : Finset ℝ :=
          (S1.image (fun f => (1 - x f.1) / d f)) ∪
          (S2.image (fun f => (-x f.1) / d f)) ∪
          (S3.image (fun e =>
            ((c e : ℝ) - ∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) /
              (∑ f : F, χ e f * d f)))
        have hsteps_ne : steps.Nonempty := by
          have hex : ∃ f : F, d f ≠ 0 := by
            by_contra hall; push Not at hall
            exact hd_nz (funext hall)
          obtain ⟨f, hf⟩ := hex
          rcases lt_or_gt_of_ne hf with hlt | hgt
          · exact ⟨(-x f.1) / d f, mem_union_left _ (mem_union_right _
              (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩))⟩
          · exact ⟨(1 - x f.1) / d f, mem_union_left _ (mem_union_left _
              (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hgt⟩, rfl⟩))⟩
        let t := steps.min' hsteps_ne
        have ht_mem : t ∈ steps := min'_mem steps hsteps_ne
        have ht_le : ∀ s ∈ steps, t ≤ s := fun s hs => min'_le steps s hs
        have ht_pos : 0 < t := by
          rcases mem_union.mp ht_mem with h12 | h3
          · rcases mem_union.mp h12 with h1 | h2
            · obtain ⟨f, hf, hEq⟩ := mem_image.mp h1
              rw [mem_filter] at hf; rw [← hEq]
              exact div_pos (by linarith [(hopen f.1 f.2).2]) hf.2
            · obtain ⟨f, hf, hEq⟩ := mem_image.mp h2
              rw [mem_filter] at hf; rw [← hEq]
              exact div_pos_of_neg_of_neg (by linarith [(hopen f.1 f.2).1]) hf.2
          · obtain ⟨e, he, hEq⟩ := mem_image.mp h3
            rw [mem_filter, mem_sdiff] at he; rw [← hEq]
            have hlt : (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) < (c e : ℝ) :=
              lt_of_le_of_ne (hcap e he.1.1) (fun h => he.1.2 (mem_filter.mpr ⟨he.1.1, h⟩))
            exact div_pos (by linarith) he.2
        -- New feasible point y = x + t * d
        let y : Fin m → ℝ := fun f => if h : f ∈ F then x f + t * d ⟨f, h⟩ else x f
        have hy01 : ∀ f ∈ F, 0 ≤ y f ∧ y f ≤ 1 := by
          intro f hf
          dsimp [y]; simp only [hf, dite_true]
          constructor
          · by_cases hneg : d ⟨f, hf⟩ < 0
            · have hle := ht_le ((-x f) / d ⟨f, hf⟩) (mem_union_left _ (mem_union_right _
                (mem_image.mpr ⟨⟨f, hf⟩, mem_filter.mpr ⟨mem_univ _, hneg⟩, rfl⟩)))
              have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hneg)
              rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul; linarith
            · push Not at hneg; nlinarith [(hopen f hf).1]
          · by_cases hpos : 0 < d ⟨f, hf⟩
            · have hle := ht_le ((1 - x f) / d ⟨f, hf⟩) (mem_union_left _ (mem_union_left _
                (mem_image.mpr ⟨⟨f, hf⟩, mem_filter.mpr ⟨mem_univ _, hpos⟩, rfl⟩)))
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
              rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul; linarith
            · push Not at hpos; nlinarith [(hopen f hf).2]
        have hsum_y_eq : ∀ e : Sym2 V,
            (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), y f) =
            (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) +
              t * (∑ f : F, χ e f * d f) := by
          intro e
          have h1 : (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), y f) =
              ∑ f : F, χ e f * y f.1 := by
            rw [sum_filter, ← Finset.sum_coe_sort F]
            refine sum_congr rfl fun f _ => ?_
            dsimp [χ]; split_ifs <;> ring
          have h2 : (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) =
              ∑ f : F, χ e f * x f.1 := by
            rw [sum_filter, ← Finset.sum_coe_sort F]
            refine sum_congr rfl fun f _ => ?_
            dsimp [χ]; split_ifs <;> ring
          rw [h1, h2, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun f _ => ?_
          dsimp [y]; simp only [f.2, ite_true]; ring
        have hy_cap : ∀ e ∈ E,
            (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), y f) ≤ (c e : ℝ) := by
          intro e heE
          rw [hsum_y_eq e]
          by_cases heT : e ∈ Ty
          · rw [hd_tight e heT, mul_zero, add_zero]; exact hcap e heE
          · by_cases hpos : 0 < ∑ f : F, χ e f * d f
            · have hle := ht_le
                (((c e : ℝ) - ∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) /
                  (∑ f : F, χ e f * d f))
                (mem_union_right _ (mem_image.mpr
                  ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨heE, heT⟩, hpos⟩, rfl⟩))
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
              rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul; linarith
            · push Not at hpos; nlinarith [hcap e heE]
        have hy_obj : (∑ f ∈ F, w f * x f) ≤ (∑ f ∈ F, w f * y f) := by
          have h1 : (∑ f ∈ F, w f * y f) =
              (∑ f ∈ F, w f * x f) + t * (∑ f : F, w f.1 * d f) := by
            rw [← Finset.sum_coe_sort F (fun f => w f * y f),
              ← Finset.sum_coe_sort F (fun f => w f * x f), mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun f _ => ?_
            dsimp [y]; simp [f.2]; ring
          rw [h1]; nlinarith
        -- Check which constraint achieved the minimum `t`!
        rcases mem_union.mp ht_mem with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · obtain ⟨f, hf, hEq⟩ := mem_image.mp h1
            rw [mem_filter] at hf
            refine ⟨y, hy01, hy_cap, hy_obj, f.1, f.2, Or.inr ?_⟩
            dsimp [y]; simp only [f.2, ite_true]
            rw [← hEq, div_mul_cancel₀ _ (ne_of_gt hf.2)]; ring
          · obtain ⟨f, hf, hEq⟩ := mem_image.mp h2
            rw [mem_filter] at hf
            refine ⟨y, hy01, hy_cap, hy_obj, f.1, f.2, Or.inl ?_⟩
            dsimp [y]; simp only [f.2, ite_true]
            rw [← hEq, div_mul_cancel₀ _ (ne_of_lt hf.2)]; ring
        · obtain ⟨e0, he0, hEq⟩ := mem_image.mp h3
          rw [mem_filter, mem_sdiff] at he0
          -- e0 becomes a NEW tight edge whose χ e0 is NOT in span(Ty), strictly raising finrank!
          let Ty' := E.filter (fun e =>
            (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), y f) = (c e : ℝ))
          have hTy_sub : Ty ⊆ Ty' := by
            intro e he
            rw [mem_filter] at he ⊢
            refine ⟨he.1, ?_⟩
            rw [hsum_y_eq e, hd_tight e (mem_filter.mpr he), mul_zero, add_zero]; exact he.2
          have he0_in : e0 ∈ Ty' := by
            rw [mem_filter]
            refine ⟨he0.1.1, ?_⟩
            rw [hsum_y_eq e0, ← hEq, div_mul_cancel₀ _ (ne_of_gt he0.2)]; ring
          have hspan_lt : Submodule.span ℝ (χ '' (Ty : Set (Sym2 V))) <
              Submodule.span ℝ (χ '' (Ty' : Set (Sym2 V))) := by
            refine lt_of_le_of_ne
              (Submodule.span_mono (Set.image_mono (coe_subset.mpr hTy_sub))) ?_
            intro heq
            have hmem : χ e0 ∈ Submodule.span ℝ (Set.range (fun e : L => χ e.1)) := by
              rw [hspan, heq]; exact Submodule.subset_span ⟨e0, he0_in, rfl⟩
            have h0 := hd_span (χ e0) hmem
            linarith [he0.2]
          have hfin_lt : Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty : Set (Sym2 V)))) <
              Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty' : Set (Sym2 V)))) :=
            Submodule.finrank_lt_finrank_of_lt hspan_lt
          have hfin_le :
              Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty' : Set (Sym2 V)))) ≤ F.card := by
            have := Submodule.finrank_le (Submodule.span ℝ (χ '' (Ty' : Set (Sym2 V))))
            simpa [Module.finrank_fintype_fun_eq_card] using this
          have hrank' :
              F.card - Module.finrank ℝ (Submodule.span ℝ (χ '' (Ty' : Set (Sym2 V)))) ≤ k := by
            omega
          obtain ⟨z, hz01, hzcap, hzobj, hzint⟩ := ih y hy01 hy_cap hrank'
          exact ⟨z, hz01, hzcap, le_trans hy_obj hzobj, hzint⟩

-- KPP (Theorem 2.1 in Harb's paper): iterative LP rounding with `+2` additive violation.
private lemma kpp_rounding {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (src dst : Fin m → V) (w : Fin m → ℝ)
    (_hw : ∀ f, 0 ≤ w f) :
    ∀ N : ℕ, ∀ (F : Finset (Fin m)) (E : Finset (Sym2 V)) (c : Sym2 V → ℕ) (x : Fin m → ℝ),
      F.card + E.card ≤ N →
      E ⊆ T.edgeFinset →
      (∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) →
      (∀ e ∈ E, (∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f) ≤ (c e : ℝ)) →
      ∃ J ⊆ F,
        (∑ f ∈ F, w f * x f) ≤ (∑ f ∈ J, w f) ∧
        ∀ e ∈ E, (J.filter (fun g => UsesTree T e (src g) (dst g))).card ≤ c e + 2 := by
  intro N
  induction N with
  | zero =>
    intro F E c x hN _ _ _
    have hF0 : F = ∅ := card_eq_zero.mp (by omega)
    have hE0 : E = ∅ := card_eq_zero.mp (by omega)
    subst hF0; subst hE0
    exact ⟨∅, Subset.refl _, by simp, fun e he => absurd he (notMem_empty e)⟩
  | succ N ih =>
    intro F E c x hN hEsub hx01 hcap
    by_cases hF0 : F = ∅
    · subst hF0; exact ⟨∅, Subset.refl _, by simp, fun e _ => by simp⟩
    -- Step 1: drop any f ∈ F with x f = 0
    by_cases hex0 : ∃ f ∈ F, x f = 0
    · obtain ⟨f0, hf0F, hf0x⟩ := hex0
      have hsub : F.erase f0 ⊆ F := erase_subset f0 F
      have hcard : (F.erase f0).card + E.card ≤ N := by
        have hpos : 1 ≤ F.card := card_pos.mpr ⟨f0, hf0F⟩
        have := card_erase_of_mem hf0F; omega
      have hcap' : ∀ e ∈ E,
          (∑ f ∈ (F.erase f0).filter (fun g => UsesTree T e (src g) (dst g)), x f) ≤ (c e : ℝ) := by
        intro e he
        refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
          (fun f hf _ => (hx01 f (mem_filter.mp hf).1).1)) (hcap e he)
      obtain ⟨J, hJF', hJw, hJcap⟩ :=
        ih (F.erase f0) E c x hcard hEsub (fun f hf => hx01 f (hsub hf)) hcap'
      refine ⟨J, subset_trans hJF' hsub, ?_, hJcap⟩
      have hsum : ∑ f ∈ F, w f * x f = ∑ f ∈ F.erase f0, w f * x f := by
        rw [← add_sum_erase F (fun f => w f * x f) hf0F, hf0x, mul_zero, zero_add]
      linarith
    -- Step 2: fix any f ∈ F with x f = 1
    by_cases hex1 : ∃ f ∈ F, x f = 1
    · obtain ⟨f1, hf1F, hf1x⟩ := hex1
      have hsub : F.erase f1 ⊆ F := erase_subset f1 F
      have hcard : (F.erase f1).card + E.card ≤ N := by
        have hpos : 1 ≤ F.card := card_pos.mpr ⟨f1, hf1F⟩
        have := card_erase_of_mem hf1F; omega
      let c' : Sym2 V → ℕ := fun e => if UsesTree T e (src f1) (dst f1) then c e - 1 else c e
      have hc1 : ∀ e ∈ E, UsesTree T e (src f1) (dst f1) → 1 ≤ c e := by
        intro e he hu
        have h1 : x f1 ≤ ∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), x f :=
          single_le_sum (fun f hf => (hx01 f (mem_filter.mp hf).1).1) (mem_filter.mpr ⟨hf1F, hu⟩)
        have hle : (1 : ℝ) ≤ (c e : ℝ) := by linarith [hcap e he]
        exact_mod_cast hle
      have hcap' : ∀ e ∈ E,
          (∑ f ∈ (F.erase f1).filter (fun g => UsesTree T e (src g) (dst g)), x f) ≤
            (c' e : ℝ) := by
        intro e he
        dsimp [c']
        split_ifs with hu
        · have hflt : F.filter (fun g => UsesTree T e (src g) (dst g)) =
              insert f1 ((F.erase f1).filter (fun g => UsesTree T e (src g) (dst g))) := by
            ext g; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨hgF, hgu⟩
              by_cases hgf : g = f1
              · exact Or.inl hgf
              · exact Or.inr ⟨⟨hgf, hgF⟩, hgu⟩
            · rintro (rfl | ⟨⟨_, hgF⟩, hgu⟩)
              · exact ⟨hf1F, hu⟩
              · exact ⟨hgF, hgu⟩
          have hnot : f1 ∉ (F.erase f1).filter (fun g => UsesTree T e (src g) (dst g)) := by
            simp
          have hsum := hcap e he
          rw [hflt, sum_insert hnot, hf1x] at hsum
          rw [Nat.cast_sub (hc1 e he hu), Nat.cast_one]; linarith
        · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
            (fun f hf _ => (hx01 f (mem_filter.mp hf).1).1)) (hcap e he)
      obtain ⟨J', hJ'F, hJ'w, hJ'cap⟩ :=
        ih (F.erase f1) E c' x hcard hEsub (fun f hf => hx01 f (hsub hf)) hcap'
      have hf1_notJ : f1 ∉ J' := fun h => (mem_erase.mp (hJ'F h)).1 rfl
      refine ⟨insert f1 J', insert_subset_iff.mpr ⟨hf1F, subset_trans hJ'F hsub⟩, ?_, ?_⟩
      · rw [sum_insert hf1_notJ, ← add_sum_erase F (fun f => w f * x f) hf1F, hf1x, mul_one]
        linarith
      · intro e he
        have hcap_e := hJ'cap e he
        dsimp [c'] at hcap_e
        by_cases hu : UsesTree T e (src f1) (dst f1)
        · simp only [hu, ite_true] at hcap_e
          have hflt : (insert f1 J').filter (fun g => UsesTree T e (src g) (dst g)) =
              insert f1 (J'.filter (fun g => UsesTree T e (src g) (dst g))) := by
            ext g; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hgJ, hgu⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hgJ, hgu⟩
            · rintro (rfl | ⟨hgJ, hgu⟩)
              · exact ⟨Or.inl rfl, hu⟩
              · exact ⟨Or.inr hgJ, hgu⟩
          rw [hflt, card_insert_of_notMem (fun h => hf1_notJ (mem_filter.mp h).1)]
          have := hc1 e he hu; omega
        · simp only [hu, ite_false] at hcap_e
          have hflt : (insert f1 J').filter (fun g => UsesTree T e (src g) (dst g)) =
              J'.filter (fun g => UsesTree T e (src g) (dst g)) := by
            ext g; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hgJ, hgu⟩
              · exact absurd hgu hu
              · exact ⟨hgJ, hgu⟩
            · rintro ⟨hgJ, hgu⟩; exact ⟨Or.inr hgJ, hgu⟩
          rw [hflt]; exact hcap_e
    -- Step 3: drop any edge e ∈ E with |F_e| ≤ c e + 2
    by_cases hexE : ∃ e ∈ E, (F.filter (fun g => UsesTree T e (src g) (dst g))).card ≤ c e + 2
    · obtain ⟨e0, he0E, he0_le⟩ := hexE
      have hcard : F.card + (E.erase e0).card ≤ N := by
        have hpos : 1 ≤ E.card := card_pos.mpr ⟨e0, he0E⟩
        have := card_erase_of_mem he0E; omega
      obtain ⟨J, hJF, hJw, hJcap⟩ :=
        ih F (E.erase e0) c x hcard (subset_trans (erase_subset _ _) hEsub) hx01
          (fun e he => hcap e (mem_erase.mp he).2)
      refine ⟨J, hJF, hJw, fun e he => ?_⟩
      by_cases hEq : e = e0
      · subst hEq
        exact le_trans (card_le_card (filter_subset_filter _ hJF)) he0_le
      · exact hJcap e (mem_erase.mpr ⟨hEq, he⟩)
    -- Step 4: all edges have |F_e| ≥ c e + 3 -> kpp_exists_integral yields an integral coordinate!
    · push Not at hexE
      have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr hF0
      have hload : ∀ e ∈ E, c e + 3 ≤ (F.filter (fun g => UsesTree T e (src g) (dst g))).card :=
        fun e he => by have := hexE e he; omega
      obtain ⟨y, hy01, hycap, hyobj, f0, hf0F, hf0int⟩ :=
        kpp_exists_integral hT c src dst w hFne hEsub hload F.card x hx01 hcap (Nat.sub_le _ _)
      rcases hf0int with hf0_0 | hf0_1
      · have hsub : F.erase f0 ⊆ F := erase_subset f0 F
        have hcard : (F.erase f0).card + E.card ≤ N := by
          have hpos : 1 ≤ F.card := card_pos.mpr ⟨f0, hf0F⟩
          have := card_erase_of_mem hf0F; omega
        have hcap' : ∀ e ∈ E,
            (∑ f ∈ (F.erase f0).filter (fun g => UsesTree T e (src g) (dst g)), y f) ≤
              (c e : ℝ) := fun e he =>
          le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
            (fun f hf _ => (hy01 f (mem_filter.mp hf).1).1)) (hycap e he)
        obtain ⟨J, hJF', hJw, hJcap⟩ :=
          ih (F.erase f0) E c y hcard hEsub (fun f hf => hy01 f (hsub hf)) hcap'
        refine ⟨J, subset_trans hJF' hsub, ?_, hJcap⟩
        have hsum : ∑ f ∈ F, w f * y f = ∑ f ∈ F.erase f0, w f * y f := by
          rw [← add_sum_erase F (fun f => w f * y f) hf0F, hf0_0, mul_zero, zero_add]
        linarith
      · have hsub : F.erase f0 ⊆ F := erase_subset f0 F
        have hcard : (F.erase f0).card + E.card ≤ N := by
          have hpos : 1 ≤ F.card := card_pos.mpr ⟨f0, hf0F⟩
          have := card_erase_of_mem hf0F; omega
        let c' : Sym2 V → ℕ := fun e => if UsesTree T e (src f0) (dst f0) then c e - 1 else c e
        have hc1 : ∀ e ∈ E, UsesTree T e (src f0) (dst f0) → 1 ≤ c e := by
          intro e he hu
          have h1 : y f0 ≤ ∑ f ∈ F.filter (fun g => UsesTree T e (src g) (dst g)), y f :=
            single_le_sum (fun f hf => (hy01 f (mem_filter.mp hf).1).1) (mem_filter.mpr ⟨hf0F, hu⟩)
          have hle : (1 : ℝ) ≤ (c e : ℝ) := by linarith [hycap e he]
          exact_mod_cast hle
        have hcap' : ∀ e ∈ E,
            (∑ f ∈ (F.erase f0).filter (fun g => UsesTree T e (src g) (dst g)), y f) ≤
              (c' e : ℝ) := by
          intro e he
          dsimp [c']; split_ifs with hu
          · have hflt : F.filter (fun g => UsesTree T e (src g) (dst g)) =
                insert f0 ((F.erase f0).filter (fun g => UsesTree T e (src g) (dst g))) := by
              ext g; simp only [mem_filter, mem_insert, mem_erase]
              constructor
              · rintro ⟨hgF, hgu⟩
                by_cases hgf : g = f0
                · exact Or.inl hgf
                · exact Or.inr ⟨⟨hgf, hgF⟩, hgu⟩
              · rintro (rfl | ⟨⟨_, hgF⟩, hgu⟩)
                · exact ⟨hf0F, hu⟩
                · exact ⟨hgF, hgu⟩
            have hnot : f0 ∉ (F.erase f0).filter (fun g => UsesTree T e (src g) (dst g)) := by
              simp
            have hsum := hycap e he
            rw [hflt, sum_insert hnot, hf0_1] at hsum
            rw [Nat.cast_sub (hc1 e he hu), Nat.cast_one]; linarith
          · exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
              (fun f hf _ => (hy01 f (mem_filter.mp hf).1).1)) (hycap e he)
        obtain ⟨J', hJ'F, hJ'w, hJ'cap⟩ :=
          ih (F.erase f0) E c' y hcard hEsub (fun f hf => hy01 f (hsub hf)) hcap'
        have hf0_notJ : f0 ∉ J' := fun h => (mem_erase.mp (hJ'F h)).1 rfl
        refine ⟨insert f0 J', insert_subset_iff.mpr ⟨hf0F, subset_trans hJ'F hsub⟩, ?_, ?_⟩
        · have hysum : ∑ f ∈ F, w f * y f = w f0 + ∑ f ∈ F.erase f0, w f * y f := by
            rw [← add_sum_erase F (fun f => w f * y f) hf0F, hf0_1, mul_one]
          rw [sum_insert hf0_notJ]
          linarith
        · intro e he
          have hcap_e := hJ'cap e he; dsimp [c'] at hcap_e
          by_cases hu : UsesTree T e (src f0) (dst f0)
          · simp only [hu, ite_true] at hcap_e
            have hflt : (insert f0 J').filter (fun g => UsesTree T e (src g) (dst g)) =
                insert f0 (J'.filter (fun g => UsesTree T e (src g) (dst g))) := by
              ext g; simp only [mem_filter, mem_insert]
              constructor
              · rintro ⟨rfl | hgJ, hgu⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hgJ, hgu⟩
              · rintro (rfl | ⟨hgJ, hgu⟩)
                · exact ⟨Or.inl rfl, hu⟩
                · exact ⟨Or.inr hgJ, hgu⟩
            rw [hflt, card_insert_of_notMem (fun h => hf0_notJ (mem_filter.mp h).1)]
            have := hc1 e he hu; omega
          · simp only [hu, ite_false] at hcap_e
            have hflt : (insert f0 J').filter (fun g => UsesTree T e (src g) (dst g)) =
                J'.filter (fun g => UsesTree T e (src g) (dst g)) := by
              ext g; simp only [mem_filter, mem_insert]
              constructor
              · rintro ⟨rfl | hgJ, hgu⟩
                · exact absurd hgu hu
                · exact ⟨hgJ, hgu⟩
              · rintro ⟨hgJ, hgu⟩; exact ⟨Or.inr hgJ, hgu⟩
            rw [hflt]; exact hcap_e

/-! ### Part 3: Packing Lemma (Harb Lemma A.1) -/

private lemma packing_lemma {ι : Type*} [DecidableEq ι] (I : Finset ι) (sz : ι → ℕ)
    {u : ℕ} (hu : 1 ≤ u) (hsz : ∀ i ∈ I, sz i ≤ 6) (htot : ∑ i ∈ I, sz i ≤ 4 * u + 2) :
    ∃ pack : ι → ℕ, (∀ i ∈ I, pack i < u) ∧
      ∀ b < u, (∑ i ∈ I.filter (fun i => pack i = b), sz i) ≤ 6 := by
  -- Strong induction on the number of bins `q` in a partition of `I` into bins of size ≤ 6
  suffices hpart : ∀ q : ℕ, ∀ (P : Finset (Finset ι)),
      P.card = q →
      (∀ B ∈ P, B ⊆ I) →
      (∀ i ∈ I, ∃ B ∈ P, i ∈ B) →
      (∀ B1 ∈ P, ∀ B2 ∈ P, B1 ≠ B2 → Disjoint B1 B2) →
      (∀ B ∈ P, (∑ i ∈ B, sz i) ≤ 6) →
      ∃ Q : Finset (Finset ι),
        Q.card ≤ u ∧
        (∀ B ∈ Q, B ⊆ I) ∧
        (∀ i ∈ I, ∃ B ∈ Q, i ∈ B) ∧
        (∀ B1 ∈ Q, ∀ B2 ∈ Q, B1 ≠ B2 → Disjoint B1 B2) ∧
        (∀ B ∈ Q, (∑ i ∈ B, sz i) ≤ 6) by
    -- Initial partition: singletons {i} for i ∈ I
    let P0 : Finset (Finset ι) := I.image (fun i => {i})
    obtain ⟨Q, hQu, hQsub, hQcov, hQdisj, hQsz⟩ := hpart P0.card P0 rfl
      (fun B hB => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hB; exact singleton_subset_iff.mpr hi)
      (fun i hi => ⟨{i}, mem_image.mpr ⟨i, hi, rfl⟩, mem_singleton_self i⟩)
      (fun B1 h1 B2 h2 hne => by
        obtain ⟨i1, _, rfl⟩ := mem_image.mp h1
        obtain ⟨i2, _, rfl⟩ := mem_image.mp h2
        exact disjoint_singleton.mpr (fun h => hne (by rw [h])))
      (fun B hB => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hB; simpa using hsz i hi)
    -- Index Q by Fin Q.card ↪ ℕ (< u)
    let e := Q.equivFin
    let pack : ι → ℕ := fun i =>
      if h : i ∈ I then (e ⟨(hQcov i h).choose, (hQcov i h).choose_spec.1⟩).val else 0
    refine ⟨pack, fun i hi => ?_, fun b hb => ?_⟩
    · dsimp [pack]; simp only [hi, dite_true]
      exact lt_of_lt_of_le (e _).isLt hQu
    · by_cases hbQ : b < Q.card
      · let B0 : Finset ι := (e.symm ⟨b, hbQ⟩).1
        have hB0Q : B0 ∈ Q := (e.symm ⟨b, hbQ⟩).2
        have hsub_B0 : I.filter (fun i => pack i = b) ⊆ B0 := by
          intro i hi
          obtain ⟨hiI, hip⟩ := mem_filter.mp hi
          dsimp [pack] at hip
          simp only [hiI, dite_true] at hip
          have hfin : e ⟨(hQcov i hiI).choose, (hQcov i hiI).choose_spec.1⟩ = ⟨b, hbQ⟩ :=
            Fin.ext hip
          have hB_eq : (⟨(hQcov i hiI).choose, (hQcov i hiI).choose_spec.1⟩ : Q) =
              e.symm ⟨b, hbQ⟩ := e.injective (by simpa using hfin)
          have hEq : (hQcov i hiI).choose = B0 := congrArg Subtype.val hB_eq
          exact hEq ▸ (hQcov i hiI).choose_spec.2
        exact le_trans (sum_le_sum_of_subset hsub_B0) (hQsz B0 hB0Q)
      · have hemp : I.filter (fun i => pack i = b) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i hi
          obtain ⟨hiI, hip⟩ := mem_filter.mp hi
          dsimp [pack] at hip; simp only [hiI, dite_true] at hip
          have := (e ⟨(hQcov i hiI).choose, (hQcov i hiI).choose_spec.1⟩).isLt
          omega
        rw [hemp]; simp
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro P hPq hPsub hPcov hPdisj hPsz
    by_cases hmerge : ∃ B1 ∈ P, ∃ B2 ∈ P, B1 ≠ B2 ∧
        (∑ i ∈ B1, sz i) + (∑ i ∈ B2, sz i) ≤ 6
    · obtain ⟨B1, h1, B2, h2, hne, hsum6⟩ := hmerge
      have hdisj12 : Disjoint B1 B2 := hPdisj B1 h1 B2 h2 hne
      let P' := insert (B1 ∪ B2) ((P.erase B1).erase B2)
      have hB2_in : B2 ∈ P.erase B1 := mem_erase.mpr ⟨hne.symm, h2⟩
      have hP'card : P'.card < q := by
        dsimp only [P']
        have h1c : ((P.erase B1).erase B2).card = P.card - 2 := by
          rw [card_erase_of_mem hB2_in, card_erase_of_mem h1]; omega
        have hle := card_insert_le (B1 ∪ B2) ((P.erase B1).erase B2)
        have hP2 : 2 ≤ P.card := by
          have : ({B1, B2} : Finset (Finset ι)) ⊆ P := by
            intro X hX; rcases mem_insert.mp hX with rfl | hX'
            · exact h1
            · rw [mem_singleton.mp hX']; exact h2
          exact le_trans (by rw [card_pair hne]) (card_le_card this)
        omega
      refine ih P'.card hP'card P' rfl ?_ ?_ ?_ ?_
      · intro B hB
        rcases mem_insert.mp hB with rfl | hB'
        · exact union_subset (hPsub B1 h1) (hPsub B2 h2)
        · exact hPsub B (mem_erase.mp (mem_erase.mp hB').2).2
      · intro i hi
        obtain ⟨B, hBP, hiB⟩ := hPcov i hi
        by_cases hB1 : B = B1
        · exact ⟨B1 ∪ B2, mem_insert_self _ _, mem_union_left _ (hB1 ▸ hiB)⟩
        · by_cases hB2 : B = B2
          · exact ⟨B1 ∪ B2, mem_insert_self _ _, mem_union_right _ (hB2 ▸ hiB)⟩
          · exact ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨hB2, mem_erase.mpr ⟨hB1, hBP⟩⟩), hiB⟩
      · intro X hX Y hY hXY
        rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
        · exact absurd rfl hXY
        · have hY2 := mem_erase.mp hY'
          have hY1 := mem_erase.mp hY2.2
          exact disjoint_union_left.mpr ⟨hPdisj B1 h1 Y hY1.2 (Ne.symm hY1.1),
            hPdisj B2 h2 Y hY1.2 (Ne.symm hY2.1)⟩
        · have hX2 := mem_erase.mp hX'
          have hX1 := mem_erase.mp hX2.2
          exact disjoint_union_right.mpr ⟨hPdisj X hX1.2 B1 h1 hX1.1,
            hPdisj X hX1.2 B2 h2 hX2.1⟩
        · exact hPdisj X (mem_erase.mp (mem_erase.mp hX').2).2
            Y (mem_erase.mp (mem_erase.mp hY').2).2 hXY
      · intro B hB
        rcases mem_insert.mp hB with rfl | hB'
        · rw [sum_union hdisj12]; exact hsum6
        · exact hPsz B (mem_erase.mp (mem_erase.mp hB').2).2
    · -- No two bins can be merged -> q ≤ u!
      push Not at hmerge
      refine ⟨P, ?_, hPsub, hPcov, hPdisj, hPsz⟩
      by_cases hq1 : q ≤ 1
      · omega
      · have hPne : P.Nonempty := card_pos.mp (by omega)
        have htot_eq : ∑ B ∈ P, ∑ i ∈ B, sz i = ∑ i ∈ I, sz i := by
          rw [← sum_biUnion (fun B1 h1 B2 h2 hne => hPdisj B1 h1 B2 h2 hne)]
          congr 1; ext i
          simp only [mem_biUnion]
          exact ⟨fun ⟨B, hBP, hiB⟩ => hPsub B hBP hiB, hPcov i⟩
        obtain ⟨Bmin, hBminP, hBmin_le⟩ :=
          exists_min_image P (fun B => ∑ i ∈ B, sz i) hPne
        set s := ∑ i ∈ Bmin, sz i
        have hlb : 4 * q - 1 ≤ ∑ B ∈ P, ∑ i ∈ B, sz i := by
          by_cases hs4 : 4 ≤ s
          · have hge : ∑ _B ∈ P, 4 ≤ ∑ B ∈ P, ∑ i ∈ B, sz i :=
              sum_le_sum fun B hB => le_trans hs4 (hBmin_le B hB)
            rw [sum_const, smul_eq_mul, hPq] at hge; omega
          · have hrest : ∑ B ∈ P.erase Bmin, (7 - s) ≤ ∑ B ∈ P.erase Bmin, ∑ i ∈ B, sz i := by
              refine sum_le_sum fun B hB => ?_
              have hne : B ≠ Bmin := (mem_erase.mp hB).1
              have h7 := hmerge Bmin hBminP B (mem_erase.mp hB).2 hne.symm
              omega
            rw [sum_const, card_erase_of_mem hBminP, hPq, smul_eq_mul] at hrest
            rw [← add_sum_erase P (fun B => ∑ i ∈ B, sz i) hBminP]
            have hq2 : 2 ≤ q := by omega
            have halg : 4 * q - 1 ≤ s + (q - 1) * (7 - s) := by
              zify [show 1 ≤ 4 * q by omega, show 1 ≤ q by omega, show s ≤ 7 by omega]
              nlinarith
            omega
        rw [htot_eq] at hlb
        rw [hPq]; omega

/-! ### Part 4: Degree-Choosability & Local Bin Completion (Harb Lemma 5.1) -/

private def IsListColoring {V C : Type*} (G : SimpleGraph V) (L : V → Finset C)
    (col : V → C) : Prop :=
  (∀ v, col v ∈ L v) ∧ ∀ u v, G.Adj u v → col u ≠ col v

private def IsTwoConn {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected

private lemma induce_degree_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (v : S) :
    (G.induce S).degree v = ((G.neighborFinset v.1).filter (fun u => u ∈ S)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset, induce_adj] at hw
    exact mem_filter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr hw, w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro u hu
    obtain ⟨hnu, huS⟩ := mem_filter.mp hu
    exact ⟨⟨u, huS⟩, (mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset v.1 u).mp hnu), rfl⟩

private lemma induce_ne_degree_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (v : {u : V // u ≠ x}) :
    (G.induce {u : V | u ≠ x}).degree v =
      if G.Adj v.1 x then G.degree v.1 - 1 else G.degree v.1 := by
  rw [induce_degree_eq_card_filter]
  have hflt : (G.neighborFinset v.1).filter (fun u => u ≠ x) = (G.neighborFinset v.1).erase x := by
    ext u; simp [and_comm]
  change ((G.neighborFinset v.1).filter (fun u => u ≠ x)).card = _
  rw [hflt, ← card_neighborFinset_eq_degree]
  by_cases hadj : G.Adj v.1 x
  · simp only [hadj, ite_true]
    exact card_erase_of_mem ((G.mem_neighborFinset v.1 x).mpr hadj)
  · simp only [hadj, ite_false]
    rw [erase_eq_of_notMem (fun hm => hadj ((G.mem_neighborFinset v.1 x).mp hm))]

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card {v : V // v ≠ x} = Fintype.card V - 1 := by
  have h1 : Fintype.card {v : V // v ≠ x} = (univ.erase x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v => ⟨v.1, mem_erase.mpr ⟨v.2, mem_univ _⟩⟩
        invFun := fun v => ⟨v.1, (mem_erase.mp v.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, card_erase_of_mem (mem_univ x), card_univ]

-- Greedy BFS-reverse list coloring leaving a root `r` uncolored!
private lemma list_color_except_root :
    ∀ N : ℕ, ∀ {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_hN : Fintype.card V ≤ N) (_hconn : G.Connected)
      (r : V) (L : V → Finset C),
      (∀ v : V, v ≠ r → G.degree v ≤ (L v).card) →
      ∃ col : {v : V // v ≠ r} → C,
        (∀ v, col v ∈ L v.1) ∧ ∀ u v, G.Adj u.1 v.1 → col u ≠ col v := by
  intro N
  induction N with
  | zero =>
    intro V C _ _ _ G _ hN hconn r _ _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  | succ N ih =>
    intro V C _ _ _ G _ hN hconn r L hL
    let S := (univ : Finset V).filter (fun v => v ≠ r)
    by_cases hSne : S.Nonempty
    · obtain ⟨x, hxS, hx_max⟩ := exists_max_image S (fun v => G.dist r v) hSne
      have hxr : x ≠ r := (mem_filter.mp hxS).2
      -- G \ {x} is connected because x maximizes distance from r
      let V' := {v : V // v ≠ x}
      let G' := G.induce {v : V | v ≠ x}
      have hreach_r : ∀ u : V', G'.Reachable ⟨r, hxr.symm⟩ u := by
        intro u
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r u.1
        have hx_not : x ∉ p.support := by
          intro hx_mem
          have hlt : (p.takeUntil x hx_mem).length < p.length :=
            Walk.length_takeUntil_lt_length hx_mem u.2.symm
          have hdle : G.dist r x ≤ (p.takeUntil x hx_mem).length := SimpleGraph.dist_le _
          by_cases hur : u.1 = r
          · have h0 : G.dist r u.1 = 0 := by rw [hur, SimpleGraph.dist_self]
            omega
          · have hmax := hx_max u.1 (mem_filter.mpr ⟨mem_univ _, hur⟩)
            omega
        have hlift : ∀ z ∈ p.support, z ∈ ({v : V | v ≠ x} : Set V) := by
          intro z hz heq; exact hx_not (heq ▸ hz)
        exact ⟨p.induce {v : V | v ≠ x} hlift⟩
      have hconn' : G'.Connected := by
        have : Nonempty V' := ⟨⟨r, hxr.symm⟩⟩
        exact ⟨fun u v => (hreach_r u).symm.trans (hreach_r v)⟩
      -- Since G is connected and x ≠ r, x has ≥ 1 neighbor, so L x is nonempty
      have hdegx_pos : 1 ≤ G.degree x := by
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x r
        cases p with
        | nil => exact absurd rfl hxr
        | @cons _ w _ hxw _ =>
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨w, (G.mem_neighborFinset x w).mpr hxw⟩
      have hLx_ne : (L x).Nonempty := card_pos.mp (by have := hL x hxr; omega)
      obtain ⟨c0, hc0⟩ := hLx_ne
      let L' : V' → Finset C := fun v => if G.Adj v.1 x then (L v.1).erase c0 else L v.1
      have hcard' : Fintype.card V' ≤ N := by
        have hsub : Fintype.card V' = Fintype.card V - 1 := card_subtype_ne x
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
        omega
      have hL' : ∀ v : V', v ≠ ⟨r, hxr.symm⟩ → G'.degree v ≤ (L' v).card := by
        intro v hvr
        have hvr1 : v.1 ≠ r := fun h => hvr (Subtype.ext h)
        have hdeg := induce_ne_degree_adj G x v
        have hLv := hL v.1 hvr1
        dsimp [G', L'] at hdeg ⊢
        rw [hdeg]
        by_cases hadj : G.Adj v.1 x
        · simp only [hadj, ite_true]
          have := pred_card_le_card_erase (s := L v.1) (a := c0)
          omega
        · simp only [hadj, ite_false]; exact hLv
      obtain ⟨col', hcol'L, hcol'adj⟩ := ih G' hcard' hconn' ⟨r, hxr.symm⟩ L' hL'
      let col : {v : V // v ≠ r} → C := fun v =>
        if h : v.1 = x then c0 else col' ⟨⟨v.1, h⟩, fun heq => v.2 (congrArg Subtype.val heq)⟩
      refine ⟨col, ?_, ?_⟩
      · intro v
        dsimp [col]
        by_cases hvx : v.1 = x
        · simp only [hvx, dite_true]; exact hc0
        · simp only [hvx, dite_false]
          have hm := hcol'L ⟨⟨v.1, hvx⟩, fun heq => v.2 (congrArg Subtype.val heq)⟩
          dsimp [L'] at hm
          by_cases hadj : G.Adj v.1 x
          · simp only [hadj, ite_true] at hm; exact mem_of_mem_erase hm
          · simp only [hadj, ite_false] at hm; exact hm
      · intro u v huv
        dsimp [col]
        by_cases hux : u.1 = x
        · by_cases hvx : v.1 = x
          · exact absurd (hux.trans hvx.symm) huv.ne
          · simp only [hux, dite_true, hvx, dite_false]
            have hm := hcol'L ⟨⟨v.1, hvx⟩, fun heq => v.2 (congrArg Subtype.val heq)⟩
            have hadj : G.Adj v.1 x := hux ▸ huv.symm
            dsimp [L'] at hm; simp only [hadj, ite_true] at hm
            exact (mem_erase.mp hm).1.symm
        · by_cases hvx : v.1 = x
          · simp only [hux, dite_false, hvx, dite_true]
            have hm := hcol'L ⟨⟨u.1, hux⟩, fun heq => u.2 (congrArg Subtype.val heq)⟩
            have hadj : G.Adj u.1 x := hvx ▸ huv
            dsimp [L'] at hm; simp only [hadj, ite_true] at hm
            exact (mem_erase.mp hm).1
          · simp only [hux, dite_false, hvx]
            exact hcol'adj _ _ huv
    · refine ⟨fun v => absurd (mem_filter.mpr ⟨mem_univ v.1, v.2⟩)
        (fun hm => hSne ⟨v.1, hm⟩), ?_, ?_⟩
      · intro v; exact absurd (mem_filter.mpr ⟨mem_univ v.1, v.2⟩) (fun hm => hSne ⟨v.1, hm⟩)
      · intro u; exact absurd (mem_filter.mpr ⟨mem_univ u.1, u.2⟩) (fun hm => hSne ⟨u.1, hm⟩)

-- Corollary: connected graph with `deg(v) ≤ |L v|` everywhere and strict surplus at `r`!
private lemma list_color_connected_of_surplus {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (L : V → Finset C) (hL : ∀ v, G.degree v ≤ (L v).card) (r : V) (hr : G.degree r < (L r).card) :
    ∃ col : V → C, IsListColoring G L col := by
  obtain ⟨col', hcol'L, hcol'adj⟩ :=
    list_color_except_root (Fintype.card V) G (le_refl _) hconn r L (fun v _ => hL v)
  let used : Finset C :=
    (G.neighborFinset r).attach.image (fun w => col' ⟨w.1, (G.ne_of_adj
      ((G.mem_neighborFinset r w.1).mp w.2)).symm⟩)
  have hused_le : used.card ≤ G.degree r := by
    rw [← card_neighborFinset_eq_degree]
    exact le_trans card_image_le (by rw [card_attach])
  have hrem_ne : (L r \ used).Nonempty := by
    apply card_pos.mp
    have := card_sdiff_add_card_inter (L r) used
    have := card_le_card (inter_subset_right (s₁ := L r) (s₂ := used))
    omega
  obtain ⟨cr, hcr⟩ := hrem_ne
  obtain ⟨hcrL, hcr_not⟩ := mem_sdiff.mp hcr
  let col : V → C := fun v => if h : v = r then cr else col' ⟨v, h⟩
  refine ⟨col, ?_, ?_⟩
  · intro v
    dsimp [col]
    by_cases hvr : v = r
    · simp only [hvr, dite_true]; exact hcrL
    · simp only [hvr, dite_false]; exact hcol'L ⟨v, hvr⟩
  · intro u v huv
    dsimp [col]
    by_cases hur : u = r
    · have hvr : v ≠ r := fun h => huv.ne (hur.trans h.symm)
      simp only [hur, dite_true, hvr, dite_false]
      intro heq
      apply hcr_not
      refine mem_image.mpr ⟨⟨v, (G.mem_neighborFinset r v).mpr (hur ▸ huv)⟩, mem_attach _ _, ?_⟩
      exact heq.symm
    · by_cases hvr : v = r
      · simp only [hur, dite_false, hvr, dite_true]
        intro heq
        apply hcr_not
        refine mem_image.mpr ⟨⟨u, (G.mem_neighborFinset r u).mpr (hvr ▸ huv.symm)⟩,
          mem_attach _ _, ?_⟩
        exact heq
      · simp only [hur, dite_false, hvr]; exact hcol'adj ⟨u, hur⟩ ⟨v, hvr⟩ huv

-- Walk along a connected 2-regular graph enumerates a cycle `f 0, ..., f (m-1)` of all vertices!
private lemma two_reg_connected_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (h2 : ∀ v, G.degree v = 2) :
    ∃ (f : ℕ → V),
      (∀ k, G.Adj (f k) (f (k + 1))) ∧
      (∀ k, f (k + 2) ≠ f k) ∧
      (∀ i j, i < Fintype.card V → j < Fintype.card V → f i = f j → i = j) ∧
      f (Fintype.card V) = f 0 ∧
      (∀ v : V, ∃ i < Fintype.card V, f i = v) := by
  let v0 : V := hconn.nonempty.some
  have hv0_ne : (G.neighborFinset v0).Nonempty := by
    rw [← card_pos, card_neighborFinset_eq_degree, h2 v0]; omega
  let v1 : V := hv0_ne.choose
  have hv01 : G.Adj v0 v1 := (G.mem_neighborFinset v0 v1).mp hv0_ne.choose_spec
  -- Helper: given u and a neighbor prev of u, pick the OTHER neighbor of u
  have hnext : ∀ (prev u : V), G.Adj prev u → ∃ w : V, G.Adj u w ∧ w ≠ prev := by
    intro prev u hadj
    have hcard : ((G.neighborFinset u).erase prev).card = 1 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset u prev).mpr hadj.symm),
        card_neighborFinset_eq_degree, h2 u]
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase prev).card)
    obtain ⟨hne, hmem⟩ := mem_erase.mp hw
    exact ⟨w, (G.mem_neighborFinset u w).mp hmem, hne⟩
  -- Build pairs (f k, f (k+1)) recursively with proof of adjacency
  let step : {p : V × V // G.Adj p.1 p.2} → {p : V × V // G.Adj p.1 p.2} := fun p =>
    ⟨(p.1.2, (hnext p.1.1 p.1.2 p.2).choose), (hnext p.1.1 p.1.2 p.2).choose_spec.1⟩
  let seq : ℕ → {p : V × V // G.Adj p.1 p.2} := fun k => step^[k] ⟨(v0, v1), hv01⟩
  let f : ℕ → V := fun k => (seq k).1.1
  have hseq_snd : ∀ k, (seq k).1.2 = f (k + 1) := by
    intro k; simp only [f, seq, Function.iterate_succ_apply', step]
  have hadj_f : ∀ k, G.Adj (f k) (f (k + 1)) := by
    intro k; rw [← hseq_snd k]; exact (seq k).2
  have hne2_f : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 : f (k + 2) = (seq (k + 1)).1.2 := (hseq_snd (k + 1)).symm
    rw [h1]
    simp only [seq, Function.iterate_succ_apply', step, f]
    exact (hnext (seq k).1.1 (seq k).1.2 (seq k).2).choose_spec.2
  -- First repeat time `m ≥ 1`
  have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ j < m, f m = f j := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => f i.1) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hall b.1 (by omega) a.1 hlt hab.symm
      · exact hall a.1 (by omega) b.1 hgt hab
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at this; omega
  classical
  let m := Nat.find hex_rep
  have hm_spec : 0 < m ∧ ∃ j < m, f m = f j := Nat.find_spec hex_rep
  have hm_min : ∀ k < m, 0 < k → ∀ j < k, f k ≠ f j := fun k hkm hk j hjk => by
    have hnot := Nat.find_min hex_rep hkm
    push Not at hnot; exact hnot hk j hjk
  have hdist_m : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min j hj (by omega) i hlt hij.symm
    · exact hm_min i hi (by omega) j hgt hij
  -- Show f m = f 0!
  obtain ⟨j0, hj0m, hfmj0⟩ := hm_spec.2
  have hj0_zero : j0 = 0 := by
    by_contra hj0_pos
    have h1 : j0 ≠ m - 1 := by
      intro heq
      have hbad := (hadj_f (m - 1)).ne
      rw [show m - 1 + 1 = m by omega, hfmj0, heq] at hbad
      exact hbad rfl
    have h2' : j0 ≠ m - 2 := by
      intro heq
      have hbad := hne2_f (m - 2)
      rw [show m - 2 + 2 = m by omega, hfmj0, heq] at hbad
      exact hbad rfl
    -- Now 0 < j0 and j0 + 2 < m, so f (j0-1), f (j0+1), f (m-1) are 3 distinct neighbors of f j0!
    have hlt3 : j0 + 2 < m := by omega
    have hn1 : f (j0 - 1) ∈ G.neighborFinset (f j0) := by
      rw [G.mem_neighborFinset]
      have := hadj_f (j0 - 1); rw [show j0 - 1 + 1 = j0 by omega] at this; exact this.symm
    have hn2 : f (j0 + 1) ∈ G.neighborFinset (f j0) :=
      (G.mem_neighborFinset _ _).mpr (hadj_f j0)
    have hn3 : f (m - 1) ∈ G.neighborFinset (f j0) := by
      rw [G.mem_neighborFinset, ← hfmj0]
      have := hadj_f (m - 1); rw [show m - 1 + 1 = m by omega] at this; exact this.symm
    have hne12 : f (j0 - 1) ≠ f (j0 + 1) := fun h => by
      have := hdist_m (j0 - 1) (j0 + 1) (by omega) (by omega) h; omega
    have hne13 : f (j0 - 1) ≠ f (m - 1) := fun h => by
      have := hdist_m (j0 - 1) (m - 1) (by omega) (by omega) h; omega
    have hne23 : f (j0 + 1) ≠ f (m - 1) := fun h => by
      have := hdist_m (j0 + 1) (m - 1) (by omega) (by omega) h; omega
    have hsub3 : ({f (j0 - 1), f (j0 + 1), f (m - 1)} : Finset V) ⊆ G.neighborFinset (f j0) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({f (j0 - 1), f (j0 + 1), f (m - 1)} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair hne23]
      simp [hne12, hne13]
    have hle := card_le_card hsub3
    rw [hc3, card_neighborFinset_eq_degree, h2 (f j0)] at hle; omega
  have hfm0 : f m = f 0 := hj0_zero ▸ hfmj0
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have : m = 1 ∨ m = 2 := by omega
    rcases this with hm1 | hm2
    · have := (hadj_f 0).ne; rw [← hm1, zero_add, hfm0] at this; exact this rfl
    · have := hne2_f 0; rw [← hm2, zero_add, hfm0] at this; exact this rfl
  -- S = {f 0, ..., f (m-1)} is closed under adjacency in G -> S = univ!
  let S : Finset V := (Finset.range m).image f
  have hS_closed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S := by
    intro u hu w huw
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
    rw [mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hnb1 : f 1 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr (hadj_f 0)
      have hnb2 : f (m - 1) ∈ G.neighborFinset (f 0) := by
        rw [G.mem_neighborFinset, ← hfm0]
        have := hadj_f (m - 1); rw [show m - 1 + 1 = m by omega] at this; exact this.symm
      have hne12 : f 1 ≠ f (m - 1) := fun h => by
        have := hdist_m 1 (m - 1) (by omega) (by omega) h; omega
      have hpair : ({f 1, f (m - 1)} : Finset V) = G.neighborFinset (f 0) := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact hnb1
          · rw [mem_singleton.mp hz']; exact hnb2
        · rw [card_neighborFinset_eq_degree, h2 (f 0), card_pair hne12]
      have hw_in : w ∈ ({f 1, f (m - 1)} : Finset V) :=
        hpair.symm ▸ (G.mem_neighborFinset (f 0) w).mpr huw
      rcases mem_insert.mp hw_in with rfl | hw'
      · exact mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩
      · rw [mem_singleton.mp hw']
        exact mem_image.mpr ⟨m - 1, mem_range.mpr (by omega), rfl⟩
    · have hnb1 : f (k - 1) ∈ G.neighborFinset (f k) := by
        rw [G.mem_neighborFinset]
        have := hadj_f (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
      have hnb2 : f (k + 1) ∈ G.neighborFinset (f k) := (G.mem_neighborFinset _ _).mpr (hadj_f k)
      have hne12 : f (k - 1) ≠ f (k + 1) := by
        have := hne2_f (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      have hpair : ({f (k - 1), f (k + 1)} : Finset V) = G.neighborFinset (f k) := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact hnb1
          · rw [mem_singleton.mp hz']; exact hnb2
        · rw [card_neighborFinset_eq_degree, h2 (f k), card_pair hne12]
      have hw_in : w ∈ ({f (k - 1), f (k + 1)} : Finset V) :=
        hpair.symm ▸ (G.mem_neighborFinset (f k) w).mpr huw
      rcases mem_insert.mp hw_in with rfl | hw'
      · exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
      · rw [mem_singleton.mp hw']
        by_cases hkl : k + 1 = m
        · rw [hkl, hfm0]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
        · exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
  have hS_univ : ∀ v : V, v ∈ S := by
    intro v
    obtain ⟨p⟩ := hconn (f 0) v
    have hf0S : f 0 ∈ S := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
    have hwalk : ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b w; induction w with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (hS_closed _ ha _ hab)
    exact hwalk p hf0S
  have hScard : S.card = m := by
    rw [card_image_of_injOn]
    · exact card_range m
    · intro i hi j hj hij
      exact hdist_m i j (mem_range.mp hi) (mem_range.mp hj) hij
  have hm_eq : m = Fintype.card V := by
    have hSu : S = univ := eq_univ_iff_forall.mpr hS_univ
    rw [← hScard, hSu, card_univ]
  refine ⟨f, hadj_f, hne2_f, ?_, hm_eq ▸ hfm0, ?_⟩
  · intro i j hi hj; exact hdist_m i j (hm_eq ▸ hi) (hm_eq ▸ hj)
  · intro v
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS_univ v)
    exact ⟨i, hm_eq ▸ mem_range.mp hi, rfl⟩

-- Brooks cherry lemma: a 2-connected `d`-regular non-complete graph (`d ≥ 3`) has a non-edge
-- `(x, y)` with a common neighbor `v0` such that `G \ {x, y}` is connected!
private lemma brooks_cherry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2c : IsTwoConn G) {d : ℕ} (hd : 3 ≤ d)
    (hreg : ∀ v, G.degree v = d) (hnotK : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ v0 x y : V, x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj v0 x ∧ G.Adj v0 y ∧
      (G.induce {u : V | u ≠ x ∧ u ≠ y}).Connected := by
  by_cases h3c : ∀ v : V, IsTwoConn (G.induce {u : V | u ≠ v})
  · -- G is 3-connected: first 3 vertices on shortest path between non-adjacent a, b!
    obtain ⟨a, b, hab_ne, hab_nadj⟩ := hnotK
    obtain ⟨p, hp⟩ := h2c.1.exists_walk_length_eq_dist a b
    have hlen2 : 2 ≤ p.length := by
      rw [hp]; exact h2c.1.one_lt_dist_of_ne_of_not_adj hab_ne hab_nadj
    cases p with
    | nil => simp at hlen2
    | @cons _ v0 _ hav0 p1 =>
      cases p1 with
      | nil => simp at hlen2
      | @cons _ y _ hv0y p2 =>
        have hay_nadj : ¬ G.Adj a y := by
          intro hadj
          have hshort : G.dist a b ≤ (Walk.cons hadj p2).length := SimpleGraph.dist_le _
          simp only [Walk.length_cons] at hp hshort; omega
        have hay_ne : a ≠ y := by
          intro rfl
          have hshort : G.dist a b ≤ p2.length := SimpleGraph.dist_le _
          simp only [Walk.length_cons] at hp; omega
        have hconn_xy : (G.induce {u : V | u ≠ a ∧ u ≠ y}).Connected := by
          have h2a := (h3c a).2 ⟨y, hay_ne.symm⟩
          have : Nonempty {u : V // u ≠ a ∧ u ≠ y} := ⟨⟨v0, hav0.ne.symm, hv0y.ne⟩⟩
          refine ⟨fun u v => ?_⟩
          have hr := h2a ⟨⟨u.1, u.2.1⟩, fun h => u.2.2 (congrArg Subtype.val h)⟩
            ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
          obtain ⟨w⟩ := hr
          let f : ((G.induce {u : V | u ≠ a}).induce {z | z ≠ ⟨y, hay_ne.symm⟩}) →g
              G.induce {u : V | u ≠ a ∧ u ≠ y} :=
            { toFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
              map_rel' := fun hadj => hadj }
          exact ⟨w.map f⟩
        exact ⟨v0, a, y, hay_ne, hay_nadj, hav0.symm, hv0y, hconn_xy⟩
  · -- Some v0 has G' = G \ {v0} connected with a cut-vertex!
    push Not at h3c
    obtain ⟨v0, hv0_not2⟩ := h3c
    let V' := {u : V // u ≠ v0}
    let G' := G.induce {u : V | u ≠ v0}
    have hG'conn : G'.Connected := h2c.2 v0
    have hcardV : 4 ≤ Fintype.card V := by
      have hnb : (G.neighborFinset v0).card = d := by
        rw [card_neighborFinset_eq_degree, hreg v0]
      have hle := card_le_card (subset_univ (insert v0 (G.neighborFinset v0)))
      rw [card_insert_of_notMem (by simp), hnb, card_univ] at hle; omega
    have hcut : ∃ c : V', ¬ (G'.induce {u : V' | u ≠ c}).Connected := by
      by_contra hall; push Not at hall; exact hv0_not2 ⟨hG'conn, hall⟩
    let IsComp (c : V') (S : Finset V') : Prop :=
      S.Nonempty ∧ c ∉ S ∧ (S ∪ {c}) ≠ univ ∧
      (∀ u ∈ S, ∀ w : V', G'.Adj u w → w ≠ c → w ∈ S) ∧
      (G'.induce (S : Set V')).Connected
    have hex_pair : ∃ p : V' × Finset V', IsComp p.1 p.2 := by
      obtain ⟨c, hc_disc⟩ := hcut
      have hne_sub : Nonempty {u : V' // u ≠ c} := by
        have hcard' : 3 ≤ Fintype.card V' := by rw [card_subtype_ne v0]; omega
        have hcard'' : 2 ≤ Fintype.card {u : V' // u ≠ c} := by rw [card_subtype_ne c]; omega
        exact Fintype.card_pos_iff.mp (by omega)
      have hnot_pre : ¬ (G'.induce {u : V' | u ≠ c}).Preconnected := fun h => hc_disc ⟨h⟩
      unfold SimpleGraph.Preconnected at hnot_pre; push Not at hnot_pre
      obtain ⟨a, b, hab⟩ := hnot_pre
      let S : Finset V' := univ.filter (fun u => ∃ hu : u ≠ c,
        (G'.induce {w : V' | w ≠ c}).Reachable a ⟨u, hu⟩)
      have haS : a.1 ∈ S := mem_filter.mpr ⟨mem_univ _, a.2, Reachable.refl _⟩
      refine ⟨(c, S), ⟨a.1, haS⟩, ?_, ?_, ?_, ?_⟩
      · intro hcS; obtain ⟨hc_ne, _⟩ := (mem_filter.mp hcS).2; exact hc_ne rfl
      · intro huniv
        have hb : b.1 ∈ S ∪ {c} := huniv ▸ mem_univ b.1
        rcases mem_union.mp hb with hbS | hbc
        · obtain ⟨_, hreach⟩ := (mem_filter.mp hbS).2; exact hab hreach
        · exact b.2 (mem_singleton.mp hbc)
      · intro u hu w huw hwc
        obtain ⟨hu_ne, hreach⟩ := (mem_filter.mp hu).2
        have hadj' : (G'.induce {z : V' | z ≠ c}).Adj ⟨u, hu_ne⟩ ⟨w, hwc⟩ := huw
        exact mem_filter.mpr ⟨mem_univ _, hwc, hreach.trans hadj'.reachable⟩
      · have : Nonempty {u : V' // u ∈ (S : Set V')} := ⟨⟨a.1, mem_coe.mpr haS⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨hx_ne, hrx⟩ := (mem_filter.mp (mem_coe.mp x.2)).2
        obtain ⟨hy_ne, hry⟩ := (mem_filter.mp (mem_coe.mp y.2)).2
        obtain ⟨w⟩ := hrx.symm.trans hry
        have hlift : ∀ z ∈ w.support, z.1 ∈ (S : Set V') := by
          intro z hz
          have hrz : (G'.induce {u : V' | u ≠ c}).Reachable a z :=
            hrx.trans ⟨w.takeUntil z hz⟩
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, z.2, hrz⟩)
        let f : ((G'.induce {w : V' | w ≠ c}).induce {z | z.1 ∈ (S : Set V')}) →g
            G'.induce (S : Set V') :=
          { toFun := fun z => ⟨z.1.1, z.2⟩, map_rel' := fun h => h }
        exact ⟨(w.induce {z | z.1 ∈ (S : Set V')} hlift).map f⟩
    classical
    let allPairs : Finset (V' × Finset V') := univ.filter (fun p => IsComp p.1 p.2)
    have hall_ne : allPairs.Nonempty := by
      obtain ⟨p, hp⟩ := hex_pair; exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    obtain ⟨⟨c1, S1⟩, h1_mem, h1_min⟩ := exists_min_image allPairs (fun p => p.2.card) hall_ne
    have h1_comp : IsComp c1 S1 := (mem_filter.mp h1_mem).2
    let T : Finset V' := univ \ (S1 ∪ {c1})
    have hTne : T.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
      exact h1_comp.2.2.1 (eq_univ_iff_forall.mpr fun u => hemp (mem_univ u))
    let pairsT : Finset (V' × Finset V') :=
      allPairs.filter (fun p => p.1 ∈ T ∪ {c1} ∧ p.2 ⊆ T)
    have hpairsT_ne : pairsT.Nonempty := by
      obtain ⟨t0, ht0T⟩ := hTne
      have ht0_ne : t0 ≠ c1 := fun h =>
        (mem_sdiff.mp ht0T).2 (mem_union_right _ (mem_singleton.mpr h))
      let S0 : Finset V' := univ.filter (fun u => ∃ hu : u ≠ c1,
        (G'.induce {w : V' | w ≠ c1}).Reachable ⟨t0, ht0_ne⟩ ⟨u, hu⟩)
      have ht0S0 : t0 ∈ S0 := mem_filter.mpr ⟨mem_univ _, ht0_ne, Reachable.refl _⟩
      have hS0_sub : S0 ⊆ T := by
        intro u hu
        obtain ⟨hu_ne, ⟨w⟩⟩ := (mem_filter.mp hu).2
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hu1
        rcases mem_union.mp hu1 with huS1 | huc1
        · have hstay : ∀ {a b : {w : V' // w ≠ c1}}
              (p : (G'.induce {w : V' | w ≠ c1}).Walk a b),
              a.1 ∈ S1 → b.1 ∈ S1 := by
            intro a b p; induction p with
            | nil => exact id
            | @cons a1 a2 _ ha12 _ ih =>
              intro ha1; exact ih (h1_comp.2.2.2.1 a1.1 ha1 a2.1 ha12 a2.2)
          have ht0S1 := hstay w.reverse huS1
          exact (mem_sdiff.mp ht0T).2 (mem_union_left _ ht0S1)
        · exact hu_ne (mem_singleton.mp huc1)
      have hS0_comp : IsComp c1 S0 := by
        refine ⟨⟨t0, ht0S0⟩, ?_, ?_, ?_, ?_⟩
        · intro hc; exact (mem_filter.mp hc).2.1 rfl
        · intro huniv
          obtain ⟨s1, hs1⟩ := h1_comp.1
          have hs1_in : s1 ∈ S0 ∪ {c1} := huniv ▸ mem_univ s1
          rcases mem_union.mp hs1_in with hs10 | hs1c
          · exact (mem_sdiff.mp (hS0_sub hs10)).2 (mem_union_left _ hs1)
          · exact h1_comp.2.1 (mem_singleton.mp hs1c ▸ hs1)
        · intro u hu w huw hwc
          obtain ⟨hu_ne, hr⟩ := (mem_filter.mp hu).2
          have hadj' : (G'.induce {z : V' | z ≠ c1}).Adj ⟨u, hu_ne⟩ ⟨w, hwc⟩ := huw
          exact mem_filter.mpr ⟨mem_univ _, hwc, hr.trans hadj'.reachable⟩
        · have : Nonempty {u : V' // u ∈ (S0 : Set V')} := ⟨⟨t0, mem_coe.mpr ht0S0⟩⟩
          refine ⟨fun x y => ?_⟩
          obtain ⟨hx_ne, hrx⟩ := (mem_filter.mp (mem_coe.mp x.2)).2
          obtain ⟨hy_ne, hry⟩ := (mem_filter.mp (mem_coe.mp y.2)).2
          obtain ⟨w⟩ := hrx.symm.trans hry
          have hlift : ∀ z ∈ w.support, z.1 ∈ (S0 : Set V') := fun z hz =>
            mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, z.2, hrx.trans ⟨w.takeUntil z hz⟩⟩)
          let f : ((G'.induce {w : V' | w ≠ c1}).induce {z | z.1 ∈ (S0 : Set V')}) →g
              G'.induce (S0 : Set V') :=
            { toFun := fun z => ⟨z.1.1, z.2⟩, map_rel' := fun h => h }
          exact ⟨(w.induce {z | z.1 ∈ (S0 : Set V')} hlift).map f⟩
      exact ⟨(c1, S0), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hS0_comp⟩,
        mem_union_right _ (mem_singleton_self c1), hS0_sub⟩⟩
    obtain ⟨⟨c2, S2⟩, h2_mem, h2_min⟩ := exists_min_image pairsT (fun p => p.2.card) hpairsT_ne
    have h2_comp : IsComp c2 S2 := (mem_filter.mp (mem_filter.mp h2_mem).1).2
    have hc2_mem : c2 ∈ T ∪ {c1} := (mem_filter.mp h2_mem).2.1
    have hS2_sub : S2 ⊆ T := (mem_filter.mp h2_mem).2.2
    have hv0_nb : ∀ (c : V') (S : Finset V'), IsComp c S → ∃ x ∈ S, G.Adj v0 x.1 := by
      intro c S hS
      by_contra hno; push Not at hno
      obtain ⟨s0, hs0⟩ := hS.1
      have hs0_ne : s0.1 ≠ c.1 := fun h => hS.2.1 (Subtype.ext h ▸ hs0)
      have hconn_c := h2c.2 c.1
      obtain ⟨w⟩ := hconn_c ⟨s0.1, hs0_ne⟩ ⟨v0, c.2.symm⟩
      have hstay : ∀ {a b : {u : V // u ≠ c.1}} (p : (G.induce {u : V | u ≠ c.1}).Walk a b),
          (∃ ha : a.1 ≠ v0, (⟨a.1, ha⟩ : V') ∈ S) →
          (∃ hb : b.1 ≠ v0, (⟨b.1, hb⟩ : V') ∈ S) := by
        intro a b p; induction p with
        | nil => exact id
        | @cons a1 a2 _ ha12 _ ih =>
          rintro ⟨ha1v, ha1S⟩
          have ha2v : a2.1 ≠ v0 := fun h => by
            have hadj : G.Adj a1.1 a2.1 := ha12
            rw [h] at hadj
            exact hno ⟨a1.1, ha1v⟩ ha1S hadj.symm
          have ha2c : (⟨a2.1, ha2v⟩ : V') ≠ c := fun h => a2.2 (congrArg Subtype.val h)
          exact ih ⟨ha2v, hS.2.2.2.1 ⟨a1.1, ha1v⟩ ha1S ⟨a2.1, ha2v⟩ ha12 ha2c⟩
      obtain ⟨hv0_ne, _⟩ := hstay w ⟨s0.2, hs0⟩
      exact hv0_ne rfl
    obtain ⟨x, hxS1, hv0x⟩ := hv0_nb c1 S1 h1_comp
    obtain ⟨y, hyS2, hv0y⟩ := hv0_nb c2 S2 h2_comp
    have hxy_ne : x ≠ y := fun h =>
      (mem_sdiff.mp (hS2_sub (h ▸ hyS2))).2 (mem_union_left _ hxS1)
    have hxy_nadj : ¬ G.Adj x.1 y.1 := by
      intro hadj
      have hyc1 : y ≠ c1 := fun h =>
        (mem_sdiff.mp (hS2_sub hyS2)).2 (mem_union_right _ (mem_singleton.mpr h))
      have hyS1 : y ∈ S1 := h1_comp.2.2.2.1 x hxS1 y hadj hyc1
      exact (mem_sdiff.mp (hS2_sub hyS2)).2 (mem_union_left _ hyS1)
    have hS_reach : ∀ (c : V') (S : Finset V') (hS : IsComp c S) (z : V') (hzS : z ∈ S)
        (_hmin : ∀ S' : Finset V', IsComp z S' → S' ⊆ S → False)
        (u : V') (huS : u ∈ S) (huz : u ≠ z),
        (G'.induce {w : V' | w ∈ S ∪ {c} ∧ w ≠ z}).Reachable
          ⟨u, mem_union_left _ huS, huz⟩
          ⟨c, mem_union_right _ (mem_singleton_self c), fun h => hS.2.1 (h ▸ hzS)⟩ := by
      intro c S hS z hzS hmin u huS huz
      by_contra hnot
      let S' : Finset V' := univ.filter (fun w => ∃ hw : w ≠ z,
        (G'.induce {q : V' | q ≠ z}).Reachable ⟨u, huz⟩ ⟨w, hw⟩)
      have huS' : u ∈ S' := mem_filter.mpr ⟨mem_univ _, huz, Reachable.refl _⟩
      have hc_not_S' : c ∉ S' := by
        intro hcS'
        obtain ⟨hc_ne, ⟨w⟩⟩ := (mem_filter.mp hcS').2
        have hreach_Sc : ∀ {a b : {q : V' // q ≠ z}}
            (p : (G'.induce {q : V' | q ≠ z}).Walk a b) (ha : a.1 ∈ S), b.1 = c →
            (G'.induce {w : V' | w ∈ S ∪ {c} ∧ w ≠ z}).Reachable
              ⟨a.1, mem_union_left _ ha, a.2⟩
              ⟨c, mem_union_right _ (mem_singleton_self c), hc_ne⟩ := by
          intro a b p; induction p with
          | nil => intro ha hb; exact absurd (hb ▸ ha) hS.2.1
          | @cons a1 a2 b1 ha12 p' ih =>
            intro ha1 hb1
            by_cases ha2c : a2.1 = c
            · have hadj' : (G'.induce {w : V' | w ∈ S ∪ {c} ∧ w ≠ z}).Adj
                  ⟨a1.1, mem_union_left _ ha1, a1.2⟩
                  ⟨c, mem_union_right _ (mem_singleton_self c), hc_ne⟩ := ha2c ▸ ha12
              exact hadj'.reachable
            · have ha2S : a2.1 ∈ S := hS.2.2.2.1 a1.1 ha1 a2.1 ha12 ha2c
              have hadj' : (G'.induce {w : V' | w ∈ S ∪ {c} ∧ w ≠ z}).Adj
                  ⟨a1.1, mem_union_left _ ha1, a1.2⟩
                  ⟨a2.1, mem_union_left _ ha2S, a2.2⟩ := ha12
              exact hadj'.reachable.trans (ih ha2S hb1)
        exact hnot (hreach_Sc w huS rfl)
      have hS'_sub : S' ⊆ S := by
        intro w hw
        obtain ⟨hw_ne, ⟨p⟩⟩ := (mem_filter.mp hw).2
        have hstay : ∀ {a b : {q : V' // q ≠ z}}
            (p : (G'.induce {q : V' | q ≠ z}).Walk a b),
            a.1 ∈ S → (∀ q ∈ p.support, q.1 ≠ c) → b.1 ∈ S := by
          intro a b p; induction p with
          | nil => intro ha _; exact ha
          | @cons a1 a2 _ ha12 _ ih =>
            intro ha1 hnoc
            have ha2c : a2.1 ≠ c := hnoc a2 (by simp)
            exact ih (hS.2.2.2.1 a1.1 ha1 a2.1 ha12 ha2c)
              (fun q hq => hnoc q (by simp [hq]))
        refine hstay p huS fun q hq hqc => hc_not_S' ?_
        have hreach_c : (G'.induce {q : V' | q ≠ z}).Reachable ⟨u, huz⟩ ⟨c, hqc ▸ q.2⟩ := by
          have hqeq : q = ⟨c, hqc ▸ q.2⟩ := Subtype.ext hqc
          exact hqeq ▸ ⟨p.takeUntil q hq⟩
        exact mem_filter.mpr ⟨mem_univ _, hqc ▸ q.2, hreach_c⟩
      have hS'_comp : IsComp z S' := by
        refine ⟨⟨u, huS'⟩, ?_, ?_, ?_, ?_⟩
        · intro hz; exact (mem_filter.mp hz).2.1 rfl
        · intro huniv
          have hc_in : c ∈ S' ∪ {z} := huniv ▸ mem_univ c
          rcases mem_union.mp hc_in with hc1 | hc2
          · exact hc_not_S' hc1
          · exact hS.2.1 (mem_singleton.mp hc2 ▸ hzS)
        · intro a ha b hab hbz
          obtain ⟨ha_ne, hr⟩ := (mem_filter.mp ha).2
          have hadj' : (G'.induce {q : V' | q ≠ z}).Adj ⟨a, ha_ne⟩ ⟨b, hbz⟩ := hab
          exact mem_filter.mpr ⟨mem_univ _, hbz, hr.trans hadj'.reachable⟩
        · have : Nonempty {q : V' // q ∈ (S' : Set V')} := ⟨⟨u, mem_coe.mpr huS'⟩⟩
          refine ⟨fun a b => ?_⟩
          obtain ⟨ha_ne, hra⟩ := (mem_filter.mp (mem_coe.mp a.2)).2
          obtain ⟨hb_ne, hrb⟩ := (mem_filter.mp (mem_coe.mp b.2)).2
          obtain ⟨w⟩ := hra.symm.trans hrb
          have hlift : ∀ q ∈ w.support, q.1 ∈ (S' : Set V') := fun q hq =>
            mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, q.2, hra.trans ⟨w.takeUntil q hq⟩⟩)
          let f : ((G'.induce {q : V' | q ≠ z}).induce {q | q.1 ∈ (S' : Set V')}) →g
              G'.induce (S' : Set V') :=
            { toFun := fun q => ⟨q.1.1, q.2⟩, map_rel' := fun h => h }
          exact ⟨(w.induce {q | q.1 ∈ (S' : Set V')} hlift).map f⟩
      exact hmin S' hS'_comp hS'_sub
    let U : Set V := {u : V | u ≠ x.1 ∧ u ≠ y.1}
    have hc1U : c1.1 ∈ U := ⟨fun h => h1_comp.2.1 (Subtype.ext h ▸ hxS1), fun h =>
      (mem_sdiff.mp (hS2_sub hyS2)).2
        (mem_union_right _ (mem_singleton.mpr (Subtype.ext h.symm)))⟩
    have hreach_out : ∀ (u : V') (hu1 : u ∉ S1) (hu2 : u ∉ S2),
        (G.induce U).Reachable
          ⟨u.1, fun h => hu1 (Subtype.ext h ▸ hxS1),
                fun h => hu2 (Subtype.ext h ▸ hyS2)⟩
          ⟨c1.1, hc1U⟩ := by
      intro u hu1 hu2
      obtain ⟨w⟩ := hG'conn u c1
      have hwalk_out : ∀ {a b : V'} (p : G'.Walk a b)
          (ha1 : a ∉ S1) (ha2 : a ∉ S2) (hb1 : b ∉ S1) (hb2 : b ∉ S2),
          (G.induce U).Reachable
            ⟨a.1, fun h => ha1 (Subtype.ext h ▸ hxS1),
                  fun h => ha2 (Subtype.ext h ▸ hyS2)⟩
            ⟨b.1, fun h => hb1 (Subtype.ext h ▸ hxS1),
                  fun h => hb2 (Subtype.ext h ▸ hyS2)⟩ := by
        intro a b p
        induction hn : p.length using Nat.strong_induction_on generalizing a b with
        | ind n ih =>
          cases p with
          | nil => intro _ _ _ _; exact Reachable.refl _
          | @cons a a' b haa' p' =>
            intro ha1 ha2 hb1 hb2
            simp only [Walk.length_cons] at hn
            by_cases ha'1 : a' ∈ S1
            · have hac1 : a = c1 := by
                by_contra hne
                exact ha1 (h1_comp.2.2.2.1 a' ha'1 a haa'.symm hne)
              have hc1_mem : c1 ∈ p'.support := by
                by_contra hnoc1
                have hstay : ∀ {q1 q2 : V'} (q : G'.Walk q1 q2),
                    q1 ∈ S1 → c1 ∉ q.support → q2 ∈ S1 := by
                  intro q1 q2 q; induction q with
                  | nil => intro h _; exact h
                  | @cons r1 r2 _ hr12 _ ihr =>
                    intro hr1 hnc
                    have hr2c : r2 ≠ c1 := fun h => hnc (by
                      rw [Walk.support_cons, List.mem_cons]
                      exact Or.inr (h ▸ Walk.start_mem_support _))
                    exact ihr (h1_comp.2.2.2.1 r1 hr1 r2 hr12 hr2c) (fun hm => hnc (by simp [hm]))
                exact hb1 (hstay p' ha'1 hnoc1)
              let p'' := p'.dropUntil c1 hc1_mem
              have hlt : p''.length < n := by
                have := Walk.length_dropUntil_le_length p' hc1_mem
                dsimp only [p'']; omega
              have hres := ih p''.length hlt p'' rfl (hac1 ▸ ha1) (hac1 ▸ ha2) hb1 hb2
              simpa [hac1] using hres
            · by_cases ha'2 : a' ∈ S2
              · have hac2 : a = c2 := by
                  by_contra hne
                  exact ha2 (h2_comp.2.2.2.1 a' ha'2 a haa'.symm hne)
                have hc2_mem : c2 ∈ p'.support := by
                  by_contra hnoc2
                  have hstay : ∀ {q1 q2 : V'} (q : G'.Walk q1 q2),
                      q1 ∈ S2 → c2 ∉ q.support → q2 ∈ S2 := by
                    intro q1 q2 q; induction q with
                    | nil => intro h _; exact h
                    | @cons r1 r2 _ hr12 _ ihr =>
                      intro hr1 hnc
                      have hr2c : r2 ≠ c2 := fun h => hnc (by
                        rw [Walk.support_cons, List.mem_cons]
                        exact Or.inr (h ▸ Walk.start_mem_support _))
                      exact ihr (h2_comp.2.2.2.1 r1 hr1 r2 hr12 hr2c)
                        (fun hm => hnc (by simp [hm]))
                  exact hb2 (hstay p' ha'2 hnoc2)
                let p'' := p'.dropUntil c2 hc2_mem
                have hlt : p''.length < n := by
                  have := Walk.length_dropUntil_le_length p' hc2_mem
                  dsimp only [p'']; omega
                have hres := ih p''.length hlt p'' rfl (hac2 ▸ ha1) (hac2 ▸ ha2) hb1 hb2
                simpa [hac2] using hres
              · have hadjU : (G.induce U).Adj
                    ⟨a.1, fun h => ha1 (Subtype.ext h ▸ hxS1),
                          fun h => ha2 (Subtype.ext h ▸ hyS2)⟩
                    ⟨a'.1, fun h => ha'1 (Subtype.ext h ▸ hxS1),
                           fun h => ha'2 (Subtype.ext h ▸ hyS2)⟩ := haa'
                exact hadjU.reachable.trans
                  (ih p'.length (by omega) p' rfl ha'1 ha'2 hb1 hb2)
      have hc1_not2 : c1 ∉ S2 := fun h =>
        (mem_sdiff.mp (hS2_sub h)).2 (mem_union_right _ (mem_singleton_self c1))
      exact hwalk_out w hu1 hu2 h1_comp.2.1 hc1_not2
    have hreach_V' : ∀ (z' : V') (hzU : z'.1 ∈ U),
        (G.induce U).Reachable ⟨z'.1, hzU⟩ ⟨c1.1, hc1U⟩ := by
      intro z' hzU
      by_cases hz1 : z' ∈ S1
      · have hr1 := hS_reach c1 S1 h1_comp x hxS1 (fun S' hS' hsub => by
          have hlt : S'.card < S1.card := card_lt_card ⟨hsub, fun hle => hS'.2.1 (hle hxS1)⟩
          have hmin1 := h1_min (x, S') (mem_filter.mpr ⟨mem_univ _, hS'⟩)
          dsimp at hmin1; omega)
          z' hz1 (fun h => hzU.1 (congrArg Subtype.val h))
        obtain ⟨w⟩ := hr1
        let f : G'.induce {w : V' | w ∈ S1 ∪ {c1} ∧ w ≠ x} →g G.induce U :=
          { toFun := fun q => ⟨q.1.1, fun h => q.2.2 (Subtype.ext h), fun h =>
              (mem_sdiff.mp (hS2_sub hyS2)).2 (Subtype.ext h.symm ▸ q.2.1)⟩
            map_rel' := fun h => h }
        exact ⟨w.map f⟩
      · by_cases hz2 : z' ∈ S2
        · have hr2 := hS_reach c2 S2 h2_comp y hyS2 (fun S' hS' hsub => by
            have hlt : S'.card < S2.card := card_lt_card ⟨hsub, fun hle => hS'.2.1 (hle hyS2)⟩
            have hy_in : y ∈ T ∪ {c1} := mem_union_left _ (hS2_sub hyS2)
            have hS'_mem : (y, S') ∈ pairsT := mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, hS'⟩, hy_in, Subset.trans hsub hS2_sub⟩
            have hmin2 := h2_min (y, S') hS'_mem
            dsimp at hmin2; omega)
            z' hz2 (fun h => hzU.2 (congrArg Subtype.val h))
          obtain ⟨w⟩ := hr2
          let f : G'.induce {w : V' | w ∈ S2 ∪ {c2} ∧ w ≠ y} →g G.induce U :=
            { toFun := fun q => ⟨q.1.1, fun h => by
                have hx_in : x ∈ S2 ∪ {c2} := Subtype.ext h ▸ q.2.1
                rcases mem_union.mp hx_in with hx2 | hxc2
                · exact (mem_sdiff.mp (hS2_sub hx2)).2 (mem_union_left _ hxS1)
                · have hxc : x ∈ T ∪ {c1} := mem_singleton.mp hxc2 ▸ hc2_mem
                  rcases mem_union.mp hxc with hxT | hxc1
                  · exact (mem_sdiff.mp hxT).2 (mem_union_left _ hxS1)
                  · exact h1_comp.2.1 (mem_singleton.mp hxc1 ▸ hxS1),
              fun h => q.2.2 (Subtype.ext h)⟩
              map_rel' := fun h => h }
          have hc2_not1 : c2 ∉ S1 := fun h => by
            rcases mem_union.mp hc2_mem with hT | hc1eq
            · exact (mem_sdiff.mp hT).2 (mem_union_left _ h)
            · exact h1_comp.2.1 (mem_singleton.mp hc1eq ▸ h)
          have hstep : (G.induce U).Reachable ⟨z'.1, hzU⟩
              ⟨c2.1, fun h => hc2_not1 (Subtype.ext h ▸ hxS1),
                     fun h => h2_comp.2.1 (Subtype.ext h ▸ hyS2)⟩ := ⟨w.map f⟩
          exact hstep.trans (hreach_out c2 hc2_not1 h2_comp.2.1)
        · exact hreach_out z' hz1 hz2
    have hreach_c1 : ∀ u : {u : V // u ∈ U}, (G.induce U).Reachable u ⟨c1.1, hc1U⟩ := by
      intro ⟨u, huU⟩
      by_cases huv0 : u = v0
      · have hcard3 : 3 ≤ (G.neighborFinset v0).card := by
          rw [card_neighborFinset_eq_degree, hreg v0]; exact hd
        have hexz : ∃ z ∈ G.neighborFinset v0, z ≠ x.1 ∧ z ≠ y.1 := by
          by_contra hall; push Not at hall
          have hsub : G.neighborFinset v0 ⊆ {x.1, y.1} := by
            intro z hz
            by_cases hzx : z = x.1
            · exact hzx ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton.mpr (hall z hz hzx))
          have := le_trans hcard3 (le_trans (card_le_card hsub) (card_insert_le _ _))
          simp at this
        obtain ⟨z, hznb, hzx, hzy⟩ := hexz
        have hv0z : G.Adj v0 z := (G.mem_neighborFinset v0 z).mp hznb
        have hadjU : (G.induce U).Adj ⟨u, huU⟩ ⟨z, hzx, hzy⟩ := huv0 ▸ hv0z
        exact hadjU.reachable.trans (hreach_V' ⟨z, hv0z.ne.symm⟩ ⟨hzx, hzy⟩)
      · exact hreach_V' ⟨u, huv0⟩ huU
    refine ⟨v0, x.1, y.1, fun h => hxy_ne (Subtype.ext h), hxy_nadj, hv0x, hv0y, ?_⟩
    have : Nonempty {u : V // u ∈ U} := ⟨⟨c1.1, hc1U⟩⟩
    exact ⟨fun u v => (hreach_c1 u).trans (hreach_c1 v).symm⟩

-- Degree-choosability for 2-connected graphs (Borodin 1977; Erdős-Rubin-Taylor 1980)!
private lemma two_connected_list_color {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2c : IsTwoConn G) (L : V → Finset C)
    (hL : ∀ v, G.degree v ≤ (L v).card) (hnot : ¬ ∃ col, IsListColoring G L col) :
    (∀ v, (L v).card = G.degree v) ∧
    (∀ u v, L u = L v) ∧
    ((∀ u v, u ≠ v → G.Adj u v) ∨ ((∀ v, G.degree v = 2) ∧ Odd (Fintype.card V))) := by
  have hcard_eq : ∀ v, (L v).card = G.degree v := by
    intro v
    by_contra hne
    have hlt : G.degree v < (L v).card := lt_of_le_of_ne (hL v) (Ne.symm hne)
    exact hnot (list_color_connected_of_surplus G h2c.1 L hL v hlt)
  have hL_adj : ∀ u v, G.Adj u v → L u = L v := by
    intro u v huv
    by_contra hne
    have hex : ∃ a b, G.Adj a b ∧ ∃ c ∈ L a, c ∉ L b := by
      by_cases hsub : L u ⊆ L v
      · have hnot_sub : ¬ L v ⊆ L u := fun h => hne (Subset.antisymm hsub h)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨c, hcv, hcu⟩ := hnot_sub
        exact ⟨v, u, huv.symm, c, hcv, hcu⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨c, hcu, hcv⟩ := hsub
        exact ⟨u, v, huv, c, hcu, hcv⟩
    obtain ⟨a, b, hab, c, hca, hcb⟩ := hex
    let G' := G.induce {w : V | w ≠ a}
    let L' : {w : V // w ≠ a} → Finset C := fun w =>
      if G.Adj w.1 a then (L w.1).erase c else L w.1
    have hL' : ∀ w : {w : V // w ≠ a}, G'.degree w ≤ (L' w).card := by
      intro w
      rw [induce_ne_degree_adj G a w]
      dsimp [L']
      by_cases hadj : G.Adj w.1 a
      · simp only [hadj, ite_true]
        have := pred_card_le_card_erase (s := L w.1) (a := c)
        have := hL w.1; omega
      · simp only [hadj, ite_false]; exact hL w.1
    have hb_surp : G'.degree ⟨b, hab.ne.symm⟩ < (L' ⟨b, hab.ne.symm⟩).card := by
      rw [induce_ne_degree_adj G a ⟨b, hab.ne.symm⟩]
      dsimp [L']
      simp only [hab.symm, ite_true, erase_eq_of_notMem hcb]
      have hpos : 1 ≤ G.degree b := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩
      have := hL b; omega
    obtain ⟨col', hcol'L, hcol'adj⟩ :=
      list_color_connected_of_surplus G' (h2c.2 a) L' hL' ⟨b, hab.ne.symm⟩ hb_surp
    let col : V → C := fun w => if h : w = a then c else col' ⟨w, h⟩
    apply hnot
    refine ⟨col, ?_, ?_⟩
    · intro w; dsimp [col]
      by_cases hwa : w = a
      · simp only [hwa, dite_true]; exact hca
      · simp only [hwa, dite_false]
        have hm := hcol'L ⟨w, hwa⟩; dsimp [L'] at hm
        by_cases hadj : G.Adj w a
        · simp only [hadj, ite_true] at hm; exact mem_of_mem_erase hm
        · simp only [hadj, ite_false] at hm; exact hm
    · intro x y hxy; dsimp [col]
      by_cases hxa : x = a
      · have hya : y ≠ a := fun h => hxy.ne (hxa.trans h.symm)
        simp only [hxa, dite_true, hya, dite_false]
        have hm := hcol'L ⟨y, hya⟩; dsimp [L'] at hm
        have hadj : G.Adj y a := hxa ▸ hxy.symm
        simp only [hadj, ite_true] at hm; exact (mem_erase.mp hm).1.symm
      · by_cases hya : y = a
        · simp only [hxa, dite_false, hya, dite_true]
          have hm := hcol'L ⟨x, hxa⟩; dsimp [L'] at hm
          have hadj : G.Adj x a := hya ▸ hxy
          simp only [hadj, ite_true] at hm; exact (mem_erase.mp hm).1
        · simp only [hxa, dite_false, hya]; exact hcol'adj ⟨x, hxa⟩ ⟨y, hya⟩ hxy
  have hL_eq : ∀ u v, L u = L v := by
    intro u v
    obtain ⟨p⟩ := h2c.1 u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hL_adj _ _ h).trans ih
  refine ⟨hcard_eq, hL_eq, ?_⟩
  let v0 : V := h2c.1.nonempty.some
  let d : ℕ := G.degree v0
  have hreg : ∀ v, G.degree v = d := fun v => by
    rw [← hcard_eq v, hL_eq v v0, hcard_eq v0]
  have hcard2 : 2 ≤ Fintype.card V := by
    have hne : Nonempty {u : V // u ≠ v0} := (h2c.2 v0).nonempty
    obtain ⟨w, hw⟩ := hne
    have hsub : ({v0, w} : Finset V) ⊆ univ := subset_univ _
    have := card_le_card hsub; rw [card_pair hw.symm, card_univ] at this; exact this
  have hd_pos : 1 ≤ d := by
    obtain ⟨w, hw⟩ := (h2c.2 v0).nonempty
    obtain ⟨p⟩ := h2c.1 v0 w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ z _ hvz _ =>
      dsimp [d]; rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨z, (G.mem_neighborFinset v0 z).mpr hvz⟩
  by_cases hK : ∀ u v, u ≠ v → G.Adj u v
  · exact Or.inl hK
  · by_cases hd1 : d = 1
    · exfalso; apply hK; intro u v huv
      have hnb : (G.neighborFinset u).card = 1 := by
        rw [card_neighborFinset_eq_degree, hreg u, hd1]
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp hnb
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (hw_eq ▸ mem_singleton_self w)
      have hcard_u : Fintype.card V = 2 := by
        -- Every vertex reachable from u lies in {u, w} since deg(u)=deg(w)=1!
        have hw_nb : G.neighborFinset w = {u} := by
          have h1 : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
          have hc : (G.neighborFinset w).card = 1 := by
            rw [card_neighborFinset_eq_degree, hreg w, hd1]
          exact eq_of_subset_of_card_le (by intro z hz; rw [mem_singleton.mp hz]; exact h1)
            (by rw [hc, card_singleton]) |>.symm
        have hall : ∀ z : V, z ∈ ({u, w} : Finset V) := by
          intro z; obtain ⟨p⟩ := h2c.1 u z
          have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ ({u, w} : Finset V) →
              b ∈ ({u, w} : Finset V) := by
            intro a b p; induction p with
            | nil => exact id
            | @cons a1 a2 _ ha12 _ ih =>
              intro ha1; apply ih
              rcases mem_insert.mp ha1 with ha1u | ha1'
              · rw [ha1u] at ha12
                have := hw_eq ▸ (G.mem_neighborFinset u a2).mpr ha12
                rw [mem_singleton.mp this]; exact mem_insert_of_mem (mem_singleton_self w)
              · rw [mem_singleton.mp ha1'] at ha12
                have := hw_nb ▸ (G.mem_neighborFinset w a2).mpr ha12
                rw [mem_singleton.mp this]; exact mem_insert_self u {w}
          exact hwalk p (mem_insert_self u {w})
        have hpair : ({u, w} : Finset V) = univ := eq_univ_iff_forall.mpr hall
        rw [← card_univ, ← hpair, card_pair huw.ne]
      have hvw : v = w := by
        by_contra hne
        have hsub : ({u, w, v} : Finset V) ⊆ univ := subset_univ _
        have hc3 : ({u, w, v} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_pair (Ne.symm hne)]
          simp [huw.ne, huv]
        have := card_le_card hsub; rw [hc3, card_univ] at this; omega
      exact hvw ▸ huw
    · by_cases hd2 : d = 2
      · right
        have hreg2 : ∀ v, G.degree v = 2 := fun v => (hreg v).trans hd2
        refine ⟨hreg2, ?_⟩
        by_contra hnot_odd
        rw [Nat.not_odd_iff_even] at hnot_odd
        obtain ⟨k, hk⟩ := hnot_odd
        obtain ⟨f, hadj_f, _, hdist_f, hfm0, hsurj_f⟩ :=
          two_reg_connected_cycle G h2c.1 hreg2
        have hL02 : (L v0).card = 2 := (hcard_eq v0).trans (hreg2 v0)
        obtain ⟨c1, c2, hc12, hL0eq⟩ := card_eq_two.mp hL02
        let col : V → C := fun v => if (hsurj_f v).choose % 2 = 0 then c1 else c2
        apply hnot
        refine ⟨col, ?_, ?_⟩
        · intro v; rw [hL_eq v v0, hL0eq]; dsimp [col]
          split_ifs <;> simp
        · intro u v huv
          set iu := (hsurj_f u).choose
          set iv := (hsurj_f v).choose
          have hiu_lt : iu < Fintype.card V := (hsurj_f u).choose_spec.1
          have hiv_lt : iv < Fintype.card V := (hsurj_f v).choose_spec.1
          have hfu : f iu = u := (hsurj_f u).choose_spec.2
          have hfv : f iv = v := (hsurj_f v).choose_spec.2
          -- Neighbors of f iu in G are f ((iu+1) % n) and f ((iu + n - 1) % n)
          set n := Fintype.card V
          have hn3 : 3 ≤ n := by
            have hnb : (G.neighborFinset v0).card = 2 := by
              rw [card_neighborFinset_eq_degree, hreg2 v0]
            have hle := card_le_card (subset_univ (insert v0 (G.neighborFinset v0)))
            rw [card_insert_of_notMem (by simp), hnb, card_univ] at hle; exact hle
          have hnb_eq : G.neighborFinset (f iu) =
              {f ((iu + 1) % n), f ((iu + n - 1) % n)} := by
            have h1 : G.Adj (f iu) (f ((iu + 1) % n)) := by
              by_cases hl : iu + 1 = n
              · rw [hl, Nat.mod_self, ← hfm0, ← hl]; exact hadj_f iu
              · rw [Nat.mod_eq_of_lt (by omega)]; exact hadj_f iu
            have h2 : G.Adj (f iu) (f ((iu + n - 1) % n)) := by
              by_cases h0 : iu = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), ← hfm0]
                have := hadj_f (n - 1); rw [show n - 1 + 1 = n by omega] at this; exact this.symm
              · have heq : (iu + n - 1) % n = iu - 1 := by
                  rw [show iu + n - 1 = (iu - 1) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [heq]
                have := hadj_f (iu - 1); rw [show iu - 1 + 1 = iu by omega] at this; exact this.symm
            have hne : f ((iu + 1) % n) ≠ f ((iu + n - 1) % n) := fun heq => by
              have hmod := hdist_f ((iu + 1) % n) ((iu + n - 1) % n)
                (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
              have h1 : (iu + 1) % n = if iu + 1 < n then iu + 1 else 0 := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · rw [show iu + 1 = n by omega, Nat.mod_self]
              have h2 : (iu + n - 1) % n = if iu = 0 then n - 1 else iu - 1 := by
                split_ifs with h0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
                · rw [show iu + n - 1 = (iu - 1) + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
              rw [h1, h2] at hmod; split_ifs at hmod <;> omega
            refine eq_of_subset_of_card_le ?_ ?_ |>.symm
            · intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact (G.mem_neighborFinset _ _).mpr h1
              · rw [mem_singleton.mp hz']; exact (G.mem_neighborFinset _ _).mpr h2
            · rw [card_neighborFinset_eq_degree, hreg2 (f iu), card_pair hne]
          have hv_in : f iv ∈ ({f ((iu + 1) % n), f ((iu + n - 1) % n)} : Finset V) :=
            hnb_eq ▸ (G.mem_neighborFinset (f iu) (f iv)).mpr (hfu.symm ▸ hfv.symm ▸ huv)
          have hpar : iu % 2 ≠ iv % 2 := by
            have hn_even : n = k + k := hk
            rcases mem_insert.mp hv_in with heq | hv'
            · have hmod := hdist_f iv ((iu + 1) % n) hiv_lt (Nat.mod_lt _ (by omega)) heq
              by_cases hlt : iu + 1 < n
              · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
              · rw [show iu + 1 = n by omega, Nat.mod_self] at hmod; omega
            · have hmod := hdist_f iv ((iu + n - 1) % n) hiv_lt (Nat.mod_lt _ (by omega))
                (mem_singleton.mp hv')
              by_cases h0 : iu = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
              · rw [show iu + n - 1 = (iu - 1) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hmod; omega
          dsimp [col]
          change (if iu % 2 = 0 then c1 else c2) ≠ (if iv % 2 = 0 then c1 else c2)
          split_ifs with h1 h2
          · omega
          · exact hc12
          · exact hc12.symm
          · omega
      · -- d ≥ 3 and not complete: apply Brooks cherry!
        exfalso
        have hnotK' : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
          push Not at hK; exact hK
        obtain ⟨r, x, y, hxy_ne, hxy_nadj, hrx, hry, hconn_xy⟩ :=
          brooks_cherry G h2c (by omega : 3 ≤ d) hreg hnotK'
        have hL0_ne : (L v0).Nonempty := card_pos.mp (by rw [hcard_eq v0]; omega)
        obtain ⟨c0, hc0⟩ := hL0_ne
        let U : Set V := {u : V | u ≠ x ∧ u ≠ y}
        let G'' := G.induce U
        let L'' : U → Finset C := fun u =>
          if G.Adj u.1 x ∨ G.Adj u.1 y then (L v0).erase c0 else L v0
        have hdeg_le : ∀ u : U, G''.degree u ≤ (L'' u).card := by
          intro u
          rw [induce_degree_eq_card_filter]
          dsimp [L'']
          by_cases hadj : G.Adj u.1 x ∨ G.Adj u.1 y
          · simp only [hadj, ite_true]
            have hsub : (G.neighborFinset u.1).filter (fun w => w ∈ U) ⊆
                if G.Adj u.1 x then (G.neighborFinset u.1).erase x
                else (G.neighborFinset u.1).erase y := by
              intro w hw
              obtain ⟨hwn, hwU⟩ := mem_filter.mp hw
              split_ifs <;> exact mem_erase.mpr ⟨by first | exact hwU.1 | exact hwU.2, hwn⟩
            have hcard_le : ((G.neighborFinset u.1).filter (fun w => w ∈ U)).card ≤ d - 1 := by
              refine le_trans (card_le_card hsub) ?_
              split_ifs with hax
              · rw [card_erase_of_mem ((G.mem_neighborFinset u.1 x).mpr hax),
                  card_neighborFinset_eq_degree, hreg u.1]
              · have hay : G.Adj u.1 y := hadj.resolve_left hax
                rw [card_erase_of_mem ((G.mem_neighborFinset u.1 y).mpr hay),
                  card_neighborFinset_eq_degree, hreg u.1]
            rw [card_erase_of_mem hc0, hcard_eq v0]; exact hcard_le
          · simp only [hadj, ite_false]
            have hle : ((G.neighborFinset u.1).filter (fun w => w ∈ U)).card ≤ G.degree u.1 := by
              rw [← card_neighborFinset_eq_degree]; exact card_le_card (filter_subset _ _)
            rw [hcard_eq v0, show G.degree v0 = d from rfl, ← hreg u.1]; exact hle
        have hrU : r ∈ U := ⟨hrx.ne, hry.ne⟩
        have hr_surp : G''.degree ⟨r, hrU⟩ < (L'' ⟨r, hrU⟩).card := by
          rw [induce_degree_eq_card_filter]
          have hsub : (G.neighborFinset r).filter (fun w => w ∈ U) ⊆
              ((G.neighborFinset r).erase x).erase y := by
            intro w hw; obtain ⟨hwn, hwU⟩ := mem_filter.mp hw
            exact mem_erase.mpr ⟨hwU.2, mem_erase.mpr ⟨hwU.1, hwn⟩⟩
          have hcle := card_le_card hsub
          have hy_in : y ∈ (G.neighborFinset r).erase x :=
            mem_erase.mpr ⟨hxy_ne.symm, (G.mem_neighborFinset r y).mpr hry⟩
          rw [card_erase_of_mem hy_in,
            card_erase_of_mem ((G.mem_neighborFinset r x).mpr hrx),
            card_neighborFinset_eq_degree, hreg r] at hcle
          dsimp [L'']
          simp only [hrx, true_or, ite_true, card_erase_of_mem hc0, hcard_eq v0]
          omega
        obtain ⟨col'', hcol''L, hcol''adj⟩ :=
          list_color_connected_of_surplus G'' hconn_xy L'' hdeg_le ⟨r, hrU⟩ hr_surp
        let col : V → C := fun w => if h : w ∈ U then col'' ⟨w, h⟩ else c0
        apply hnot
        refine ⟨col, ?_, ?_⟩
        · intro w; rw [hL_eq w v0]; dsimp [col]
          by_cases hwU : w ∈ U
          · simp only [hwU, dite_true]
            have hm := hcol''L ⟨w, hwU⟩; dsimp [L''] at hm
            split_ifs at hm
            · exact mem_of_mem_erase hm
            · exact hm
          · simp only [hwU, dite_false]; exact hc0
        · intro a b hab; dsimp [col]
          by_cases haU : a ∈ U
          · by_cases hbU : b ∈ U
            · simp only [haU, dite_true, hbU]; exact hcol''adj ⟨a, haU⟩ ⟨b, hbU⟩ hab
            · simp only [haU, dite_true, hbU, dite_false]
              have hm := hcol''L ⟨a, haU⟩; dsimp [L''] at hm
              have hor : G.Adj a x ∨ G.Adj a y := by
                have hxyb : b = x ∨ b = y := by
                  dsimp [U] at hbU; push Not at hbU
                  by_cases hbx : b = x
                  · exact Or.inl hbx
                  · exact Or.inr (hbU hbx)
                rcases hxyb with rfl | rfl
                · exact Or.inl hab
                · exact Or.inr hab
              simp only [hor, ite_true] at hm; exact (mem_erase.mp hm).1
          · by_cases hbU : b ∈ U
            · simp only [haU, dite_false, hbU, dite_true]
              have hm := hcol''L ⟨b, hbU⟩; dsimp [L''] at hm
              have hor : G.Adj b x ∨ G.Adj b y := by
                have hxya : a = x ∨ a = y := by
                  dsimp [U] at haU; push Not at haU
                  by_cases hax : a = x
                  · exact Or.inl hax
                  · exact Or.inr (haU hax)
                rcases hxya with rfl | rfl
                · exact Or.inl hab.symm
                · exact Or.inr hab.symm
              simp only [hor, ite_true] at hm; exact (mem_erase.mp hm).1.symm
            · -- Both a, b ∈ {x, y}: impossible since a ≠ b and ¬ G.Adj x y!
              have hxya : a = x ∨ a = y := by
                dsimp [U] at haU; push Not at haU
                by_cases hax : a = x
                · exact Or.inl hax
                · exact Or.inr (haU hax)
              have hxyb : b = x ∨ b = y := by
                dsimp [U] at hbU; push Not at hbU
                by_cases hbx : b = x
                · exact Or.inl hbx
                · exact Or.inr (hbU hbx)
              rcases hxya with rfl | rfl <;> rcases hxyb with rfl | rfl
              · exact absurd rfl hab.ne
              · exact absurd hab hxy_nadj
              · exact absurd hab.symm hxy_nadj
              · exact absurd rfl hab.ne

-- Line graph and incidence finset for Harb Lemma 5.1
private def binLineGraph {B E : Type*} (u v : E → B) : SimpleGraph E where
  Adj e1 e2 := e1 ≠ e2 ∧ (u e1 = u e2 ∨ u e1 = v e2 ∨ v e1 = u e2 ∨ v e1 = v e2)
  symm := ⟨fun _ _ ⟨hne, hor⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private def binInc {B E : Type*} [Fintype E] [DecidableEq B] (u v : E → B) (b : B) : Finset E :=
  univ.filter (fun e => u e = b ∨ v e = b)

private lemma binLineGraph_neighborFinset {B E : Type*} [Fintype E] [DecidableEq B] [DecidableEq E]
    (u v : E → B) [DecidableRel (binLineGraph u v).Adj] (e : E) :
    (binLineGraph u v).neighborFinset e = (binInc u v (u e) ∪ binInc u v (v e)).erase e := by
  ext e'
  rw [(binLineGraph u v).mem_neighborFinset]
  simp only [mem_erase, mem_union, binInc, mem_filter, mem_univ, true_and, binLineGraph]
  constructor
  · rintro ⟨hne, hor⟩; exact ⟨hne.symm, by tauto⟩
  · rintro ⟨hne, hor⟩; exact ⟨hne.symm, by tauto⟩

-- Helper 1 for Lemma 5.1(a): a tight 2-connected clique component in the line graph is impossible
private lemma bin_comp_clique {B E : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (u v : E → B) (huv : ∀ e, u e ≠ v e)
    (K : B → Finset (Fin 10)) (hK4 : ∀ b, (K b).card ≤ 4)
    (C : (binLineGraph u v).ConnectedComponent)
    (hGH_conn : ((binLineGraph u v).induce
      {e : E | (binLineGraph u v).connectedComponentMk e = C}).Connected)
    (htight : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (binLineGraph u v).degree e.1 = (univ \ (K (u e.1) ∪ K (v e.1))).card)
    (heq_all : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (binInc u v (u e.1)).card + (K (u e.1)).card = 6 ∧
      (binInc u v (v e.1)).card + (K (v e.1)).card = 6 ∧
      (binInc u v (u e.1) ∩ binInc u v (v e.1)).card = 1 ∧
      Disjoint (K (u e.1)) (K (v e.1)))
    (hinc_in_C : ∀ (e : {e : E // (binLineGraph u v).connectedComponentMk e = C}) (e' : E),
      e' ∈ binInc u v (u e.1) ∪ binInc u v (v e.1) →
      (binLineGraph u v).connectedComponentMk e' = C)
    (hL_const : ∀ e1 e2 : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (univ \ (K (u e1.1) ∪ K (v e1.1))) = (univ \ (K (u e2.1) ∪ K (v e2.1))))
    (hclique : ∀ e1 e2 : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      e1 ≠ e2 → (binLineGraph u v).Adj e1.1 e2.1) : False := by
  let LG := binLineGraph u v
  let inc := binInc u v
  let L : E → Finset (Fin 10) := fun e => univ \ (K (u e) ∪ K (v e))
  obtain ⟨e1⟩ := hGH_conn.nonempty
  let a := u e1.1; let b := v e1.1
  have hab : a ≠ b := huv e1.1
  have hia2 : 2 ≤ (inc a).card := by
    have h1 : (inc a).card + (K a).card = 6 := (heq_all e1).1
    have := hK4 a; omega
  have hib2 : 2 ≤ (inc b).card := by
    have h1 : (inc b).card + (K b).card = 6 := (heq_all e1).2.1
    have := hK4 b; omega
  have he1a : e1.1 ∈ inc a := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  have he1b : e1.1 ∈ inc b := mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
  obtain ⟨e2, he2_er⟩ := card_pos.mp (by rw [card_erase_of_mem he1a]; omega :
    0 < ((inc a).erase e1.1).card)
  obtain ⟨he2_ne, he2_in⟩ := mem_erase.mp he2_er
  obtain ⟨e3, he3_er⟩ := card_pos.mp (by rw [card_erase_of_mem he1b]; omega :
    0 < ((inc b).erase e1.1).card)
  obtain ⟨he3_ne, he3_in⟩ := mem_erase.mp he3_er
  have he2C : LG.connectedComponentMk e2 = C := hinc_in_C e1 e2 (mem_union_left _ he2_in)
  have he3C : LG.connectedComponentMk e3 = C := hinc_in_C e1 e3 (mem_union_right _ he3_in)
  let c : B := if u e2 = a then v e2 else u e2
  let d : B := if u e3 = b then v e3 else u e3
  have he2_ends : (u e2 = a ∧ v e2 = c) ∨ (u e2 = c ∧ v e2 = a) := by
    have hor := (mem_filter.mp he2_in).2
    dsimp [c]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨rfl, hor.resolve_left h⟩
  have he3_ends : (u e3 = b ∧ v e3 = d) ∨ (u e3 = d ∧ v e3 = b) := by
    have hor := (mem_filter.mp he3_in).2
    dsimp [d]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨rfl, hor.resolve_left h⟩
  have hca : c ≠ a := by
    rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fun h => huv e2 (h1.trans (h2.trans h).symm)
    · exact fun h => huv e2 ((h1.trans h).trans h2.symm)
  have hcb : c ≠ b := by
    intro hEq
    have he2_inter : e2 ∈ inc a ∩ inc b := mem_inter.mpr ⟨he2_in,
      mem_filter.mpr ⟨mem_univ _, by
        rcases he2_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (h2.trans hEq)
        · exact Or.inl (h1.trans hEq)⟩⟩
    have he1_inter : e1.1 ∈ inc a ∩ inc b := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
    have h2le : 2 ≤ (inc a ∩ inc b).card := by
      have hsub : ({e1.1, e2} : Finset E) ⊆ inc a ∩ inc b := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact he1_inter
        · rw [mem_singleton.mp hz']; exact he2_inter
      exact le_trans (by rw [card_pair he2_ne.symm]) (card_le_card hsub)
    have h1 : (inc a ∩ inc b).card = 1 := (heq_all e1).2.2.1; omega
  have hda : d ≠ a := by
    intro hEq
    have he3_inter : e3 ∈ inc a ∩ inc b := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, by
        rcases he3_ends with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (h2.trans hEq)
        · exact Or.inl (h1.trans hEq)⟩,
       he3_in⟩
    have he1_inter : e1.1 ∈ inc a ∩ inc b := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
    have h2le : 2 ≤ (inc a ∩ inc b).card := by
      have hsub : ({e1.1, e3} : Finset E) ⊆ inc a ∩ inc b := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact he1_inter
        · rw [mem_singleton.mp hz']; exact he3_inter
      exact le_trans (by rw [card_pair he3_ne.symm]) (card_le_card hsub)
    have h1 : (inc a ∩ inc b).card = 1 := (heq_all e1).2.2.1; omega
  have he23_ne : e2 ≠ e3 := by
    intro rfl
    rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · rcases (mem_filter.mp he3_in).2 with h3 | h3
      · exact hab (h21.symm.trans h3)
      · exact hcb (h22.symm.trans h3)
    · rcases (mem_filter.mp he3_in).2 with h3 | h3
      · exact hcb (h21.symm.trans h3)
      · exact hab (h22.symm.trans h3)
  have he23_adj : LG.Adj e2 e3 :=
    hclique ⟨e2, he2C⟩ ⟨e3, he3C⟩ (fun h => he23_ne (congrArg Subtype.val h))
  have hcd : c = d := by
    rcases he23_adj.2 with h | h | h | h <;>
      rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
      rcases he3_ends with ⟨h31, h32⟩ | ⟨h31, h32⟩ <;>
      first | exact absurd (h21.symm.trans (h.trans h31)) hab
            | exact absurd (h21.symm.trans (h.trans h32)) hab
            | exact absurd (h22.symm.trans (h.trans h31)) hab
            | exact absurd (h22.symm.trans (h.trans h32)) hab
            | exact absurd (h21.symm.trans (h.trans h31)) hda.symm
            | exact absurd (h21.symm.trans (h.trans h32)) hda.symm
            | exact absurd (h22.symm.trans (h.trans h31)) hda.symm
            | exact absurd (h22.symm.trans (h.trans h32)) hda.symm
            | exact absurd (h21.symm.trans (h.trans h31)) hcb
            | exact absurd (h21.symm.trans (h.trans h32)) hcb
            | exact absurd (h22.symm.trans (h.trans h31)) hcb
            | exact absurd (h22.symm.trans (h.trans h32)) hcb
            | exact h21.symm.trans (h.trans h31)
            | exact h21.symm.trans (h.trans h32)
            | exact h22.symm.trans (h.trans h31)
            | exact h22.symm.trans (h.trans h32)
  have hinc_a_eq : inc a = {e1.1, e2} := by
    ext e4; simp only [mem_insert, mem_singleton]
    constructor
    · intro he4
      by_contra hnot12; push Not at hnot12
      have he4C : LG.connectedComponentMk e4 = C := hinc_in_C e1 e4 (mem_union_left _ he4)
      have he4_ne3 : e4 ≠ e3 := by
        intro hEq; rw [hEq] at he4
        rcases he3_ends with ⟨h31, h32⟩ | ⟨h31, h32⟩ <;>
          rcases (mem_filter.mp he4).2 with h | h
        · exact hab (h.symm.trans h31)
        · exact hda (h32.symm.trans h)
        · exact hda (h31.symm.trans h)
        · exact hab (h.symm.trans h32)
      have hadj43 : LG.Adj e4 e3 :=
        hclique ⟨e4, he4C⟩ ⟨e3, he3C⟩ (fun h => he4_ne3 (congrArg Subtype.val h))
      have h4bc : e4 ∈ inc b ∨ e4 ∈ inc c := by
        have hor := hadj43.2
        rcases he3_ends with ⟨h31, h32⟩ | ⟨h31, h32⟩
        · rw [h31, h32, ← hcd] at hor
          rcases hor with h | h | h | h
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        · rw [h31, h32, ← hcd] at hor
          rcases hor with h | h | h | h
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
      rcases h4bc with h4b | h4c
      · have hsub : ({e1.1, e4} : Finset E) ⊆ inc a ∩ inc b := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩,
              mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨he4, h4b⟩
        have hle := card_le_card hsub
        rw [card_pair (Ne.symm hnot12.1)] at hle
        have h1 : (inc a ∩ inc b).card = 1 := (heq_all e1).2.2.1; omega
      · have hsub : ({e2, e4} : Finset E) ⊆ inc (u e2) ∩ inc (v e2) := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩,
              mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
          · rw [mem_singleton.mp hz']
            rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩
            · rw [h21, h22]; exact mem_inter.mpr ⟨he4, h4c⟩
            · rw [h21, h22]; exact mem_inter.mpr ⟨h4c, he4⟩
        have hle := card_le_card hsub
        rw [card_pair (Ne.symm hnot12.2)] at hle
        have h1 : (inc (u e2) ∩ inc (v e2)).card = 1 := (heq_all ⟨e2, he2C⟩).2.2.1; omega
    · rintro (rfl | rfl)
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      · exact he2_in
  have hinc_b_eq : inc b = {e1.1, e3} := by
    ext e4; simp only [mem_insert, mem_singleton]
    constructor
    · intro he4
      by_contra hnot13; push Not at hnot13
      have he4C : LG.connectedComponentMk e4 = C := hinc_in_C e1 e4 (mem_union_right _ he4)
      have he4_ne2 : e4 ≠ e2 := by
        intro hEq; rw [hEq] at he4
        rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩ <;>
          rcases (mem_filter.mp he4).2 with h | h
        · exact hab (h21.symm.trans h)
        · exact hcb (h22.symm.trans h)
        · exact hcb (h21.symm.trans h)
        · exact hab (h22.symm.trans h)
      have hadj42 : LG.Adj e4 e2 :=
        hclique ⟨e4, he4C⟩ ⟨e2, he2C⟩ (fun h => he4_ne2 (congrArg Subtype.val h))
      have h4ac : e4 ∈ inc a ∨ e4 ∈ inc c := by
        have hor := hadj42.2
        rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · rw [h21, h22] at hor
          rcases hor with h | h | h | h
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
        · rw [h21, h22] at hor
          rcases hor with h | h | h | h
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
      rcases h4ac with h4a | h4c
      · rw [hinc_a_eq] at h4a
        rcases mem_insert.mp h4a with rfl | h42
        · exact hnot13.1 rfl
        · exact he4_ne2 (mem_singleton.mp h42)
      · have hsub : ({e3, e4} : Finset E) ⊆ inc (u e3) ∩ inc (v e3) := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩,
              mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
          · rw [mem_singleton.mp hz']
            rcases he3_ends with ⟨h31, h32⟩ | ⟨h31, h32⟩
            · rw [h31, h32, ← hcd]; exact mem_inter.mpr ⟨he4, h4c⟩
            · rw [h31, h32, ← hcd]; exact mem_inter.mpr ⟨h4c, he4⟩
        have hle := card_le_card hsub
        rw [card_pair (Ne.symm hnot13.2)] at hle
        have h1 : (inc (u e3) ∩ inc (v e3)).card = 1 := (heq_all ⟨e3, he3C⟩).2.2.1; omega
    · rintro (rfl | rfl)
      · exact mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
      · exact he3_in
  have hKa4 : (K a).card = 4 := by
    have h1 : (inc a).card + (K a).card = 6 := (heq_all e1).1
    rw [hinc_a_eq, card_pair he2_ne.symm] at h1; omega
  have hKb4 : (K b).card = 4 := by
    have h1 : (inc b).card + (K b).card = 6 := (heq_all e1).2.1
    rw [hinc_b_eq, card_pair he3_ne.symm] at h1; omega
  have hdeg_e1 : LG.degree e1.1 = 2 := by
    rw [← card_neighborFinset_eq_degree, binLineGraph_neighborFinset]
    change ((inc a ∪ inc b).erase e1.1).card = 2
    rw [hinc_a_eq, hinc_b_eq]
    have heq_u : (({e1.1, e2} : Finset E) ∪ {e1.1, e3}).erase e1.1 = {e2, e3} := by
      ext z; simp only [mem_erase, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, (rfl | rfl) | (rfl | rfl)⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨he2_ne, Or.inl (Or.inr rfl)⟩
        · exact ⟨he3_ne, Or.inr (Or.inr rfl)⟩
    rw [heq_u, card_pair he23_ne]
  have hKc4 : (K c).card = 4 := by
    have hL2 : (L e2).card = 2 := by
      have := hL_const ⟨e2, he2C⟩ e1; dsimp [L]; rw [this, ← htight e1, hdeg_e1]
    have hdisj2 := (heq_all ⟨e2, he2C⟩).2.2.2
    have hs := card_sdiff_add_card_inter (univ : Finset (Fin 10)) (K (u e2) ∪ K (v e2))
    rw [univ_inter, card_univ, Fintype.card_fin, card_union_of_disjoint hdisj2] at hs
    dsimp [L] at hL2
    rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · rw [h21, h22] at hs hL2; omega
    · rw [h21, h22] at hs hL2; omega
  have hd_ab : Disjoint (K a) (K b) := (heq_all e1).2.2.2
  have hd_ac : Disjoint (K a) (K c) := by
    have hd2 := (heq_all ⟨e2, he2C⟩).2.2.2
    rcases he2_ends with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · rwa [h21, h22] at hd2
    · rw [h21, h22] at hd2; exact hd2.symm
  have hd_bc : Disjoint (K b) (K c) := by
    have hd3 := (heq_all ⟨e3, he3C⟩).2.2.2
    rcases he3_ends with ⟨h31, h32⟩ | ⟨h31, h32⟩
    · rwa [h31, h32, ← hcd] at hd3
    · rw [h31, h32, ← hcd] at hd3; exact hd3.symm
  have h12 : (K a ∪ K b ∪ K c).card = 12 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩),
      card_union_of_disjoint hd_ab, hKa4, hKb4, hKc4]
  have hle10 := card_le_card (subset_univ (K a ∪ K b ∪ K c))
  rw [card_univ, Fintype.card_fin, h12] at hle10; omega

-- Helper 2 for Lemma 5.1(a): a tight 2-regular odd-cycle component is impossible
private lemma bin_comp_odd_cycle {B E : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (u v : E → B) (K : B → Finset (Fin 10)) (hK4 : ∀ b, (K b).card ≤ 4)
    (hdeg6 : ∀ b, (binInc u v b).card + (K b).card ≤ 6)
    (C : (binLineGraph u v).ConnectedComponent)
    (hGH_conn : ((binLineGraph u v).induce
      {e : E | (binLineGraph u v).connectedComponentMk e = C}).Connected)
    (hGH_deg : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      ((binLineGraph u v).induce
        {e : E | (binLineGraph u v).connectedComponentMk e = C}).degree e =
      (binLineGraph u v).degree e.1)
    (htight : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (binLineGraph u v).degree e.1 = (univ \ (K (u e.1) ∪ K (v e.1))).card)
    (heq_all : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (binInc u v (u e.1)).card + (K (u e.1)).card = 6 ∧
      (binInc u v (v e.1)).card + (K (v e.1)).card = 6 ∧
      (binInc u v (u e.1) ∩ binInc u v (v e.1)).card = 1 ∧
      Disjoint (K (u e.1)) (K (v e.1)))
    (hL_const : ∀ e1 e2 : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (univ \ (K (u e1.1) ∪ K (v e1.1))) = (univ \ (K (u e2.1) ∪ K (v e2.1))))
    (hreg2 : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      ((binLineGraph u v).induce
        {e : E | (binLineGraph u v).connectedComponentMk e = C}).degree e = 2)
    (hodd : Odd (Fintype.card {e : E // (binLineGraph u v).connectedComponentMk e = C})) :
    False := by
  let LG := binLineGraph u v
  let VH := {e : E // LG.connectedComponentMk e = C}
  let GH := LG.induce {e : E | LG.connectedComponentMk e = C}
  let inc := binInc u v
  let L : E → Finset (Fin 10) := fun e => univ \ (K (u e) ∪ K (v e))
  obtain ⟨f, hadj_f, hne2_f, hdist_f, hfm0, _⟩ :=
    two_reg_connected_cycle GH hGH_conn hreg2
  set m := Fintype.card VH
  have hm3 : 3 ≤ m := by
    obtain ⟨e0⟩ := hGH_conn.nonempty
    have hnb : (GH.neighborFinset e0).card = 2 := by
      rw [card_neighborFinset_eq_degree, hreg2 e0]
    have hle := card_le_card (subset_univ (insert e0 (GH.neighborFinset e0)))
    rw [card_insert_of_notMem (by simp), hnb, card_univ] at hle; exact hle
  let M : Finset (Fin 10) := univ \ L (f 0).1
  have hM8 : M.card = 8 := by
    have hL02 : (L (f 0).1).card = 2 := by rw [← htight (f 0), ← hGH_deg (f 0), hreg2 (f 0)]
    have hs := card_sdiff_add_card_inter (univ : Finset (Fin 10)) (L (f 0).1)
    rw [univ_inter, card_univ, Fintype.card_fin] at hs; dsimp [M]; omega
  have hcomp_M : ∀ k, K (u (f k).1) ∪ K (v (f k).1) = M := by
    intro k
    have hLk : L (f k).1 = L (f 0).1 := hL_const (f k) (f 0)
    dsimp [M]; rw [← hLk]; dsimp [L]; ext c; simp
  have hswap_K : ∀ k (b1 b2 : B),
      ((u (f k).1 = b1 ∧ v (f k).1 = b2) ∨ (u (f k).1 = b2 ∧ v (f k).1 = b1)) →
      K b2 = M \ K b1 := by
    intro k b1 b2 hpair
    have hun := hcomp_M k
    have hdj := (heq_all (f k)).2.2.2
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hun hdj; rw [← hun, union_sdiff_cancel_left hdj]
    · rw [h1, h2] at hun hdj; rw [← hun, union_sdiff_cancel_right hdj]
  have hex_shared : ∀ k, ∃ b : B,
      (u (f k).1 = b ∨ v (f k).1 = b) ∧ (u (f (k + 1)).1 = b ∨ v (f (k + 1)).1 = b) := by
    intro k
    have hadj : LG.Adj (f k).1 (f (k + 1)).1 := hadj_f k
    rcases hadj.2 with h | h | h | h
    · exact ⟨u (f k).1, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨u (f k).1, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨v (f k).1, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨v (f k).1, Or.inr rfl, Or.inr h.symm⟩
  let bk : ℕ → B := fun k => (hex_shared k).choose
  have hbk_l : ∀ k, u (f k).1 = bk k ∨ v (f k).1 = bk k := fun k => (hex_shared k).choose_spec.1
  have hbk_r : ∀ k, u (f (k + 1)).1 = bk k ∨ v (f (k + 1)).1 = bk k :=
    fun k => (hex_shared k).choose_spec.2
  -- Helper: no 3 distinct edges in the cycle can share the same bin (else |inc| ≥ 3 -> |K| ≤ 3!)
  have hno_triple : ∀ (k : ℕ) (e1 e2 : E),
      e1 ≠ (f k).1 → e2 ≠ (f k).1 → e1 ≠ e2 →
      e1 ∈ inc (bk k) → e2 ∈ inc (bk k) → False := by
    intro k e1 e2 h1 h2 h12 he1 he2
    have h3in : ({(f k).1, e1, e2} : Finset E) ⊆ inc (bk k) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hbk_l k⟩
      · exact he1
      · exact he2
    have hc3 : 3 ≤ (inc (bk k)).card := by
      have hle := card_le_card h3in
      rw [card_insert_of_notMem (by simp [h1.symm, h2.symm]), card_pair h12] at hle; exact hle
    have hKb3 : (K (bk k)).card ≤ 3 := by
      have h6 : (inc (bk k)).card + (K (bk k)).card ≤ 6 := hdeg6 (bk k); omega
    have hsum8 : (K (u (f k).1)).card + (K (v (f k).1)).card = 8 := by
      rw [← card_union_of_disjoint (heq_all (f k)).2.2.2, hcomp_M k, hM8]
    rcases hbk_l k with h1' | h1'
    · rw [h1'] at hsum8; have := hK4 (v (f k).1); omega
    · rw [h1'] at hsum8; have := hK4 (u (f k).1); omega
  have hbk_ne : ∀ k, bk k ≠ bk (k + 1) := by
    intro k heq
    exact hno_triple k (f (k + 1)).1 (f (k + 2)).1
      (fun h => (hadj_f k).ne (Subtype.ext h.symm))
      (fun h => hne2_f k (Subtype.ext h))
      (fun h => (hadj_f (k + 1)).ne (Subtype.ext h))
      (mem_filter.mpr ⟨mem_univ _, hbk_r k⟩)
      (mem_filter.mpr ⟨mem_univ _, heq ▸ hbk_r (k + 1)⟩)
  have hKstep : ∀ k, K (bk (k + 1)) = M \ K (bk k) := by
    intro k
    apply hswap_K (k + 1) (bk k) (bk (k + 1))
    have hl := hbk_r k; have hr := hbk_l (k + 1); have hne := hbk_ne k
    rcases hl with h1 | h1 <;> rcases hr with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne
  have hsubM : ∀ k, K (bk k) ⊆ M := fun k => by
    rw [← hcomp_M k]
    rcases hbk_l k with h1 | h1
    · rw [← h1]; exact subset_union_left
    · rw [← h1]; exact subset_union_right
  have hKpar : ∀ k, K (bk k) = if k % 2 = 0 then K (bk 0) else M \ K (bk 0) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [hKstep k, ih]
      by_cases hp : k % 2 = 0
      · have hp1 : ¬ (k + 1) % 2 = 0 := by omega
        simp [hp, hp1]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, ite_false, hp1, ite_true]
        exact Finset.sdiff_sdiff_eq_self (hsubM 0)
  have hne_end : bk (m - 1) ≠ bk 0 := by
    intro heq
    have h0m : 0 < Fintype.card VH := by change 0 < m; omega
    have h1m : 1 < Fintype.card VH := by change 1 < m; omega
    have hm1m : m - 1 < Fintype.card VH := by change m - 1 < m; omega
    exact hno_triple (m - 1) (f 0).1 (f 1).1
      (fun h => by have := hdist_f 0 (m - 1) h0m hm1m (Subtype.ext h); omega)
      (fun h => by have := hdist_f 1 (m - 1) h1m hm1m (Subtype.ext h); omega)
      (fun h => (hadj_f 0).ne (Subtype.ext h))
      (mem_filter.mpr ⟨mem_univ _, heq ▸ hbk_l 0⟩)
      (mem_filter.mpr ⟨mem_univ _, heq ▸ hbk_r 0⟩)
  have h0_end : K (bk 0) = M \ K (bk (m - 1)) := by
    apply hswap_K 0 (bk (m - 1)) (bk 0)
    have hl : u (f 0).1 = bk (m - 1) ∨ v (f 0).1 = bk (m - 1) := by
      have h1 := hbk_r (m - 1)
      have hfm : f m = f 0 := hfm0
      rwa [show m - 1 + 1 = m by omega, hfm] at h1
    have hr := hbk_l 0
    rcases hl with h1 | h1 <;> rcases hr with h2 | h2
    · exact absurd (h1.symm.trans h2) hne_end
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hne_end
  have hm1_even : (m - 1) % 2 = 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have hmeq0 : K (bk (m - 1)) = K (bk 0) := by
    have := hKpar (m - 1); simp only [hm1_even, ite_true] at this; exact this
  rw [hmeq0] at h0_end
  have hK0 : K (bk 0) = ∅ := by
    have hdisj : Disjoint (K (bk 0)) (M \ K (bk 0)) := disjoint_sdiff
    rw [← h0_end, disjoint_self, Finset.bot_eq_empty] at hdisj; exact hdisj
  rw [hK0, sdiff_empty] at h0_end
  rw [← h0_end, card_empty] at hM8; omega

-- Helper 3 for Lemma 5.1(a): a tight non-2-connected component is impossible (minimal leaf block)
private lemma bin_comp_cut_vertex {B E : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (u v : E → B) (huv : ∀ e, u e ≠ v e)
    (K : B → Finset (Fin 10)) (hK4 : ∀ b, (K b).card ≤ 4)
    (C : (binLineGraph u v).ConnectedComponent)
    (hGH_conn : ((binLineGraph u v).induce
      {e : E | (binLineGraph u v).connectedComponentMk e = C}).Connected)
    (hL_GH : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      ((binLineGraph u v).induce
        {e : E | (binLineGraph u v).connectedComponentMk e = C}).degree e ≤
      (univ \ (K (u e.1) ∪ K (v e.1))).card)
    (heq_all : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      (binInc u v (u e.1)).card + (K (u e.1)).card = 6 ∧
      (binInc u v (v e.1)).card + (K (v e.1)).card = 6 ∧
      (binInc u v (u e.1) ∩ binInc u v (v e.1)).card = 1 ∧
      Disjoint (K (u e.1)) (K (v e.1)))
    (hdeg2_GH : ∀ e : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      2 ≤ ((binLineGraph u v).induce
        {e : E | (binLineGraph u v).connectedComponentMk e = C}).degree e)
    (hinc_in_C : ∀ (e : {e : E // (binLineGraph u v).connectedComponentMk e = C}) (e' : E),
      e' ∈ binInc u v (u e.1) ∪ binInc u v (v e.1) →
      (binLineGraph u v).connectedComponentMk e' = C)
    (hnotC : ¬ ∃ colC, IsListColoring
      ((binLineGraph u v).induce {e : E | (binLineGraph u v).connectedComponentMk e = C})
      (fun e => univ \ (K (u e.1) ∪ K (v e.1))) colC)
    (hcut : ∃ w : {e : E // (binLineGraph u v).connectedComponentMk e = C},
      ¬ (((binLineGraph u v).induce
        {e : E | (binLineGraph u v).connectedComponentMk e = C}).induce {x | x ≠ w}).Connected) :
    False := by
  let LG := binLineGraph u v
  let VH := {e : E // LG.connectedComponentMk e = C}
  let GH := LG.induce {e : E | LG.connectedComponentMk e = C}
  let inc := binInc u v
  let L : E → Finset (Fin 10) := fun e => univ \ (K (u e) ∪ K (v e))
  let IsBlock (w : VH) (S : Finset VH) : Prop :=
    S.Nonempty ∧ w ∉ S ∧ (S ∪ {w}) ≠ univ ∧
    (∀ x ∈ S, ∀ y : VH, GH.Adj x y → y ≠ w → y ∈ S) ∧
    (GH.induce (S : Set VH)).Connected
  have hex_blk : ∃ p : VH × Finset VH, IsBlock p.1 p.2 := by
    obtain ⟨w, hw_disc⟩ := hcut
    have hcard3 : 3 ≤ Fintype.card VH := by
      have hnb : 2 ≤ (GH.neighborFinset w).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg2_GH w
      have hle := card_le_card (subset_univ (insert w (GH.neighborFinset w)))
      rw [card_insert_of_notMem (by simp), card_univ] at hle
      change (GH.neighborFinset w).card + 1 ≤ Fintype.card VH at hle; omega
    have hne_sub : Nonempty {x : VH // x ≠ w} := by
      have h1 : Fintype.card {x : VH // x ≠ w} = Fintype.card VH - 1 := card_subtype_ne w
      exact Fintype.card_pos_iff.mp (by omega)
    have hnot_pre : ¬ (GH.induce {x : VH | x ≠ w}).Preconnected := fun h => hw_disc ⟨h⟩
    unfold SimpleGraph.Preconnected at hnot_pre; push Not at hnot_pre
    obtain ⟨a, b, hab⟩ := hnot_pre
    let S : Finset VH := univ.filter (fun x => ∃ hx : x ≠ w,
      (GH.induce {z : VH | z ≠ w}).Reachable a ⟨x, hx⟩)
    have haS : a.1 ∈ S := mem_filter.mpr ⟨mem_univ _, a.2, Reachable.refl _⟩
    refine ⟨(w, S), ⟨a.1, haS⟩, ?_, ?_, ?_, ?_⟩
    · intro hwS; exact (mem_filter.mp hwS).2.1 rfl
    · intro huniv
      have hb : b.1 ∈ S ∪ {w} := huniv ▸ mem_univ b.1
      rcases mem_union.mp hb with hbS | hbw
      · exact hab (mem_filter.mp hbS).2.2
      · exact b.2 (mem_singleton.mp hbw)
    · intro x hx y hxy hyw
      obtain ⟨hx_ne, hr⟩ := (mem_filter.mp hx).2
      have hadj' : (GH.induce {z : VH | z ≠ w}).Adj ⟨x, hx_ne⟩ ⟨y, hyw⟩ := hxy
      exact mem_filter.mpr ⟨mem_univ _, hyw, hr.trans hadj'.reachable⟩
    · have : Nonempty {x : VH // x ∈ (S : Set VH)} := ⟨⟨a.1, mem_coe.mpr haS⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨hx_ne, hrx⟩ := (mem_filter.mp (mem_coe.mp x.2)).2
      obtain ⟨hy_ne, hry⟩ := (mem_filter.mp (mem_coe.mp y.2)).2
      obtain ⟨p⟩ := hrx.symm.trans hry
      have hlift : ∀ z ∈ p.support, z.1 ∈ (S : Set VH) := fun z hz =>
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, z.2, hrx.trans ⟨p.takeUntil z hz⟩⟩)
      let f : ((GH.induce {z : VH | z ≠ w}).induce {z | z.1 ∈ (S : Set VH)}) →g
          GH.induce (S : Set VH) :=
        { toFun := fun z => ⟨z.1.1, z.2⟩, map_rel' := fun h => h }
      exact ⟨(p.induce {z | z.1 ∈ (S : Set VH)} hlift).map f⟩
  classical
  let allBlks : Finset (VH × Finset VH) := univ.filter (fun p => IsBlock p.1 p.2)
  have hall_ne : allBlks.Nonempty := by
    obtain ⟨p, hp⟩ := hex_blk; exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨⟨w, S⟩, hblk_mem, hblk_min⟩ := exists_min_image allBlks (fun p => p.2.card) hall_ne
  have hblk : IsBlock w S := (mem_filter.mp hblk_mem).2
  let Bset : Finset VH := S ∪ {w}
  let GB := GH.induce (Bset : Set VH)
  let Out : Set VH := {x : VH | x ∉ S}
  have hwOut : w ∈ Out := hblk.2.1
  have hOut_conn : (GH.induce Out).Connected := by
    have : Nonempty {x : VH // x ∈ Out} := ⟨⟨w, hwOut⟩⟩
    have hreach_w : ∀ x : {x : VH // x ∈ Out}, (GH.induce Out).Reachable x ⟨w, hwOut⟩ := by
      intro ⟨x, hxOut⟩
      obtain ⟨p⟩ := hGH_conn x w
      have hstay : ∀ {a b : VH} (q : GH.Walk a b) (ha : a ∉ S),
          b = w → (GH.induce Out).Reachable ⟨a, ha⟩ ⟨w, hwOut⟩ := by
        intro a b q; induction q with
        | nil => intro _ hb; subst hb; exact Reachable.refl _
        | @cons a1 a2 _ ha12 _ ih =>
          intro ha1 hb
          by_cases ha2S : a2 ∈ S
          · have ha1w : a1 = w := by
              by_contra hne; exact ha1 (hblk.2.2.2.1 a2 ha2S a1 ha12.symm hne)
            subst ha1w; exact Reachable.refl _
          · have hadj' : (GH.induce Out).Adj ⟨a1, ha1⟩ ⟨a2, ha2S⟩ := ha12
            exact hadj'.reachable.trans (ih ha2S hb)
      exact hstay p hxOut rfl
    exact ⟨fun x y => (hreach_w x).trans (hreach_w y).symm⟩
  have hOut_deg : ∀ x : {x : VH // x ∈ Out}, x ≠ ⟨w, hwOut⟩ →
      (GH.induce Out).degree x ≤ (L x.1.1).card := by
    intro x _
    rw [induce_degree_eq_card_filter]
    exact le_trans (card_le_card (filter_subset _ _))
      (by rw [card_neighborFinset_eq_degree]; exact hL_GH x.1)
  obtain ⟨colOut, hcolOutL, hcolOutAdj⟩ :=
    list_color_except_root (Fintype.card {x : VH // x ∈ Out})
      (GH.induce Out) (le_refl _) hOut_conn ⟨w, hwOut⟩ (fun x => L x.1.1) hOut_deg
  let Nout : Finset VH := (GH.neighborFinset w).filter (fun y => y ∉ Bset)
  let usedW : Finset (Fin 10) :=
    Nout.attach.image fun y =>
      colOut ⟨⟨y.1, fun hS =>
        (mem_filter.mp (y.2 : y.1 ∈ (GH.neighborFinset w).filter (fun z => z ∉ Bset))).2
          (mem_union_left _ hS)⟩,
        fun h =>
        (mem_filter.mp (y.2 : y.1 ∈ (GH.neighborFinset w).filter (fun z => z ∉ Bset))).2
          (mem_union_right _ (mem_singleton.mpr (congrArg Subtype.val h)))⟩
  let LB : {x : VH // x ∈ (Bset : Set VH)} → Finset (Fin 10) := fun x =>
    if x.1 = w then L w.1 \ usedW else L x.1.1
  have hLB_deg : ∀ x : {x : VH // x ∈ (Bset : Set VH)}, GB.degree x ≤ (LB x).card := by
    intro x
    have hdeg_x : GB.degree x =
        ((GH.neighborFinset x.1).filter (fun y => y ∈ (Bset : Set VH))).card := by
      convert induce_degree_eq_card_filter GH (Bset : Set VH) x
    rw [hdeg_x]
    dsimp [LB]
    by_cases hxw : x.1 = w
    · simp only [hxw, ite_true]
      have hsplit : (GH.neighborFinset w).card =
          ((GH.neighborFinset w).filter (fun y => y ∈ (Bset : Set VH))).card +
          Nout.card := by
        have h1 := (card_filter_add_card_filter_not (s := GH.neighborFinset w)
          (p := fun y => y ∈ Bset)).symm
        dsimp only [Nout]
        convert h1 using 2
      have hused_le : usedW.card ≤ Nout.card :=
        le_trans card_image_le (by rw [card_attach])
      have hL_w : (GH.neighborFinset w).card ≤ (L w.1).card := by
        rw [card_neighborFinset_eq_degree]; exact hL_GH w
      have hsdiff := card_sdiff_add_card_inter (L w.1) usedW
      have hinter := card_le_card (inter_subset_right (s₁ := L w.1) (s₂ := usedW))
      rw [hxw]; omega
    · simp only [hxw, ite_false]
      exact le_trans (card_le_card (filter_subset _ _))
        (by rw [card_neighborFinset_eq_degree]; exact hL_GH x.1)
  have hGB_not : ¬ ∃ colB, IsListColoring GB LB colB := by
    rintro ⟨colB, hcolBL, hcolBadj⟩
    let col : VH → Fin 10 := fun x =>
      if h : x ∈ Bset then colB ⟨x, mem_coe.mpr h⟩
      else colOut ⟨⟨x, fun hS => h (mem_union_left _ hS)⟩,
        fun hEq => h (mem_union_right _ (mem_singleton.mpr (congrArg Subtype.val hEq)))⟩
    apply hnotC; refine ⟨col, ?_, ?_⟩
    · intro x; dsimp [col]
      by_cases hxB : x ∈ Bset
      · simp only [hxB, dite_true]
        have hm := hcolBL ⟨x, mem_coe.mpr hxB⟩; dsimp [LB] at hm
        by_cases hxw : x = w
        · simp only [hxw, ite_true] at hm; exact hxw ▸ (mem_sdiff.mp hm).1
        · simp only [hxw, ite_false] at hm; exact hm
      · simp only [hxB, dite_false]; exact hcolOutL _
    · intro a b hab; dsimp [col]
      by_cases haB : a ∈ Bset
      · by_cases hbB : b ∈ Bset
        · simp only [haB, dite_true, hbB]
          exact hcolBadj ⟨a, mem_coe.mpr haB⟩ ⟨b, mem_coe.mpr hbB⟩ hab
        · simp only [haB, dite_true, hbB, dite_false]
          have haw : a = w := by
            rcases mem_union.mp haB with haS | haw
            · exfalso
              have hbw : b ≠ w := fun h => hbB (mem_union_right _ (mem_singleton.mpr h))
              exact hbB (mem_union_left _ (hblk.2.2.2.1 a haS b hab hbw))
            · exact mem_singleton.mp haw
          have hm := hcolBL ⟨a, mem_coe.mpr haB⟩; dsimp [LB] at hm
          simp only [haw, ite_true] at hm
          intro heq; apply (mem_sdiff.mp hm).2
          refine mem_image.mpr ⟨⟨b, mem_filter.mpr
            ⟨(GH.mem_neighborFinset w b).mpr (haw ▸ hab), hbB⟩⟩, mem_attach _ _, ?_⟩
          have haeq : (⟨a, mem_coe.mpr haB⟩ : {x : VH // x ∈ (Bset : Set VH)}) =
              ⟨w, mem_coe.mpr (haw ▸ haB)⟩ := Subtype.ext haw
          rw [← haeq]; exact heq.symm
      · by_cases hbB : b ∈ Bset
        · simp only [haB, dite_false, hbB, dite_true]
          have hbw : b = w := by
            rcases mem_union.mp hbB with hbS | hbw
            · exfalso
              have haw : a ≠ w := fun h => haB (mem_union_right _ (mem_singleton.mpr h))
              exact haB (mem_union_left _ (hblk.2.2.2.1 b hbS a hab.symm haw))
            · exact mem_singleton.mp hbw
          have hm := hcolBL ⟨b, mem_coe.mpr hbB⟩; dsimp [LB] at hm
          simp only [hbw, ite_true] at hm
          intro heq; apply (mem_sdiff.mp hm).2
          refine mem_image.mpr ⟨⟨a, mem_filter.mpr
            ⟨(GH.mem_neighborFinset w a).mpr (hbw ▸ hab.symm), haB⟩⟩, mem_attach _ _, ?_⟩
          have hbeq : (⟨b, mem_coe.mpr hbB⟩ : {x : VH // x ∈ (Bset : Set VH)}) =
              ⟨w, mem_coe.mpr (hbw ▸ hbB)⟩ := Subtype.ext hbw
          rw [← hbeq]; exact heq
        · simp only [haB, dite_false, hbB]; exact hcolOutAdj _ _ hab
  have hw_nb_S : ∃ s0 ∈ S, GH.Adj w s0 := by
    obtain ⟨s1, hs1⟩ := hblk.1
    obtain ⟨p⟩ := hGH_conn s1 w
    have hfind : ∀ {a b : VH} (q : GH.Walk a b), a ∈ S → b = w → ∃ s0 ∈ S, GH.Adj w s0 := by
      intro a b q; induction q with
      | nil => intro ha hb; exact absurd (hb ▸ ha) hblk.2.1
      | @cons a1 a2 _ ha12 _ ih =>
        intro ha1 hb
        by_cases ha2w : a2 = w
        · exact ⟨a1, ha1, ha2w ▸ ha12.symm⟩
        · exact ih (hblk.2.2.2.1 a1 ha1 a2 ha12 ha2w) hb
    exact hfind p hs1 rfl
  let wB : {x : VH // x ∈ (Bset : Set VH)} :=
    ⟨w, mem_coe.mpr (mem_union_right _ (mem_singleton_self w))⟩
  have hGB_2c : IsTwoConn GB := by
    have hGB_conn : GB.Connected := by
      obtain ⟨s0, hs0, hws0⟩ := hw_nb_S
      have hreach_w : ∀ x : {x : VH // x ∈ (Bset : Set VH)}, GB.Reachable x wB := by
        intro x
        rcases mem_union.mp (mem_coe.mp x.2) with hxS | hxw
        · obtain ⟨p⟩ := hblk.2.2.2.2 ⟨x.1, mem_coe.mpr hxS⟩ ⟨s0, mem_coe.mpr hs0⟩
          let f : GH.induce (S : Set VH) →g GB :=
            { toFun := fun q => ⟨q.1, mem_coe.mpr (mem_union_left _ (mem_coe.mp q.2))⟩
              map_rel' := fun h => h }
          have hadj : GB.Adj ⟨s0, mem_coe.mpr (mem_union_left _ hs0)⟩ wB := hws0.symm
          have hstep : GB.Reachable x ⟨s0, mem_coe.mpr (mem_union_left _ hs0)⟩ := ⟨p.map f⟩
          exact hstep.trans hadj.reachable
        · have heq : x = wB := Subtype.ext (mem_singleton.mp hxw)
          rw [heq]
      have : Nonempty {x : VH // x ∈ (Bset : Set VH)} := ⟨wB⟩
      exact ⟨fun x y => (hreach_w x).trans (hreach_w y).symm⟩
    refine ⟨hGB_conn, fun z => ?_⟩
    by_cases hzw : z.1 = w
    · obtain ⟨s0, hs0⟩ := hblk.1
      have : Nonempty {x : {x : VH // x ∈ (Bset : Set VH)} // x ≠ z} :=
        ⟨⟨⟨s0, mem_coe.mpr (mem_union_left _ hs0)⟩,
          fun h => hblk.2.1 (hzw ▸ congrArg Subtype.val h ▸ hs0)⟩⟩
      refine ⟨fun a b => ?_⟩
      have haS : a.1.1 ∈ S := by
        rcases mem_union.mp (mem_coe.mp a.1.2) with h | h
        · exact h
        · exact absurd (Subtype.ext ((mem_singleton.mp h).trans hzw.symm)) a.2
      have hbS : b.1.1 ∈ S := by
        rcases mem_union.mp (mem_coe.mp b.1.2) with h | h
        · exact h
        · exact absurd (Subtype.ext ((mem_singleton.mp h).trans hzw.symm)) b.2
      obtain ⟨p⟩ := hblk.2.2.2.2 ⟨a.1.1, mem_coe.mpr haS⟩ ⟨b.1.1, mem_coe.mpr hbS⟩
      let f : GH.induce (S : Set VH) →g GB.induce {x | x ≠ z} :=
        { toFun := fun q => ⟨⟨q.1, mem_coe.mpr (mem_union_left _ (mem_coe.mp q.2))⟩,
            fun h => hblk.2.1 (hzw ▸ congrArg Subtype.val h ▸ mem_coe.mp q.2)⟩
          map_rel' := fun h => h }
      exact ⟨p.map f⟩
    · have hzS : z.1 ∈ S := by
        rcases mem_union.mp (mem_coe.mp z.2) with h | h
        · exact h
        · exact absurd (mem_singleton.mp h) hzw
      have hwB_ne : wB ≠ z := fun h => hzw (congrArg Subtype.val h).symm
      have : Nonempty {x : {x : VH // x ∈ (Bset : Set VH)} // x ≠ z} := ⟨⟨wB, hwB_ne⟩⟩
      have hreach_wB : ∀ x : {x : {x : VH // x ∈ (Bset : Set VH)} // x ≠ z},
          (GB.induce {q | q ≠ z}).Reachable x ⟨wB, hwB_ne⟩ := by
        intro x
        by_cases hxw : x.1.1 = w
        · have : x = ⟨wB, hwB_ne⟩ := Subtype.ext (Subtype.ext hxw)
          rw [this]
        · have hxS : x.1.1 ∈ S := by
            rcases mem_union.mp (mem_coe.mp x.1.2) with h | h
            · exact h
            · exact absurd (mem_singleton.mp h) hxw
          have hxz : x.1.1 ≠ z.1 := fun h => x.2 (Subtype.ext h)
          by_contra hnot_r
          let S' : Finset VH := univ.filter (fun q => ∃ hq : q ≠ z.1,
            (GH.induce {r : VH | r ≠ z.1}).Reachable ⟨x.1.1, hxz⟩ ⟨q, hq⟩)
          have hxS' : x.1.1 ∈ S' := mem_filter.mpr ⟨mem_univ _, hxz, Reachable.refl _⟩
          have hw_not_S' : w ∉ S' := by
            intro hwS'
            obtain ⟨hw_ne, ⟨p⟩⟩ := (mem_filter.mp hwS').2
            have hlift : ∀ {a b : {r : VH // r ≠ z.1}}
                (q : (GH.induce {r : VH | r ≠ z.1}).Walk a b) (ha : a.1 ∈ S), b.1 = w →
                (GB.induce {r | r ≠ z}).Reachable
                  ⟨⟨a.1, mem_coe.mpr (mem_union_left _ ha)⟩,
                    fun h => a.2 (congrArg Subtype.val h)⟩
                  ⟨wB, hwB_ne⟩ := by
              intro a b q; induction q with
              | nil => intro ha hb; exact absurd (hb ▸ ha) hblk.2.1
              | @cons a1 a2 _ ha12 _ ih =>
                intro ha1 hb
                by_cases ha2w : a2.1 = w
                · have hadj : (GB.induce {r | r ≠ z}).Adj
                      ⟨⟨a1.1, mem_coe.mpr (mem_union_left _ ha1)⟩,
                        fun h => a1.2 (congrArg Subtype.val h)⟩
                      ⟨wB, hwB_ne⟩ := by
                    change GH.Adj a1.1 w; rw [← ha2w]; exact ha12
                  exact hadj.reachable
                · have ha2S : a2.1 ∈ S := hblk.2.2.2.1 a1.1 ha1 a2.1 ha12 ha2w
                  have hadj : (GB.induce {r | r ≠ z}).Adj
                      ⟨⟨a1.1, mem_coe.mpr (mem_union_left _ ha1)⟩,
                        fun h => a1.2 (congrArg Subtype.val h)⟩
                      ⟨⟨a2.1, mem_coe.mpr (mem_union_left _ ha2S)⟩,
                        fun h => a2.2 (congrArg Subtype.val h)⟩ := ha12
                  exact hadj.reachable.trans (ih ha2S hb)
            exact hnot_r (hlift p hxS rfl)
          have hS'_sub : S' ⊆ S := by
            intro q hq
            obtain ⟨hq_ne, ⟨p⟩⟩ := (mem_filter.mp hq).2
            have hstay : ∀ {a b : {r : VH // r ≠ z.1}}
                (p : (GH.induce {r : VH | r ≠ z.1}).Walk a b),
                a.1 ∈ S → (∀ r ∈ p.support, r.1 ≠ w) → b.1 ∈ S := by
              intro a b p; induction p with
              | nil => intro ha _; exact ha
              | @cons a1 a2 _ ha12 _ ih =>
                intro ha1 hnow
                have ha2w : a2.1 ≠ w := hnow a2 (by simp)
                exact ih (hblk.2.2.2.1 a1.1 ha1 a2.1 ha12 ha2w)
                  (fun r hr => hnow r (by simp [hr]))
            refine hstay p hxS fun r hr hrw => hw_not_S' ?_
            have hrw' : (GH.induce {r : VH | r ≠ z.1}).Reachable ⟨x.1.1, hxz⟩ ⟨w, hrw ▸ r.2⟩ := by
              have hreq : r = ⟨w, hrw ▸ r.2⟩ := Subtype.ext hrw
              exact hreq ▸ ⟨p.takeUntil r hr⟩
            exact mem_filter.mpr ⟨mem_univ _, hrw ▸ r.2, hrw'⟩
          have hS'_blk : IsBlock z.1 S' := by
            refine ⟨⟨x.1.1, hxS'⟩, ?_, ?_, ?_, ?_⟩
            · intro hz'; exact (mem_filter.mp hz').2.1 rfl
            · intro huniv
              have hw_in : w ∈ S' ∪ {z.1} := huniv ▸ mem_univ w
              rcases mem_union.mp hw_in with h1 | h2
              · exact hw_not_S' h1
              · exact hzw (mem_singleton.mp h2).symm
            · intro a ha b hab hbz
              obtain ⟨ha_ne, hr⟩ := (mem_filter.mp ha).2
              have hadj' : (GH.induce {r : VH | r ≠ z.1}).Adj ⟨a, ha_ne⟩ ⟨b, hbz⟩ := hab
              exact mem_filter.mpr ⟨mem_univ _, hbz, hr.trans hadj'.reachable⟩
            · have : Nonempty {r : VH // r ∈ (S' : Set VH)} := ⟨⟨x.1.1, mem_coe.mpr hxS'⟩⟩
              refine ⟨fun a b => ?_⟩
              obtain ⟨ha_ne, hra⟩ := (mem_filter.mp (mem_coe.mp a.2)).2
              obtain ⟨hb_ne, hrb⟩ := (mem_filter.mp (mem_coe.mp b.2)).2
              obtain ⟨p⟩ := hra.symm.trans hrb
              have hlift : ∀ r ∈ p.support, r.1 ∈ (S' : Set VH) := fun r hr =>
                mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, r.2, hra.trans ⟨p.takeUntil r hr⟩⟩)
              let f : ((GH.induce {r : VH | r ≠ z.1}).induce {r | r.1 ∈ (S' : Set VH)}) →g
                  GH.induce (S' : Set VH) :=
                { toFun := fun r => ⟨r.1.1, r.2⟩, map_rel' := fun h => h }
              exact ⟨(p.induce {r | r.1 ∈ (S' : Set VH)} hlift).map f⟩
          have hlt : S'.card < S.card := card_lt_card ⟨hS'_sub, fun hle => hS'_blk.2.1 (hle hzS)⟩
          have hle_min := hblk_min (z.1, S') (mem_filter.mpr ⟨mem_univ _, hS'_blk⟩)
          dsimp at hle_min; omega
      exact ⟨fun a b => (hreach_wB a).trans (hreach_wB b).symm⟩
  obtain ⟨_, _, hGB_K_or_odd⟩ := two_connected_list_color GB hGB_2c LB hLB_deg hGB_not
  have hex_out : ∃ eout : VH, eout ∉ Bset ∧ GH.Adj w eout := by
    have hex_ne : ∃ z : VH, z ∉ Bset := by
      by_contra hall; push Not at hall
      exact hblk.2.2.1 (eq_univ_iff_forall.mpr hall)
    obtain ⟨z, hz⟩ := hex_ne
    obtain ⟨p⟩ := hGH_conn z w
    have hfind : ∀ {a b : VH} (q : GH.Walk a b), a ∉ Bset → b = w →
        ∃ eout : VH, eout ∉ Bset ∧ GH.Adj w eout := by
      intro a b q; induction q with
      | nil => intro ha hb; exact absurd (hb ▸ mem_union_right _ (mem_singleton_self w)) ha
      | @cons a1 a2 _ ha12 _ ih =>
        intro ha1 hb
        by_cases ha2B : a2 ∈ Bset
        · rcases mem_union.mp ha2B with ha2S | ha2w
          · exfalso
            have ha1w : a1 ≠ w := fun h => ha1 (mem_union_right _ (mem_singleton.mpr h))
            exact ha1 (mem_union_left _ (hblk.2.2.2.1 a2 ha2S a1 ha12.symm ha1w))
          · exact ⟨a1, ha1, mem_singleton.mp ha2w ▸ ha12.symm⟩
        · exact ih ha2B hb
    exact hfind p hz rfl
  obtain ⟨eout, heout_not, hw_eout⟩ := hex_out
  have hGB_clique : (∀ a b : {x : VH // x ∈ (Bset : Set VH)}, a ≠ b → GB.Adj a b) → False := by
    intro hcl
    have hex_bout : ∃ bout : B, (u w.1 = bout ∨ v w.1 = bout) ∧
        (u eout.1 = bout ∨ v eout.1 = bout) := by
      rcases hw_eout.2 with h | h | h | h
      · exact ⟨u w.1, Or.inl rfl, Or.inl h.symm⟩
      · exact ⟨u w.1, Or.inl rfl, Or.inr h.symm⟩
      · exact ⟨v w.1, Or.inr rfl, Or.inl h.symm⟩
      · exact ⟨v w.1, Or.inr rfl, Or.inr h.symm⟩
    obtain ⟨bout, hwbout, heout_bout⟩ := hex_bout
    let bin : B := if u w.1 = bout then v w.1 else u w.1
    have hw_ends : (u w.1 = bout ∧ v w.1 = bin) ∨ (u w.1 = bin ∧ v w.1 = bout) := by
      dsimp [bin]; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨rfl, hwbout.resolve_left h⟩
    have hS_no_bout : ∀ x ∈ S, u x.1 ≠ bout ∧ v x.1 ≠ bout := by
      intro x hxS
      have hnot_adj : ¬ GH.Adj x eout := fun hadj =>
        heout_not (mem_union_left _ (hblk.2.2.2.1 x hxS eout hadj
          (fun h => heout_not (mem_union_right _ (mem_singleton.mpr h)))))
      have hne_xe : x.1 ≠ eout.1 := fun h =>
        heout_not (mem_union_left _ (Subtype.ext h ▸ hxS))
      constructor <;> intro hEq <;> apply hnot_adj
      · refine ⟨hne_xe, ?_⟩
        rcases heout_bout with h | h
        · exact Or.inl (hEq.trans h.symm)
        · exact Or.inr (Or.inl (hEq.trans h.symm))
      · refine ⟨hne_xe, ?_⟩
        rcases heout_bout with h | h
        · exact Or.inr (Or.inr (Or.inl (hEq.trans h.symm)))
        · exact Or.inr (Or.inr (Or.inr (hEq.trans h.symm)))
    have hS_has_bin : ∀ x ∈ S, u x.1 = bin ∨ v x.1 = bin := by
      intro x hxS
      have hxw : x ≠ w := fun h => hblk.2.1 (h ▸ hxS)
      have hadj : LG.Adj x.1 w.1 :=
        hcl ⟨x, mem_coe.mpr (mem_union_left _ hxS)⟩ wB (fun h => hxw (congrArg Subtype.val h))
      have hno := hS_no_bout x hxS
      rcases hw_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hadj.2 with h | h | h | h
      · exact absurd (h.trans h1) hno.1
      · exact Or.inl (h.trans h2)
      · exact absurd (h.trans h1) hno.2
      · exact Or.inr (h.trans h2)
      · exact Or.inl (h.trans h1)
      · exact absurd (h.trans h2) hno.1
      · exact Or.inr (h.trans h1)
      · exact absurd (h.trans h2) hno.2
    obtain ⟨e1, he1S⟩ := hblk.1
    let b1 : B := if u e1.1 = bin then v e1.1 else u e1.1
    have he1_ends : (u e1.1 = bin ∧ v e1.1 = b1) ∨ (u e1.1 = b1 ∧ v e1.1 = bin) := by
      dsimp [b1]; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨rfl, (hS_has_bin e1 he1S).resolve_left h⟩
    have hb1_ne_bin : b1 ≠ bin := by
      rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => huv e1.1 (h1.trans (h2.trans h).symm)
      · exact fun h => huv e1.1 ((h1.trans h).trans h2.symm)
    have hb1_ne_bout : b1 ≠ bout := by
      have hno := hS_no_bout e1 he1S
      rcases he1_ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hno.2
      · exact h1 ▸ hno.1
    have hinc_b1_sub : inc b1 ⊆ inc (u e1.1) ∩ inc (v e1.1) := by
      intro e' he'
      have he'C : LG.connectedComponentMk e' = C :=
        hinc_in_C e1 e' (by rcases he1_ends with ⟨_, h2⟩ | ⟨h1, _⟩
                            · exact mem_union_right _ (h2.symm ▸ he')
                            · exact mem_union_left _ (h1.symm ▸ he'))
      have he'S : (⟨e', he'C⟩ : VH) ∈ S := by
        by_cases hEq : e' = e1.1
        · exact (Subtype.ext hEq : (⟨e', he'C⟩ : VH) = e1) ▸ he1S
        · have hadj : GH.Adj e1 ⟨e', he'C⟩ := by
            refine ⟨Ne.symm hEq, ?_⟩
            rcases (mem_filter.mp he').2 with h | h <;>
              rcases he1_ends with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr (Or.inl (h2.trans h.symm)))
            · exact Or.inl (h1.trans h.symm)
            · exact Or.inr (Or.inr (Or.inr (h2.trans h.symm)))
            · exact Or.inr (Or.inl (h1.trans h.symm))
          have hne_w : (⟨e', he'C⟩ : VH) ≠ w := fun h => by
            have he'w : e' = w.1 := congrArg Subtype.val h
            rw [he'w] at he'
            rcases (mem_filter.mp he').2 with h1 | h1 <;>
              rcases hw_ends with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
            · exact hb1_ne_bout (h1.symm.trans hw1)
            · exact hb1_ne_bin (h1.symm.trans hw1)
            · exact hb1_ne_bin (h1.symm.trans hw2)
            · exact hb1_ne_bout (h1.symm.trans hw2)
          exact hblk.2.2.2.1 e1 he1S ⟨e', he'C⟩ hadj hne_w
      have hbin' : e' ∈ inc bin := mem_filter.mpr ⟨mem_univ _, hS_has_bin ⟨e', he'C⟩ he'S⟩
      rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact mem_inter.mpr ⟨hbin', he'⟩
      · rw [h1, h2]; exact mem_inter.mpr ⟨he', hbin'⟩
    have h2le : 2 ≤ (inc b1).card := by
      have h1 : (inc (u e1.1)).card + (K (u e1.1)).card = 6 := (heq_all e1).1
      have h2 : (inc (v e1.1)).card + (K (v e1.1)).card = 6 := (heq_all e1).2.1
      rcases he1_ends with ⟨_, h2'⟩ | ⟨h1', _⟩
      · rw [h2'] at h2; have := hK4 b1; omega
      · rw [h1'] at h1; have := hK4 b1; omega
    have hle1 := card_le_card hinc_b1_sub
    have h1eq : (inc (u e1.1) ∩ inc (v e1.1)).card = 1 := (heq_all e1).2.2.1
    omega
  rcases hGB_K_or_odd with hcl | ⟨hreg2, _⟩
  · exact hGB_clique hcl
  · have hnbw : (GB.neighborFinset wB).card = 2 := by
      rw [card_neighborFinset_eq_degree, hreg2 wB]
    obtain ⟨x1, x2, hx12, hpair_w⟩ := card_eq_two.mp hnbw
    have hwx1 : GB.Adj wB x1 := (GB.mem_neighborFinset wB x1).mp (hpair_w ▸ mem_insert_self _ _)
    have hwx2 : GB.Adj wB x2 :=
      (GB.mem_neighborFinset wB x2).mp (hpair_w ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hx12_adj : GB.Adj x1 x2
    · have hclosed : ∀ a ∈ ({wB, x1, x2} : Finset {x : VH // x ∈ (Bset : Set VH)}),
          ∀ b, GB.Adj a b → b ∈ ({wB, x1, x2} : Finset {x : VH // x ∈ (Bset : Set VH)}) := by
        intro a ha b hab
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with haw | hax1 | hax2
        · rw [haw] at hab
          have hb_in : b ∈ ({x1, x2} : Finset _) :=
            hpair_w ▸ (GB.mem_neighborFinset wB b).mpr hab
          rcases mem_insert.mp hb_in with rfl | hb'
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · rw [mem_singleton.mp hb']
            exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · rw [hax1] at hab
          have hnb1 : ({wB, x2} : Finset _) = GB.neighborFinset x1 := by
            refine eq_of_subset_of_card_le ?_ ?_
            · intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact (GB.mem_neighborFinset x1 wB).mpr hwx1.symm
              · rw [mem_singleton.mp hz']; exact (GB.mem_neighborFinset x1 x2).mpr hx12_adj
            · rw [card_neighborFinset_eq_degree, hreg2 x1, card_pair hwx2.ne]
          have hb_in := hnb1.symm ▸ (GB.mem_neighborFinset x1 b).mpr hab
          rcases mem_insert.mp hb_in with rfl | hb'
          · exact mem_insert_self _ _
          · rw [mem_singleton.mp hb']
            exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · rw [hax2] at hab
          have hnb2 : ({wB, x1} : Finset _) = GB.neighborFinset x2 := by
            refine eq_of_subset_of_card_le ?_ ?_
            · intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact (GB.mem_neighborFinset x2 wB).mpr hwx2.symm
              · rw [mem_singleton.mp hz']; exact (GB.mem_neighborFinset x2 x1).mpr hx12_adj.symm
            · rw [card_neighborFinset_eq_degree, hreg2 x2, card_pair hwx1.ne]
          have hb_in := hnb2.symm ▸ (GB.mem_neighborFinset x2 b).mpr hab
          rcases mem_insert.mp hb_in with rfl | hb'
          · exact mem_insert_self _ _
          · rw [mem_singleton.mp hb']; exact mem_insert_of_mem (mem_insert_self _ _)
      have hall3 : ∀ z : {x : VH // x ∈ (Bset : Set VH)}, z ∈ ({wB, x1, x2} : Finset _) := by
        intro z; obtain ⟨p⟩ := hGB_2c.1 wB z
        have hw : ∀ {a b : {x : VH // x ∈ (Bset : Set VH)}} (q : GB.Walk a b),
            a ∈ ({wB, x1, x2} : Finset _) → b ∈ ({wB, x1, x2} : Finset _) := by
          intro a b q; induction q with
          | nil => exact id
          | cons hab _ ih => intro ha; exact ih (hclosed _ ha _ hab)
        exact hw p (mem_insert_self _ _)
      apply hGB_clique; intro a b hab
      have ha := hall3 a; have hb := hall3 b
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hwx1
      · exact hwx2
      · exact hwx1.symm
      · exact absurd rfl hab
      · exact hx12_adj
      · exact hwx2.symm
      · exact hx12_adj.symm
      · exact absurd rfl hab
    · have hx1S : x1.1 ∈ S := by
        rcases mem_union.mp (mem_coe.mp x1.2) with h | h
        · exact h
        · exact absurd (Subtype.ext (mem_singleton.mp h)) hwx1.ne.symm
      have hx2S : x2.1 ∈ S := by
        rcases mem_union.mp (mem_coe.mp x2.2) with h | h
        · exact h
        · exact absurd (Subtype.ext (mem_singleton.mp h)) hwx2.ne.symm
      have hn13 : ¬ LG.Adj x1.1.1 eout.1 := fun hadj =>
        heout_not (mem_union_left _ (hblk.2.2.2.1 x1.1 hx1S eout hadj
          (fun h => heout_not (mem_union_right _ (mem_singleton.mpr h)))))
      have hn23 : ¬ LG.Adj x2.1.1 eout.1 := fun hadj =>
        heout_not (mem_union_left _ (hblk.2.2.2.1 x2.1 hx2S eout hadj
          (fun h => heout_not (mem_union_right _ (mem_singleton.mpr h)))))
      have hne12 : x1.1.1 ≠ x2.1.1 := fun h => hx12 (Subtype.ext (Subtype.ext h))
      have hne13 : x1.1.1 ≠ eout.1 := fun h =>
        heout_not (mem_union_left _ (Subtype.ext h ▸ hx1S))
      have hne23 : x2.1.1 ≠ eout.1 := fun h =>
        heout_not (mem_union_left _ (Subtype.ext h ▸ hx2S))
      have hshare : ∀ {p q : E}, p ≠ q →
          ((u p = u w.1 ∨ v p = u w.1) ∧ (u q = u w.1 ∨ v q = u w.1)) ∨
          ((u p = v w.1 ∨ v p = v w.1) ∧ (u q = v w.1 ∨ v q = v w.1)) → LG.Adj p q := by
        intro p q hpq hor
        refine ⟨hpq, ?_⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inl (h1.trans h2.symm))
        · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
        · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inl (h1.trans h2.symm))
        · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
        · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
      have hm1 : (u x1.1.1 = u w.1 ∨ v x1.1.1 = u w.1) ∨
          (u x1.1.1 = v w.1 ∨ v x1.1.1 = v w.1) := by
        rcases hwx1.2 with h | h | h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      have hm2 : (u x2.1.1 = u w.1 ∨ v x2.1.1 = u w.1) ∨
          (u x2.1.1 = v w.1 ∨ v x2.1.1 = v w.1) := by
        rcases hwx2.2 with h | h | h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      have hm3 : (u eout.1 = u w.1 ∨ v eout.1 = u w.1) ∨
          (u eout.1 = v w.1 ∨ v eout.1 = v w.1) := by
        rcases hw_eout.2 with h | h | h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      rcases hm1 with h1u | h1v <;> rcases hm2 with h2u | h2v <;> rcases hm3 with h3u | h3v
      · exact hx12_adj (hshare hne12 (Or.inl ⟨h1u, h2u⟩))
      · exact hx12_adj (hshare hne12 (Or.inl ⟨h1u, h2u⟩))
      · exact hn13 (hshare hne13 (Or.inl ⟨h1u, h3u⟩))
      · exact hn23 (hshare hne23 (Or.inr ⟨h2v, h3v⟩))
      · exact hn23 (hshare hne23 (Or.inl ⟨h2u, h3u⟩))
      · exact hn13 (hshare hne13 (Or.inr ⟨h1v, h3v⟩))
      · exact hx12_adj (hshare hne12 (Or.inr ⟨h1v, h2v⟩))
      · exact hx12_adj (hshare hne12 (Or.inr ⟨h1v, h2v⟩))

-- Harb Lemma 5.1(a): local bin-completion when every bin has ≤ 4 precolored crossing paths
-- and deg_local(b) + |K b| ≤ 6!
private lemma bin_completion_a {B E : Type*} [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (u v : E → B) (huv : ∀ e, u e ≠ v e)
    (K : B → Finset (Fin 10)) (hK4 : ∀ b, (K b).card ≤ 4)
    (hdeg6 : ∀ b, (univ.filter (fun e : E => u e = b ∨ v e = b)).card + (K b).card ≤ 6) :
    ∃ col : E → Fin 10,
      (∀ e, col e ∉ K (u e) ∧ col e ∉ K (v e)) ∧
      ∀ e1 e2, e1 ≠ e2 →
        (u e1 = u e2 ∨ u e1 = v e2 ∨ v e1 = u e2 ∨ v e1 = v e2) → col e1 ≠ col e2 := by
  let LG := binLineGraph u v
  let inc := binInc u v
  let L : E → Finset (Fin 10) := fun e => univ \ (K (u e) ∪ K (v e))
  have hdeg_le_L : ∀ e : E, LG.degree e ≤ (L e).card ∧
      (LG.degree e = (L e).card →
        (inc (u e)).card + (K (u e)).card = 6 ∧
        (inc (v e)).card + (K (v e)).card = 6 ∧
        (inc (u e) ∩ inc (v e)).card = 1 ∧
        Disjoint (K (u e)) (K (v e))) := by
    intro e
    have he_in : e ∈ inc (u e) ∪ inc (v e) :=
      mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩)
    have he_inter : e ∈ inc (u e) ∩ inc (v e) :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩,
        mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
    have hmult : 1 ≤ (inc (u e) ∩ inc (v e)).card := card_pos.mpr ⟨e, he_inter⟩
    have hdeg_eq : LG.degree e =
        (inc (u e)).card + (inc (v e)).card - (inc (u e) ∩ inc (v e)).card - 1 := by
      rw [← card_neighborFinset_eq_degree, binLineGraph_neighborFinset]
      change ((inc (u e) ∪ inc (v e)).erase e).card = _
      rw [card_erase_of_mem he_in]
      have hu_add := card_union_add_card_inter (inc (u e)) (inc (v e))
      omega
    have hL_eq : (L e).card =
        10 - (K (u e)).card - (K (v e)).card + (K (u e) ∩ K (v e)).card := by
      dsimp [L]
      have hs := card_sdiff_add_card_inter (univ : Finset (Fin 10)) (K (u e) ∪ K (v e))
      rw [univ_inter, card_univ, Fintype.card_fin] at hs
      have hu_k := card_union_add_card_inter (K (u e)) (K (v e))
      have hku4 := hK4 (u e); have hkv4 := hK4 (v e)
      have hki : (K (u e) ∩ K (v e)).card ≤ (K (u e)).card := card_le_card inter_subset_left
      omega
    have h6u : (inc (u e)).card + (K (u e)).card ≤ 6 := hdeg6 (u e)
    have h6v : (inc (v e)).card + (K (v e)).card ≤ 6 := hdeg6 (v e)
    have hku4 := hK4 (u e); have hkv4 := hK4 (v e)
    have hiu_le : (inc (u e) ∩ inc (v e)).card ≤ (inc (u e)).card := card_le_card inter_subset_left
    have hiv_le : (inc (u e) ∩ inc (v e)).card ≤ (inc (v e)).card := card_le_card inter_subset_right
    constructor
    · omega
    · intro heq
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
  have hcomp_col : ∀ C : LG.ConnectedComponent,
      ∃ colC : {e : E // LG.connectedComponentMk e = C} → Fin 10,
        IsListColoring (LG.induce {e : E | LG.connectedComponentMk e = C})
          (fun e => L e.1) colC := by
    intro C
    by_contra hnotC
    let VH := {e : E // LG.connectedComponentMk e = C}
    let GH := LG.induce {e : E | LG.connectedComponentMk e = C}
    have hGH_conn : GH.Connected := by
      obtain ⟨e0, he0⟩ := C.exists_rep
      have : Nonempty VH := ⟨⟨e0, he0⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := ConnectedComponent.eq.mp (a.2.trans b.2.symm)
      have hlift : ∀ z ∈ w.support, LG.connectedComponentMk z = C := fun z hz =>
        (ConnectedComponent.eq.mpr ⟨w.takeUntil z hz⟩).symm.trans a.2
      exact ⟨w.induce {e : E | LG.connectedComponentMk e = C} hlift⟩
    have hGH_deg : ∀ e : VH, GH.degree e = LG.degree e.1 := by
      intro e
      rw [induce_degree_eq_card_filter, ← card_neighborFinset_eq_degree]
      congr 1; apply filter_true_of_mem
      intro e' he'
      have hadj : LG.Adj e.1 e' := (LG.mem_neighborFinset e.1 e').mp he'
      exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans e.2
    have hL_GH : ∀ e : VH, GH.degree e ≤ (L e.1).card := fun e => by
      rw [hGH_deg e]; exact (hdeg_le_L e.1).1
    have htight : ∀ e : VH, LG.degree e.1 = (L e.1).card := by
      intro e; by_contra hne
      have hlt : GH.degree e < (L e.1).card := by
        rw [hGH_deg e]; exact lt_of_le_of_ne (hdeg_le_L e.1).1 hne
      exact hnotC (list_color_connected_of_surplus GH hGH_conn (fun x => L x.1) hL_GH e hlt)
    have heq_all : ∀ e : VH,
        (inc (u e.1)).card + (K (u e.1)).card = 6 ∧
        (inc (v e.1)).card + (K (v e.1)).card = 6 ∧
        (inc (u e.1) ∩ inc (v e.1)).card = 1 ∧
        Disjoint (K (u e.1)) (K (v e.1)) := fun e => (hdeg_le_L e.1).2 (htight e)
    have hdeg2_GH : ∀ e : VH, 2 ≤ GH.degree e := by
      intro e
      have ht := heq_all e
      have hu2 : 2 ≤ (inc (u e.1)).card := by have := hK4 (u e.1); omega
      have hv2 : 2 ≤ (inc (v e.1)).card := by have := hK4 (v e.1); omega
      have he_in : e.1 ∈ inc (u e.1) ∪ inc (v e.1) :=
        mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩)
      have hdeg_eq : LG.degree e.1 =
          (inc (u e.1)).card + (inc (v e.1)).card - (inc (u e.1) ∩ inc (v e.1)).card - 1 := by
        rw [← card_neighborFinset_eq_degree, binLineGraph_neighborFinset]
        change ((inc (u e.1) ∪ inc (v e.1)).erase e.1).card = _
        rw [card_erase_of_mem he_in]
        have := card_union_add_card_inter (inc (u e.1)) (inc (v e.1)); omega
      rw [hGH_deg e]; omega
    have hinc_in_C : ∀ (e : VH) (e' : E), e' ∈ inc (u e.1) ∪ inc (v e.1) →
        LG.connectedComponentMk e' = C := by
      intro e e' he'
      by_cases hEq : e' = e.1
      · exact hEq ▸ e.2
      · have hadj : LG.Adj e.1 e' := by
          rw [← LG.mem_neighborFinset, binLineGraph_neighborFinset]
          exact mem_erase.mpr ⟨hEq, he'⟩
        exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans e.2
    by_cases h2c : IsTwoConn GH
    · obtain ⟨_, hL_const, hK_or_odd⟩ :=
        two_connected_list_color GH h2c (fun e => L e.1) hL_GH hnotC
      rcases hK_or_odd with hclique | ⟨hreg2, hodd⟩
      · exact bin_comp_clique u v huv K hK4 C hGH_conn htight heq_all hinc_in_C hL_const hclique
      · exact bin_comp_odd_cycle u v K hK4 hdeg6 C hGH_conn hGH_deg htight heq_all
          hL_const hreg2 hodd
    · have hcut : ∃ w : VH, ¬ (GH.induce {x : VH | x ≠ w}).Connected := by
        by_contra hall; push Not at hall; exact h2c ⟨hGH_conn, hall⟩
      exact bin_comp_cut_vertex u v huv K hK4 C hGH_conn hL_GH heq_all hdeg2_GH hinc_in_C
        hnotC hcut
  let col : E → Fin 10 := fun e =>
    (hcomp_col (LG.connectedComponentMk e)).choose ⟨e, rfl⟩
  refine ⟨col, ?_, ?_⟩
  · intro e
    have hm := (hcomp_col (LG.connectedComponentMk e)).choose_spec.1 ⟨e, rfl⟩
    dsimp [L] at hm
    have hnot := (mem_sdiff.mp hm).2
    exact ⟨fun h => hnot (mem_union_left _ h), fun h => hnot (mem_union_right _ h)⟩
  · intro e1 e2 hne hor
    have hadj : LG.Adj e1 e2 := ⟨hne, hor⟩
    have hCeq : LG.connectedComponentMk e1 = LG.connectedComponentMk e2 :=
      ConnectedComponent.eq.mpr hadj.reachable
    let C := LG.connectedComponentMk e1
    have hspec := (hcomp_col C).choose_spec.2
    have hcomp_eq : ∀ {C1 C2 : LG.ConnectedComponent} (h : C1 = C2) (e : E)
        (he1 : LG.connectedComponentMk e = C1),
        (hcomp_col C1).choose ⟨e, he1⟩ = (hcomp_col C2).choose ⟨e, he1.trans h⟩ := by
      rintro C1 _ rfl _ _; rfl
    have h1 : col e1 = (hcomp_col C).choose ⟨e1, rfl⟩ := rfl
    have h2 : col e2 = (hcomp_col C).choose ⟨e2, hCeq.symm⟩ := hcomp_eq hCeq.symm e2 rfl
    rw [h1, h2]
    exact hspec ⟨e1, rfl⟩ ⟨e2, hCeq.symm⟩ hadj

-- Harb Lemma 5.1(b): local bin-completion when there are ≤ 6 crossing paths total
-- with pairwise distinct colors in `Fin 10`!
private lemma bin_completion_b {B E_loc E_cross : Type*}
    [Fintype B] [DecidableEq B] [Fintype E_loc] [DecidableEq E_loc]
    [Fintype E_cross] [DecidableEq E_cross]
    (uL vL : E_loc → B) (huvL : ∀ e, uL e ≠ vL e)
    (uC : E_cross → B) (colC : E_cross → Fin 10)
    (hcross6 : Fintype.card E_cross ≤ 6) (hcross_inj : Function.Injective colC)
    (hdeg6 : ∀ b : B,
      (univ.filter (fun e : E_loc => uL e = b ∨ vL e = b)).card +
      (univ.filter (fun c : E_cross => uC c = b)).card ≤ 6) :
    ∃ colL : E_loc → Fin 10,
      (∀ e : E_loc, ∀ c : E_cross, (uL e = uC c ∨ vL e = uC c) → colL e ≠ colC c) ∧
      ∀ e1 e2 : E_loc, e1 ≠ e2 →
        (uL e1 = uL e2 ∨ uL e1 = vL e2 ∨ vL e1 = uL e2 ∨ vL e1 = vL e2) → colL e1 ≠ colL e2 := by
  let u' : E_loc ⊕ E_cross → Option B := Sum.elim (fun e => some (uL e)) (fun c => some (uC c))
  let v' : E_loc ⊕ E_cross → Option B := Sum.elim (fun e => some (vL e)) (fun _ => none)
  have huv' : ∀ e, u' e ≠ v' e := by
    rintro (e | c)
    · exact fun h => huvL e (Option.some.inj h)
    · exact Option.some_ne_none _
  have hdeg' : ∀ b' : Option B,
      (univ.filter (fun e : E_loc ⊕ E_cross => u' e = b' ∨ v' e = b')).card +
      (∅ : Finset (Fin 10)).card ≤ 6 := by
    intro b'; rw [card_empty, add_zero]
    cases b' with
    | none =>
      have hsub : (univ.filter (fun e : E_loc ⊕ E_cross => u' e = none ∨ v' e = none)) ⊆
          univ.image Sum.inr := by
        intro e he
        rcases e with el | ec
        · rcases (mem_filter.mp he).2 with h | h <;> exact absurd h (Option.some_ne_none _)
        · exact mem_image.mpr ⟨ec, mem_univ _, rfl⟩
      exact le_trans (card_le_card hsub) (le_trans card_image_le (by rw [card_univ]; exact hcross6))
    | some b =>
      have hsplit : (univ.filter (fun e : E_loc ⊕ E_cross => u' e = some b ∨ v' e = some b)) =
          ((univ.filter (fun e : E_loc => uL e = b ∨ vL e = b)).image Sum.inl) ∪
          ((univ.filter (fun c : E_cross => uC c = b)).image Sum.inr) := by
        ext e; simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
        cases e with
        | inl el =>
          simp only [u', v', Sum.elim_inl, Option.some.injEq, Sum.inl.injEq,
            exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
        | inr ec =>
          simp only [u', v', Sum.elim_inr, Option.some.injEq, reduceCtorEq, or_false,
            and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
      rw [hsplit]
      have hdisj : Disjoint ((univ.filter (fun e : E_loc => uL e = b ∨ vL e = b)).image Sum.inl)
          ((univ.filter (fun c : E_cross => uC c = b)).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
      rw [card_union_of_disjoint hdisj,
        card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective]
      exact hdeg6 b
  obtain ⟨col', _, hcol'adj⟩ :=
    bin_completion_a u' v' huv' (fun _ => ∅) (fun _ => by simp) hdeg'
  let fC : E_cross → Fin 10 := fun c => col' (Sum.inr c)
  have hfC_inj : Function.Injective fC := by
    intro c1 c2 hEq; by_contra hne
    exact hcol'adj (Sum.inr c1) (Sum.inr c2) (fun h => hne (Sum.inr.inj h))
      (Or.inr (Or.inr (Or.inr rfl))) hEq
  -- Build a permutation σ : Fin 10 ≃ Fin 10 with σ (fC c) = colC c for all c!
  let A : Finset (Fin 10) := univ.image fC
  let B0 : Finset (Fin 10) := univ.image colC
  have hAB_card : A.card = B0.card := by
    rw [card_image_of_injective _ hfC_inj, card_image_of_injective _ hcross_inj]
  have hcomp_card : (univ \ A).card = (univ \ B0).card := by
    have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 10)) A
    have h2 := card_sdiff_add_card_inter (univ : Finset (Fin 10)) B0
    rw [univ_inter] at h1 h2; omega
  let e_rest : ↥(univ \ A) ≃ ↥(univ \ B0) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp_card)
  let σ : Fin 10 → Fin 10 := fun k =>
    if h : k ∈ A then colC (mem_image.mp h).choose
    else (e_rest ⟨k, mem_sdiff.mpr ⟨mem_univ k, h⟩⟩).1
  have hσ_eq : ∀ c : E_cross, σ (fC c) = colC c := by
    intro c
    have hm : fC c ∈ A := mem_image.mpr ⟨c, mem_univ _, rfl⟩
    dsimp [σ]; simp only [hm, dite_true]
    have hch := (mem_image.mp hm).choose_spec.2
    rw [hfC_inj hch]
  have hσ_inj : Function.Injective σ := by
    intro k1 k2 hEq
    dsimp [σ] at hEq
    by_cases h1 : k1 ∈ A <;> by_cases h2 : k2 ∈ A
    · simp only [h1, dite_true, h2] at hEq
      have hc := hcross_inj hEq
      have h1s := (mem_image.mp h1).choose_spec.2
      have h2s := (mem_image.mp h2).choose_spec.2
      rw [← h1s, ← h2s, hc]
    · simp only [h1, dite_true, h2, dite_false] at hEq
      have hmemB : colC (mem_image.mp h1).choose ∈ B0 := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      have hnotB := (mem_sdiff.mp (e_rest ⟨k2, mem_sdiff.mpr ⟨mem_univ k2, h2⟩⟩).2).2
      exact absurd (hEq ▸ hmemB) hnotB
    · simp only [h1, dite_false, h2, dite_true] at hEq
      have hmemB : colC (mem_image.mp h2).choose ∈ B0 := mem_image.mpr ⟨_, mem_univ _, rfl⟩
      have hnotB := (mem_sdiff.mp (e_rest ⟨k1, mem_sdiff.mpr ⟨mem_univ k1, h1⟩⟩).2).2
      exact absurd (hEq.symm ▸ hmemB) hnotB
    · simp only [h1, dite_false, h2] at hEq
      have hsub := e_rest.injective (Subtype.ext hEq)
      exact congrArg Subtype.val hsub
  refine ⟨fun e => σ (col' (Sum.inl e)), ?_, ?_⟩
  · intro e c hor
    rw [← hσ_eq c]
    intro hEq
    have hcolEq := hσ_inj hEq
    exact hcol'adj (Sum.inl e) (Sum.inr c) (fun h => by cases h)
      (by rcases hor with h | h
          · exact Or.inl (congrArg some h)
          · exact Or.inr (Or.inr (Or.inl (congrArg some h)))) hcolEq
  · intro e1 e2 hne hor hEq
    exact hcol'adj (Sum.inl e1) (Sum.inl e2) (fun h => hne (Sum.inl.inj h))
      (by rcases hor with h | h | h | h
          · exact Or.inl (congrArg some h)
          · exact Or.inr (Or.inl (congrArg some h))
          · exact Or.inr (Or.inr (Or.inl (congrArg some h)))
          · exact Or.inr (Or.inr (Or.inr (congrArg some h)))) (hσ_inj hEq)

/-! ### Part 5: Tree 10-Coloring Recursion (Harb Theorem 5.2) & `BR.solution` -/

-- Leaf-bin distinctness implies color-class capacity bound on the incident leaf edge!
private lemma leaf_edge_color_cap {V P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq P]
    {T : SimpleGraph V} (hT : T.IsTree) {v w : V} (hv : T.degree v = 1) (hvw : T.Adj v w)
    (u : Sym2 V → ℕ) (s t : P → V) (_hst : ∀ f, s f ≠ t f)
    (binId : V → P → ℕ) (col : P → Fin 10)
    (hbin_lt : ∀ f, (s f = v ∨ t f = v) → binId v f < u s(v, w))
    (hbin_col : ∀ f1 f2, f1 ≠ f2 → (s f1 = v ∨ t f1 = v) → (s f2 = v ∨ t f2 = v) →
      binId v f1 = binId v f2 → col f1 ≠ col f2)
    (c : Fin 10) :
    (univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f) ∧ col f = c)).card ≤ u s(v, w) := by
  let S := univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f) ∧ col f = c)
  have hmap : S.image (binId v) ⊆ Finset.range (u s(v, w)) := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    obtain ⟨huse, _⟩ := (mem_filter.mp hf).2
    have hend : s f = v ∨ t f = v := by
      by_contra hno; push Not at hno
      exact (usesTree_of_leaf_incident hT hvw hv).2.1 (s f) (t f) hno.1 hno.2 huse
    exact mem_range.mpr (hbin_lt f hend)
  have hinj : Set.InjOn (binId v) (S : Set P) := by
    intro f1 hf1 f2 hf2 hEq
    obtain ⟨huse1, hcol1⟩ := (mem_filter.mp (mem_coe.mp hf1)).2
    obtain ⟨huse2, hcol2⟩ := (mem_filter.mp (mem_coe.mp hf2)).2
    have he1 : s f1 = v ∨ t f1 = v := by
      by_contra hno; push Not at hno
      exact (usesTree_of_leaf_incident hT hvw hv).2.1 (s f1) (t f1) hno.1 hno.2 huse1
    have he2 : s f2 = v ∨ t f2 = v := by
      by_contra hno; push Not at hno
      exact (usesTree_of_leaf_incident hT hvw hv).2.1 (s f2) (t f2) hno.1 hno.2 huse2
    by_contra hne
    exact hbin_col f1 f2 hne he1 he2 hEq (hcol1.trans hcol2.symm)
  rw [← card_image_of_injOn hinj]
  exact le_trans (card_le_card hmap) (by rw [card_range])

-- In a tree, the unique path length equals graph distance!
private lemma uniquePath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) : (uniquePath hT a b).length = T.dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a b
    have hEq : p.toPath.1 = uniquePath hT a b := uniquePath_eq_of_isPath hT p.toPath.2
    rw [← hEq, ← hp]
    exact Walk.length_bypass_le_length p
  · exact SimpleGraph.dist_le (uniquePath hT a b)

-- In any tree with ≥ 2 internal vertices, some internal vertex `v` has a unique internal
-- neighbor `w` and all its other neighbors are leaves!
private lemma tree_farthest_internal {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (h2 : 2 ≤ (univ.filter (fun v : V => 2 ≤ T.degree v)).card) :
    ∃ v w : V, T.Adj v w ∧ 2 ≤ T.degree v ∧ 2 ≤ T.degree w ∧
      ∀ a : V, T.Adj v a → a ≠ w → T.degree a = 1 := by
  let IntV : Finset V := univ.filter (fun v => 2 ≤ T.degree v)
  have hInt2 : 2 ≤ IntV.card := h2
  have hInt_ne : IntV.Nonempty := card_pos.mp (by omega)
  have ⟨r, hrI⟩ := hInt_ne
  obtain ⟨v, hvI, hv_max⟩ := exists_max_image IntV (fun u => T.dist r u) hInt_ne
  have hvr : v ≠ r := by
    obtain ⟨u, hu_er⟩ := card_pos.mp (by rw [card_erase_of_mem hrI]; omega :
      0 < (IntV.erase r).card)
    obtain ⟨hur, huI⟩ := mem_erase.mp hu_er
    have hpos : 0 < T.dist r u := hT.connected.pos_dist_of_ne hur.symm
    have hle := hv_max u huI
    intro hEq; rw [hEq, SimpleGraph.dist_self] at hle; omega
  let p := uniquePath hT r v
  have hp_isP : p.IsPath := uniquePath_isPath hT r v
  have hrev_isP : p.reverse.IsPath := hp_isP.reverse
  cases hrev : p.reverse with
  | nil => exact absurd rfl hvr
  | cons hvw q =>
    rename_i w
    have hq_isP : q.IsPath := by
      have := hrev ▸ hrev_isP; exact this.of_cons
    have hv_not_q : v ∉ q.support := by
      have hnd := (hrev ▸ hrev_isP).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hw_int : 2 ≤ T.degree w := by
      by_cases hwr : w = r
      · exact hwr ▸ (mem_filter.mp hrI).2
      · cases hq : q with
        | nil => exact absurd rfl hwr
        | @cons _ x _ hwx q' =>
          have hxv : x ≠ v := fun h => hv_not_q (hq ▸ by
            rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ Walk.start_mem_support q'))
          have hsub : ({v, x} : Finset V) ⊆ T.neighborFinset w := by
            intro z hz; rcases mem_insert.mp hz with hzv | hz'
            · rw [hzv]; exact (T.mem_neighborFinset w v).mpr hvw.symm
            · rw [mem_singleton.mp hz']; exact (T.mem_neighborFinset w x).mpr hwx
          rw [← card_neighborFinset_eq_degree]
          exact le_trans (by rw [card_pair hxv.symm]) (card_le_card hsub)
    refine ⟨v, w, hvw, (mem_filter.mp hvI).2, hw_int, ?_⟩
    intro a hva haw
    have ha_not_rev : a ∉ p.reverse.support := by
      rw [hrev, Walk.support_cons, List.mem_cons]
      rintro (hav_eq | haq)
      · exact hva.ne hav_eq.symm
      · -- Path v - w - ... - a has length ≥ 2, contradicting uniqueness with edge v - a!
        let p2 : T.Walk v a := Walk.cons hvw (q.takeUntil a haq)
        have hp2_isP : p2.IsPath := by
          refine Walk.IsPath.cons (hq_isP.takeUntil haq) ?_
          intro hv_in; exact hv_not_q (Walk.support_takeUntil_subset_support q haq hv_in)
        have hp1_isP : (Walk.cons hva Walk.nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hva.ne])
        have hEq : p2 = Walk.cons hva Walk.nil :=
          (uniquePath_eq_of_isPath hT hp2_isP).trans (uniquePath_eq_of_isPath hT hp1_isP).symm
        have hlen := congrArg Walk.length hEq
        simp only [p2, Walk.length_cons, Walk.length_nil] at hlen
        have hq0 : (q.takeUntil a haq).length = 0 := by omega
        have hwa : w = a := Walk.eq_of_length_eq_zero hq0
        exact haw hwa.symm
    have hpa_isP : (Walk.cons hva.symm p.reverse).IsPath :=
      Walk.IsPath.cons hrev_isP ha_not_rev
    have hdist_a : T.dist r a = T.dist r v + 1 := by
      rw [SimpleGraph.dist_comm (u := r) (v := a), SimpleGraph.dist_comm (u := r) (v := v),
        ← uniquePath_length_eq_dist hT a r, ← uniquePath_length_eq_dist hT v r]
      have h1 : uniquePath hT a r = Walk.cons hva.symm p.reverse :=
        (uniquePath_eq_of_isPath hT hpa_isP).symm
      have h2 : uniquePath hT v r = p.reverse :=
        (uniquePath_eq_of_isPath hT hrev_isP).symm
      rw [h1, h2, Walk.length_cons]
    have ha_not_int : a ∉ IntV := fun haI => by
      have hle := hv_max a haI; omega
    have ha_lt2 : T.degree a < 2 := by
      by_contra hge; push Not at hge
      exact ha_not_int (mem_filter.mpr ⟨mem_univ _, hge⟩)
    have ha_pos : 1 ≤ T.degree a := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v, (T.mem_neighborFinset a v).mpr hva.symm⟩
    omega

-- Contracting leaves `L = (T.neighborFinset v).erase w` into `v`: `T.induce {x | x ∉ L}` is a tree!
private lemma tree_delete_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hvw : T.Adj v w) (hv2 : 2 ≤ T.degree v)
    (hLleaf : ∀ a : V, T.Adj v a → a ≠ w → T.degree a = 1) :
    let L : Finset V := (T.neighborFinset v).erase w
    let T' : SimpleGraph {x : V // x ∉ L} := T.induce {x : V | x ∉ L}
    ∃ (hT' : T'.IsTree),
      T'.edgeFinset.card < T.edgeFinset.card ∧
      (∀ (hv : v ∉ L) (hw : w ∉ L), T'.degree ⟨v, hv⟩ = 1 ∧ T'.Adj ⟨v, hv⟩ ⟨w, hw⟩) ∧
      (∀ x : {x : V // x ∉ L}, x.1 ≠ v → T'.degree x = T.degree x.1) ∧
      (∀ x y : {x : V // x ∉ L}, (uniquePath hT' x y).length = (uniquePath hT x.1 y.1).length) ∧
      (∀ (e' : Sym2 {x : V // x ∉ L}), e' ∈ T'.edgeSet → ∀ x y : {x : V // x ∉ L},
        UsesTree T' e' x y ↔ UsesTree T (e'.map Subtype.val) x.1 y.1) ∧
      (∀ (a : V), a ∈ L → ∀ (hv : v ∉ L) (y : {x : V // x ∉ L}),
        (uniquePath hT a y.1).length = (uniquePath hT' ⟨v, hv⟩ y).length + 1 ∧
        ∀ (e' : Sym2 {x : V // x ∉ L}), e' ∈ T'.edgeSet →
          (UsesTree T (e'.map Subtype.val) a y.1 ↔ UsesTree T' e' ⟨v, hv⟩ y)) ∧
      (∀ a1 a2 : V, a1 ∈ L → a2 ∈ L → ∀ (e' : Sym2 {x : V // x ∉ L}),
        e' ∈ T'.edgeSet → ¬ UsesTree T (e'.map Subtype.val) a1 a2) := by
  intro L T'
  have hv_notL : v ∉ L := fun h => by
    have := (T.mem_neighborFinset v v).mp (mem_erase.mp h).2; exact this.ne rfl
  have hw_notL : w ∉ L := fun h => (mem_erase.mp h).1 rfl
  have hL_deg1 : ∀ a ∈ L, T.degree a = 1 ∧ T.Adj v a := fun a ha => by
    obtain ⟨haw, hnb⟩ := mem_erase.mp ha
    have hva := (T.mem_neighborFinset v a).mp hnb
    exact ⟨hLleaf a hva haw, hva⟩
  have hL_ne : L.Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ((T.mem_neighborFinset v w).mpr hvw), card_neighborFinset_eq_degree]
    omega
  -- Every walk in T between x, y ∉ L has its unique path avoiding L!
  have hpath_avoids : ∀ x y : {x : V // x ∉ L},
      ∀ z ∈ (uniquePath hT x.1 y.1).support, z ∉ L := by
    intro x y z hz hzL
    have hzx : x.1 ≠ z := fun h => x.2 (h ▸ hzL)
    have hzy : y.1 ≠ z := fun h => y.2 (h ▸ hzL)
    exact leaf_not_mem_path_support (hL_deg1 z hzL).2.symm (hL_deg1 z hzL).1 hzx hzy
      (uniquePath_isPath hT x.1 y.1) hz
  have hT'_conn : T'.Connected := by
    have : Nonempty {x : V // x ∉ L} := ⟨⟨v, hv_notL⟩⟩
    refine ⟨fun x y => ⟨(uniquePath hT x.1 y.1).induce {z | z ∉ L} (hpath_avoids x y)⟩⟩
  have hT'_acyc : T'.IsAcyclic :=
    hT.isAcyclic.comap (Embedding.induce {z : V | z ∉ L}).toHom Subtype.val_injective
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  -- For any x, y ∉ L, uniquePath hT' x y is the induced lift of uniquePath hT x.1 y.1!
  have hpath_eq : ∀ x y : {x : V // x ∉ L},
      uniquePath hT' x y = (uniquePath hT x.1 y.1).induce {z | z ∉ L} (hpath_avoids x y) := by
    intro x y
    refine (uniquePath_eq_of_isPath hT' ?_).symm
    have hmap_sup : ∀ {a b : V} (p : T.Walk a b) (hp : ∀ z ∈ p.support, z ∉ L),
        (p.induce {z | z ∉ L} hp).support.map Subtype.val = p.support := by
      intro a b p; induction p with
      | nil => intro _; rfl
      | cons _ p' ih => intro hp; simp only [Walk.induce_cons, Walk.support_cons, List.map_cons, ih]
    have hnd : ((uniquePath hT x.1 y.1).induce {z | z ∉ L} (hpath_avoids x y)).support.Nodup :=
      List.Nodup.of_map Subtype.val
        (by rw [hmap_sup]; exact (uniquePath_isPath hT x.1 y.1).support_nodup)
    exact Walk.IsPath.mk' hnd
  have hlen_eq : ∀ x y : {x : V // x ∉ L},
      (uniquePath hT' x y).length = (uniquePath hT x.1 y.1).length := fun x y => by
    rw [hpath_eq x y, Walk.length_induce]
  have hedges_lift : ∀ x y : {x : V // x ∉ L},
      (uniquePath hT' x y).edges.map (Sym2.map Subtype.val) = (uniquePath hT x.1 y.1).edges := by
    intro x y; rw [hpath_eq x y]
    have hgen : ∀ {a b : V} (p : T.Walk a b) (hp : ∀ z ∈ p.support, z ∉ L),
        (p.induce {z | z ∉ L} hp).edges.map (Sym2.map Subtype.val) = p.edges := by
      intro a b p; induction p with
      | nil => intro _; rfl
      | @cons a1 a2 _ ha12 p' ih =>
        intro hp; simp only [Walk.induce_cons, Walk.edges_cons, List.map_cons]
        congr 1; exact ih _
    exact hgen (uniquePath hT x.1 y.1) (hpath_avoids x y)
  have huses_eq : ∀ (e' : Sym2 {x : V // x ∉ L}), e' ∈ T'.edgeSet →
      ∀ x y : {x : V // x ∉ L}, UsesTree T' e' x y ↔ UsesTree T (e'.map Subtype.val) x.1 y.1 := by
    intro e' _ x y
    rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
      ← hedges_lift x y, List.mem_map]
    constructor
    · intro hm; exact ⟨e', hm, rfl⟩
    · rintro ⟨e0, he0, hEq⟩
      have hinj : Function.Injective (Sym2.map (Subtype.val : {x : V // x ∉ L} → V)) :=
        Sym2.map.injective Subtype.val_injective
      exact hinj hEq ▸ he0
  -- Edge count strictly decreases (some a ∈ L gives edge s(a, v) ∉ image of T'.edgeFinset)!
  have hcard_lt : T'.edgeFinset.card < T.edgeFinset.card := by
    have hinj : Function.Injective (Sym2.map (Subtype.val : {x : V // x ∉ L} → V)) :=
      Sym2.map.injective Subtype.val_injective
    have hsub : T'.edgeFinset.image (Sym2.map Subtype.val) ⊆ T.edgeFinset := by
      intro e he
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      obtain ⟨x, y⟩ := e'
      rw [mem_edgeFinset] at he' ⊢; exact he'
    obtain ⟨a, haL⟩ := hL_ne
    have hav_in : s(a, v) ∈ T.edgeFinset := mem_edgeFinset.mpr (hL_deg1 a haL).2.symm
    have hav_not : s(a, v) ∉ T'.edgeFinset.image (Sym2.map Subtype.val) := by
      intro hm; obtain ⟨e', _, hEq⟩ := mem_image.mp hm
      obtain ⟨x, y⟩ := e'
      change s(x.1, y.1) = s(a, v) at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact x.2 (hx ▸ haL)
      · exact y.2 (hy ▸ haL)
    rw [← card_image_of_injective T'.edgeFinset hinj]
    exact card_lt_card ⟨hsub, fun hle => hav_not (hle hav_in)⟩
  -- For a ∈ L and y ∉ L: uniquePath hT a y.1 = .cons hav (uniquePath hT v y.1)!
  have hpath_leaf : ∀ (a : V) (haL : a ∈ L) (y : {x : V // x ∉ L}),
      uniquePath hT a y.1 = Walk.cons (hL_deg1 a haL).2.symm (uniquePath hT v y.1) := by
    intro a haL y
    refine (uniquePath_eq_of_isPath hT ?_).symm
    refine Walk.IsPath.cons (uniquePath_isPath hT v y.1) ?_
    intro ha_in; exact hpath_avoids ⟨v, hv_notL⟩ y a ha_in haL
  refine ⟨hT', hcard_lt, ?_, ?_, hlen_eq, huses_eq, ?_, ?_⟩
  · intro hv hw
    refine ⟨?_, hvw⟩
    have hnb : T'.neighborFinset ⟨v, hv⟩ = {⟨w, hw⟩} := by
      ext z; simp only [T'.mem_neighborFinset, mem_singleton]
      constructor
      · intro hvz
        apply Subtype.ext
        by_contra hzw
        exact z.2 (mem_erase.mpr ⟨hzw, (T.mem_neighborFinset v z.1).mpr hvz⟩)
      · intro rfl; exact hvw
    rw [← card_neighborFinset_eq_degree, hnb, card_singleton]
  · intro x hxv
    have hdeg : T'.degree x = ((T.neighborFinset x.1).filter (fun z => z ∉ L)).card := by
      convert induce_degree_eq_card_filter T {z : V | z ∉ L} x
    rw [hdeg, ← card_neighborFinset_eq_degree]
    congr 1; apply filter_true_of_mem
    intro z hz hzL
    have hxz : T.Adj x.1 z := (T.mem_neighborFinset x.1 z).mp hz
    have huniq := leaf_unique_neighbor (hL_deg1 z hzL).2.symm (hL_deg1 z hzL).1 x.1 hxz.symm
    exact hxv huniq
  · intro a haL hv y
    constructor
    · rw [hpath_leaf a haL y, Walk.length_cons, hlen_eq ⟨v, hv⟩ y]
    · intro e' he'
      rw [huses_eq e' he' ⟨v, hv⟩ y,
        usesTree_iff_mem_edges_uniquePath hT, usesTree_iff_mem_edges_uniquePath hT,
        hpath_leaf a haL y, Walk.edges_cons, List.mem_cons]
      have hne_e : e'.map Subtype.val ≠ s(a, v) := by
        obtain ⟨x1, x2⟩ := e'
        intro hEq; change s(x1.1, x2.1) = s(a, v) at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact x1.2 (hx ▸ haL)
        · exact x2.2 (hy ▸ haL)
      simp [hne_e]
  · intro a1 a2 ha1 ha2 e' _
    rw [usesTree_iff_mem_edges_uniquePath hT]
    by_cases h12 : a1 = a2
    · subst h12
      have : uniquePath hT a1 a1 = Walk.nil := (uniquePath_eq_of_isPath hT Walk.IsPath.nil).symm
      rw [this]; simp
    · have hp : uniquePath hT a1 a2 =
          Walk.cons (hL_deg1 a1 ha1).2.symm (Walk.cons (hL_deg1 a2 ha2).2 Walk.nil) := by
        refine (uniquePath_eq_of_isPath hT ?_).symm
        refine Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hL_deg1 a2 ha2).2.ne])) ?_
        simp [(hL_deg1 a1 ha1).2.ne.symm, h12]
      rw [hp, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      obtain ⟨x1, x2⟩ := e'
      change s(x1.1, x2.1) = s(a1, v) ∨ s(x1.1, x2.1) = s(v, a2) → False
      rintro (hEq | hEq)
      · rcases Sym2.eq_iff.mp hEq with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact x1.2 (hx ▸ ha1)
        · exact x2.2 (hy ▸ ha1)
      · rcases Sym2.eq_iff.mp hEq with ⟨_, hy⟩ | ⟨hx, _⟩
        · exact x2.2 (hy ▸ ha2)
        · exact x1.2 (hx ▸ ha2)

-- Reattaching a leaf `a` (neighbor `v`) to `w` (neighbor of `v`): preserves treehood & edge count!
private def reattachGraph {V : Type*} (T : SimpleGraph V) (a v w : V) : SimpleGraph V where
  Adj x y := (T.Adj x y ∧ s(x, y) ≠ s(a, v)) ∨ (s(x, y) = s(a, w) ∧ x ≠ y)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨by rwa [Sym2.eq_swap], h2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1.ne rfl
    · exact h2 rfl⟩

private lemma tree_reattach_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {a v w : V}
    (ha : T.degree a = 1) (hav : T.Adj a v) (hvw : T.Adj v w) (haw : a ≠ w) :
    let T' := reattachGraph T a v w
    ∃ (hT' : T'.IsTree),
      T'.edgeFinset.card = T.edgeFinset.card ∧
      T'.degree a = 1 ∧ T'.Adj a w ∧
      T'.degree v = T.degree v - 1 ∧
      T'.degree w = T.degree w + 1 ∧
      (∀ x : V, x ≠ a → x ≠ v → x ≠ w → T'.degree x = T.degree x) ∧
      (∀ x y : V, x ≠ a → y ≠ a →
        (uniquePath hT' x y).length = (uniquePath hT x y).length ∧
        (uniquePath hT' x y).edges = (uniquePath hT x y).edges) ∧
      (∀ y : V, y ≠ a →
        (UsesTree T s(v, w) a y →
          (uniquePath hT' a y).length + 1 = (uniquePath hT a y).length ∧
          ¬ UsesTree T' s(v, w) a y ∧
          ∀ e : Sym2 V, e ≠ s(a, v) → e ≠ s(a, w) → e ≠ s(v, w) →
            (UsesTree T' e a y ↔ UsesTree T e a y)) ∧
        (¬ UsesTree T s(v, w) a y →
          (uniquePath hT' a y).length = (uniquePath hT a y).length + 1 ∧
          UsesTree T' s(v, w) a y ∧
          ∀ e : Sym2 V, e ≠ s(a, v) → e ≠ s(a, w) → e ≠ s(v, w) →
            (UsesTree T' e a y ↔ UsesTree T e a y))) := by
  intro T'
  have hne_aw : ¬ T.Adj a w := fun h => hvw.ne.symm (leaf_unique_neighbor hav ha w h)
  have hT'_aw : T'.Adj a w := Or.inr ⟨rfl, haw⟩
  have hT'_vw : T'.Adj v w := Or.inl ⟨hvw, fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hav.ne.symm h1
    · exact haw h2.symm⟩
  -- Every walk in T between x ≠ a and y ≠ a avoids `a`, hence lifts unchanged to T'!
  have hlift_noa : ∀ {x y : V} (p : T.Walk x y), (∀ z ∈ p.support, z ≠ a) →
      ∃ p' : T'.Walk x y, p'.length = p.length ∧ p'.edges = p.edges ∧ p'.support = p.support := by
    intro x y p; induction p with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl, rfl⟩
    | @cons x1 x2 _ h12 p' ih =>
      intro hno
      have hx1a : x1 ≠ a := hno x1 (by simp)
      have hx2a : x2 ≠ a := hno x2 (by simp)
      have hne_e : s(x1, x2) ≠ s(a, v) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx1a h1
        · exact hx2a h2
      have h12' : T'.Adj x1 x2 := Or.inl ⟨h12, hne_e⟩
      obtain ⟨q', hql, hqe, hqs⟩ := ih (fun z hz => hno z (by simp [hz]))
      exact ⟨Walk.cons h12' q', by simp [hql], by simp [hqe], by simp [hqs]⟩
  have hT'_nb_a : T'.neighborFinset a = {w} := by
    ext z; rw [T'.mem_neighborFinset, mem_singleton]
    constructor
    · rintro (⟨haz, hne⟩ | ⟨heq, _⟩)
      · exfalso; have hzv := leaf_unique_neighbor hav ha z haz
        exact hne (by rw [hzv])
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd rfl haw
    · rintro rfl; exact hT'_aw
  have hT'_deg_a : T'.degree a = 1 := by
    rw [← card_neighborFinset_eq_degree, hT'_nb_a, card_singleton]
  have hT'_conn : T'.Connected := by
    have : Nonempty V := ⟨a⟩
    have hreach_w : ∀ x : V, T'.Reachable x w := by
      intro x
      by_cases hxa : x = a
      · exact hxa ▸ hT'_aw.reachable
      · have hno : ∀ z ∈ (uniquePath hT x w).support, z ≠ a := fun z hz hza =>
          leaf_not_mem_path_support hav ha hxa haw.symm (uniquePath_isPath hT x w) (hza ▸ hz)
        obtain ⟨q', _, _, _⟩ := hlift_noa (uniquePath hT x w) hno
        exact ⟨q'⟩
    exact ⟨fun x y => (hreach_w x).trans (hreach_w y).symm⟩
  have hT'_acyc : T'.IsAcyclic := by
    intro u c hc
    -- No cycle in T' can pass through degree-1 vertex `a`!
    have ha_not : a ∉ c.support := by
      intro ha_in
      -- Rotate cycle to start at a: every vertex of a cycle has degree ≥ 2!
      have hdeg2 : 2 ≤ T'.degree a := by
        let c' := c.rotate a ha_in
        have hc' : c'.IsCycle := hc.rotate ha_in
        have hlen3 : 3 ≤ c'.length := hc'.three_le_length
        cases hc1 : c' with
        | nil => rw [hc1] at hlen3; simp at hlen3
        | @cons _ b1 _ hab1 rest =>
          have hrev_c : c'.reverse.IsCycle := hc'.reverse
          cases hc2 : c'.reverse with
          | nil =>
            have h0 := congrArg Walk.length hc2
            simp only [Walk.length_reverse, Walk.length_nil] at h0; omega
          | @cons _ b2 _ hab2 rest2 =>
            have hb12 : b1 ≠ b2 := by
              -- In a cycle of length ≥ 3, first and last edges are distinct!
              have hnd : c'.edges.Nodup := hc'.edges_nodup
              have hlen_rest : 2 ≤ rest.length := by
                have := congrArg Walk.length hc1; simp only [Walk.length_cons] at this; omega
              have hlast : s(a, b2) ∈ rest.edges := by
                have he1 : s(a, b2) ∈ c'.reverse.edges := by rw [hc2]; simp
                rw [Walk.edges_reverse, List.mem_reverse, hc1, Walk.edges_cons,
                  List.mem_cons] at he1
                rcases he1 with hEq | hr
                · exfalso
                  have hfirst : c'.edges.head? = some s(a, b1) := by rw [hc1]; rfl
                  have hlast' : c'.edges.getLast? = some s(a, b2) := by
                    rw [← List.head?_reverse, ← Walk.edges_reverse, hc2]; simp
                  have hlen_e : 2 ≤ c'.edges.length := by rw [Walk.length_edges]; omega
                  cases he : c'.edges with
                  | nil => rw [he] at hlen_e; simp at hlen_e
                  | cons e0 es =>
                    cases es with
                    | nil => rw [he] at hlen_e; simp at hlen_e
                    | cons e1 es' =>
                      rw [he] at hnd hfirst hlast'
                      rw [List.nodup_cons] at hnd
                      have he0 : e0 = s(a, b1) := Option.some.inj (by simpa using hfirst)
                      have hmem_last : s(a, b2) ∈ e1 :: es' :=
                        List.mem_of_getLast? (show (e1 :: es').getLast? = some s(a, b2) by
                          simpa using hlast')
                      exact hnd.1 (by rw [he0, ← hEq]; exact hmem_last)
                · exact hr
              intro rfl
              rw [hc1, Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1 hlast
            have hsub : ({b1, b2} : Finset V) ⊆ T'.neighborFinset a := by
              intro z hz; rcases mem_insert.mp hz with hzb1 | hz'
              · rw [hzb1]; exact (T'.mem_neighborFinset a b1).mpr hab1
              · rw [mem_singleton.mp hz']; exact (T'.mem_neighborFinset a b2).mpr hab2
            rw [← card_neighborFinset_eq_degree]
            exact le_trans (by rw [card_pair hb12]) (card_le_card hsub)
      omega
    -- Cycle c avoids `a`, hence every edge of c is an edge of T!
    have hlift_back : ∀ {x y : V} (p : T'.Walk x y), (∀ z ∈ p.support, z ≠ a) →
        ∃ p0 : T.Walk x y, p0.length = p.length ∧ p0.edges = p.edges ∧ p0.support = p.support := by
      intro x y p; induction p with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl, rfl⟩
      | @cons x1 x2 _ h12 p' ih =>
        intro hno
        have hx1a : x1 ≠ a := hno x1 (by simp)
        have hx2a : x2 ≠ a := hno x2 (by simp)
        have h12T : T.Adj x1 x2 := by
          rcases h12 with ⟨hT12, _⟩ | ⟨heq, _⟩
          · exact hT12
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hx1a h1
            · exact hx2a h2
        obtain ⟨q0, hql, hqe, hqs⟩ := ih (fun z hz => hno z (by simp [hz]))
        exact ⟨Walk.cons h12T q0, by simp [hql], by simp [hqe], by simp [hqs]⟩
    obtain ⟨c0, hcl, hce, hcs⟩ := hlift_back c (fun z hz hza => ha_not (hza ▸ hz))
    have hc0_cyc : c0.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hce]; exact hc.edges_nodup
      · intro hnil; exact hc.ne_nil (by
          cases c with
          | nil => rfl
          | cons _ _ => simp [hnil] at hcl)
      · rw [hcs]; exact hc.support_nodup
    exact hT.isAcyclic c0 hc0_cyc
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  -- Edge set of T' is (T.edgeFinset.erase s(a, v)) inserted with s(a, w)
  have hedge_eq : T'.edgeFinset = insert s(a, w) (T.edgeFinset.erase s(a, v)) := by
    ext e; obtain ⟨x, y⟩ := e
    simp only [mem_edgeFinset, mem_insert, mem_erase, mem_edgeSet]
    change ((T.Adj x y ∧ s(x, y) ≠ s(a, v)) ∨ (s(x, y) = s(a, w) ∧ x ≠ y)) ↔ _
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨h1, h2⟩)
      · refine Or.inr ⟨h1, ?_⟩
        intro rfl; rcases Sym2.eq_iff.mp h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact haw h
        · exact haw h.symm
      · exact Or.inl ⟨h2, h1⟩
  have hcard_e : T'.edgeFinset.card = T.edgeFinset.card := by
    rw [hedge_eq, card_insert_of_notMem, card_erase_of_mem (mem_edgeFinset.mpr hav)]
    · have : 1 ≤ T.edgeFinset.card := card_pos.mpr ⟨s(a, v), mem_edgeFinset.mpr hav⟩; omega
    · intro hm; exact hne_aw (mem_edgeFinset.mp (mem_erase.mp hm).2)
  have hdeg_v : T'.degree v = T.degree v - 1 := by
    have hnb : T'.neighborFinset v = (T.neighborFinset v).erase a := by
      ext z; simp only [T'.mem_neighborFinset, mem_erase, T.mem_neighborFinset]
      change ((T.Adj v z ∧ s(v, z) ≠ s(a, v)) ∨ (s(v, z) = s(a, w) ∧ v ≠ z)) ↔ _
      constructor
      · rintro (⟨hvz, hne⟩ | ⟨heq, _⟩)
        · exact ⟨fun hza => hne (by rw [hza, Sym2.eq_swap]), hvz⟩
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hav.ne.symm h1
          · exact hvw.ne h1
      · rintro ⟨hza, hvz⟩
        refine Or.inl ⟨hvz, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hav.ne.symm h1
        · exact hza h2
    rw [← card_neighborFinset_eq_degree, hnb,
      card_erase_of_mem ((T.mem_neighborFinset v a).mpr hav.symm),
      card_neighborFinset_eq_degree]
  have hdeg_w : T'.degree w = T.degree w + 1 := by
    have hnb : T'.neighborFinset w = insert a (T.neighborFinset w) := by
      ext z; simp only [T'.mem_neighborFinset, mem_insert, T.mem_neighborFinset]
      change ((T.Adj w z ∧ s(w, z) ≠ s(a, v)) ∨ (s(w, z) = s(a, w) ∧ w ≠ z)) ↔ _
      constructor
      · rintro (⟨hwz, _⟩ | ⟨heq, _⟩)
        · exact Or.inr hwz
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact absurd h1.symm haw
          · exact Or.inl rfl
      · rintro (rfl | hwz)
        · exact Or.inr ⟨Sym2.eq_swap, haw.symm⟩
        · refine Or.inl ⟨hwz, fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact haw h1.symm
          · exact hvw.ne.symm h1
    rw [← card_neighborFinset_eq_degree, hnb,
      card_insert_of_notMem (fun hm => hne_aw ((T.mem_neighborFinset w a).mp hm).symm),
      card_neighborFinset_eq_degree]
  have hdeg_other : ∀ x : V, x ≠ a → x ≠ v → x ≠ w → T'.degree x = T.degree x := by
    intro x hxa hxv hxw
    have hnb : T'.neighborFinset x = T.neighborFinset x := by
      ext z; simp only [T'.mem_neighborFinset, T.mem_neighborFinset]
      change ((T.Adj x z ∧ s(x, z) ≠ s(a, v)) ∨ (s(x, z) = s(a, w) ∧ x ≠ z)) ↔ T.Adj x z
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h1
        · exfalso; rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hxa h
          · exact hxw h
      · intro hxz; refine Or.inl ⟨hxz, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxa h1
        · exact hxv h1
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb]
  -- Unique path between x ≠ a and y ≠ a is unchanged!
  have hpath_noa : ∀ x y : V, x ≠ a → y ≠ a →
      (uniquePath hT' x y).length = (uniquePath hT x y).length ∧
      (uniquePath hT' x y).edges = (uniquePath hT x y).edges := by
    intro x y hxa hya
    have hno : ∀ z ∈ (uniquePath hT x y).support, z ≠ a := fun z hz hza =>
      leaf_not_mem_path_support hav ha hxa hya (uniquePath_isPath hT x y) (hza ▸ hz)
    obtain ⟨q', hql, hqe, hqs⟩ := hlift_noa (uniquePath hT x y) hno
    have hq'_isP : q'.IsPath := Walk.IsPath.mk' (hqs ▸ (uniquePath_isPath hT x y).support_nodup)
    have hEq := uniquePath_eq_of_isPath hT' hq'_isP
    rw [← hEq]; exact ⟨hql, hqe⟩
  -- For y ≠ a: uniquePath hT a y = .cons hav (uniquePath hT v y),
  -- and uniquePath hT' a y = .cons hT'_aw (uniquePath hT' w y)!
  have hpath_a_T : ∀ y : V, y ≠ a →
      uniquePath hT a y = Walk.cons hav (uniquePath hT v y) := by
    intro y hya
    refine (uniquePath_eq_of_isPath hT ?_).symm
    refine Walk.IsPath.cons (uniquePath_isPath hT v y) ?_
    exact leaf_not_mem_path_support hav ha hav.ne.symm hya (uniquePath_isPath hT v y)
  have hpath_a_T' : ∀ y : V, y ≠ a →
      uniquePath hT' a y = Walk.cons hT'_aw (uniquePath hT' w y) := by
    intro y hya
    refine (uniquePath_eq_of_isPath hT' ?_).symm
    refine Walk.IsPath.cons (uniquePath_isPath hT' w y) ?_
    exact leaf_not_mem_path_support hT'_aw hT'_deg_a haw.symm hya (uniquePath_isPath hT' w y)
  refine ⟨hT', hcard_e, hT'_deg_a, hT'_aw, hdeg_v, hdeg_w, hdeg_other, hpath_noa, ?_⟩
  intro y hya
  -- Split on whether uniquePath hT v y starts with edge v-w (iff UsesTree T s(v, w) a y)!
  have huse_vw_iff : UsesTree T s(v, w) a y ↔ w ∈ (uniquePath hT v y).support := by
    rw [usesTree_iff_mem_edges_uniquePath hT, hpath_a_T y hya, Walk.edges_cons, List.mem_cons]
    have hne : s(v, w) ≠ s(a, v) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hav.ne.symm h1
      · exact haw h2.symm
    simp only [hne, false_or]
    constructor
    · intro hm; exact Walk.snd_mem_support_of_mem_edges (uniquePath hT v y) hm
    · intro hw_in
      -- Since v is start and T.Adj v w, uniquePath hT v y starts with edge s(v, w)!
      let p1 := (uniquePath hT v y).takeUntil w hw_in
      have hp1_isP : p1.IsPath := (uniquePath_isPath hT v y).takeUntil hw_in
      have hEq1 : p1 = Walk.cons hvw Walk.nil :=
        (uniquePath_eq_of_isPath hT hp1_isP).trans
          (uniquePath_eq_of_isPath hT (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne]))).symm
      have hsub := Walk.edges_takeUntil_subset_edges (uniquePath hT v y) hw_in
      apply hsub; change s(v, w) ∈ p1.edges; rw [hEq1]; simp
  constructor
  · intro huse
    have hw_in : w ∈ (uniquePath hT v y).support := huse_vw_iff.mp huse
    have hsplit : uniquePath hT v y = Walk.cons hvw (uniquePath hT w y) := by
      refine (uniquePath_eq_of_isPath hT ?_).symm
      refine Walk.IsPath.cons (uniquePath_isPath hT w y) ?_
      -- v ∉ (uniquePath hT w y).support because dropUntil w is a path from w to y avoiding v!
      have hd_isP : ((uniquePath hT v y).dropUntil w hw_in).IsPath :=
        (uniquePath_isPath hT v y).dropUntil hw_in
      have hdeq : (uniquePath hT v y).dropUntil w hw_in = uniquePath hT w y :=
        uniquePath_eq_of_isPath hT hd_isP
      rw [← hdeq]
      intro hv_in
      have htake_eq : (uniquePath hT v y).takeUntil w hw_in = Walk.cons hvw Walk.nil :=
        (uniquePath_eq_of_isPath hT ((uniquePath_isPath hT v y).takeUntil hw_in)).trans
          (uniquePath_eq_of_isPath hT (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne]))).symm
      have hspec := Walk.take_spec (uniquePath hT v y) hw_in
      have hnd := (uniquePath_isPath hT v y).support_nodup
      rw [← hspec, htake_eq] at hnd
      simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hv_in
    have hnoa_wy := hpath_noa w y haw.symm hya
    refine ⟨?_, ?_, ?_⟩
    · rw [hpath_a_T' y hya, hpath_a_T y hya, hsplit, Walk.length_cons, Walk.length_cons,
        Walk.length_cons, hnoa_wy.1]
    · rw [usesTree_iff_mem_edges_uniquePath hT', hpath_a_T' y hya, Walk.edges_cons, List.mem_cons,
        hnoa_wy.2]
      rintro (heq | hm)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hav.ne.symm h1
        · exact hvw.ne h1
      · have hnd := (uniquePath_isPath hT v y).edges_nodup
        rw [hsplit, Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 hm
    · intro e he1 he2 he3
      rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
        hpath_a_T' y hya, hpath_a_T y hya, hsplit, Walk.edges_cons, Walk.edges_cons,
        Walk.edges_cons, hnoa_wy.2]
      simp [he1, he2, he3]
  · intro hnuse
    have hw_not : w ∉ (uniquePath hT v y).support := fun h => hnuse (huse_vw_iff.mpr h)
    have hsplit : uniquePath hT w y = Walk.cons hvw.symm (uniquePath hT v y) := by
      refine (uniquePath_eq_of_isPath hT ?_).symm
      exact Walk.IsPath.cons (uniquePath_isPath hT v y) hw_not
    have hnoa_wy := hpath_noa w y haw.symm hya
    refine ⟨?_, ?_, ?_⟩
    · rw [hpath_a_T' y hya, hpath_a_T y hya, Walk.length_cons, Walk.length_cons, hnoa_wy.1,
        hsplit, Walk.length_cons]
    · rw [usesTree_iff_mem_edges_uniquePath hT', hpath_a_T' y hya, Walk.edges_cons, List.mem_cons,
        hnoa_wy.2, hsplit, Walk.edges_cons, List.mem_cons]
      exact Or.inr (Or.inl Sym2.eq_swap)
    · intro e he1 he2 he3
      rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
        hpath_a_T' y hya, hpath_a_T y hya, Walk.edges_cons, Walk.edges_cons, hnoa_wy.2,
        hsplit, Walk.edges_cons]
      have he3' : e ≠ s(w, v) := fun h => he3 (h.trans Sym2.eq_swap)
      simp [he1, he2, he3']

-- Adding a brand-new leaf `none : Option V` attached to `some w`!
private def addLeafGraph {V : Type*} (T : SimpleGraph V) (w : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => T.Adj a b
    | none, some b => b = w
    | some a, none => a = w
    | none, none => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h => by cases x <;> simp_all⟩

private lemma tree_add_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (w : V) :
    let T' := addLeafGraph T w
    ∃ (hT' : T'.IsTree),
      T'.edgeFinset.card = T.edgeFinset.card + 1 ∧
      T'.degree none = 1 ∧ T'.Adj none (some w) ∧
      T'.degree (some w) = T.degree w + 1 ∧
      (∀ x : V, x ≠ w → T'.degree (some x) = T.degree x) ∧
      (∀ x y : V, (uniquePath hT' (some x) (some y)).length = (uniquePath hT x y).length ∧
        (uniquePath hT' (some x) (some y)).edges =
          (uniquePath hT x y).edges.map (Sym2.map some)) ∧
      (∀ y : V, (uniquePath hT' none (some y)).length = (uniquePath hT w y).length + 1 ∧
        (uniquePath hT' none (some y)).edges =
          s(none, some w) :: (uniquePath hT w y).edges.map (Sym2.map some)) := by
  intro T'
  have hnw : T'.Adj none (some w) := rfl
  let emb : T ↪g T' :=
    { toFun := some, inj' := Option.some_injective V, map_rel_iff' := Iff.rfl }
  have hT'_conn : T'.Connected := by
    have : Nonempty (Option V) := ⟨none⟩
    have hreach : ∀ x : Option V, T'.Reachable x (some w) := by
      rintro (_ | x)
      · exact hnw.reachable
      · obtain ⟨p⟩ := hT.connected x w; exact ⟨p.map emb.toHom⟩
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  have hnb_none : T'.neighborFinset none = {some w} := by
    ext z; rw [T'.mem_neighborFinset, mem_singleton]
    cases z with
    | none => simp [T', addLeafGraph]
    | some b => simp [T', addLeafGraph]
  have hdeg_none : T'.degree none = 1 := by
    rw [← card_neighborFinset_eq_degree, hnb_none, card_singleton]
  have hT'_acyc : T'.IsAcyclic := by
    intro u c hc
    have hnone_not : none ∉ c.support := by
      intro hmem
      let c' := c.rotate none hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      cases hc1 : c' with
      | nil => rw [hc1] at hlen3; simp at hlen3
      | @cons _ b1 _ hb1 rest =>
        cases hc2 : c'.reverse with
        | nil =>
          have h0 := congrArg Walk.length hc2
          simp only [Walk.length_reverse, Walk.length_nil] at h0; omega
        | @cons _ b2 _ hb2 _ =>
          have hb1w : b1 = some w := by
            have := (T'.mem_neighborFinset none b1).mpr hb1
            rw [hnb_none, mem_singleton] at this; exact this
          have hb2w : b2 = some w := by
            have := (T'.mem_neighborFinset none b2).mpr hb2
            rw [hnb_none, mem_singleton] at this; exact this
          have hnd : c'.edges.Nodup := hc'.edges_nodup
          have hfirst : c'.edges.head? = some s(none, some w) := by
            rw [hc1, Walk.edges_cons, List.head?_cons, hb1w]
          have hlast : c'.edges.getLast? = some s(none, some w) := by
            rw [← List.head?_reverse, ← Walk.edges_reverse, hc2, Walk.edges_cons, List.head?_cons,
              hb2w]
          have hlen_e : 2 ≤ c'.edges.length := by rw [Walk.length_edges]; omega
          cases he : c'.edges with
          | nil => rw [he] at hlen_e; simp at hlen_e
          | cons e0 es =>
            cases es with
            | nil => rw [he] at hlen_e; simp at hlen_e
            | cons e1 es' =>
              rw [he] at hnd hfirst hlast
              rw [List.nodup_cons] at hnd
              have he0 : e0 = s(none, some w) := Option.some.inj (by simpa using hfirst)
              have hml := List.mem_of_getLast? (show (e1 :: es').getLast? = some s(none, some w) by
                simpa using hlast)
              exact hnd.1 (he0.symm ▸ hml)
    -- Cycle c stays in `some '' univ`, lifts back to a cycle in T!
    have hback : ∀ {x y : V} (p : T'.Walk (some x) (some y)), none ∉ p.support →
        ∃ p0 : T.Walk x y, p0.length = p.length ∧
          p0.edges.map (Sym2.map some) = p.edges ∧ p0.support.map some = p.support := by
      intro x y p
      induction hn : p.length generalizing x y with
      | zero =>
        cases p with
        | nil => intro _; exact ⟨Walk.nil, rfl, rfl, rfl⟩
        | cons _ _ => simp at hn
      | succ k ih =>
        cases p with
        | nil => simp at hn
        | @cons _ z _ hxz p' =>
          intro hno
          cases z with
          | none => exact absurd (by simp) hno
          | some z' =>
            have hxzT : T.Adj x z' := hxz
            obtain ⟨q0, hql, hqe, hqs⟩ :=
              ih p' (by simp at hn; exact hn) (fun hm => hno (by simp [hm]))
            exact ⟨Walk.cons hxzT q0, by simp [hql], by simp [hqe], by simp [hqs]⟩
    cases u with
    | none => exact hnone_not (Walk.start_mem_support c)
    | some u' =>
      obtain ⟨c0, hcl, hce, hcs⟩ := hback c hnone_not
      have hc0_cyc : c0.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · exact List.Nodup.of_map _ (hce ▸ hc.edges_nodup)
        · intro hnil; exact hc.ne_nil (by
            cases c with
            | nil => rfl
            | cons _ _ => simp [hnil] at hcl)
        · exact List.Nodup.of_map some (by
            have h := hc.support_nodup
            rw [← hcs] at h
            rwa [List.map_tail])
      exact hT.isAcyclic c0 hc0_cyc
  have hT' : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  have hedge_eq : T'.edgeFinset = insert s(none, some w) (T.edgeFinset.image (Sym2.map some)) := by
    ext e; obtain ⟨x, y⟩ := e
    simp only [mem_edgeFinset, mem_insert, mem_image, mem_edgeSet]
    cases x with
    | none =>
      cases y with
      | none =>
        constructor
        · intro h; exact absurd h (by simp [T', addLeafGraph])
        · rintro (h | ⟨e0, _, h⟩)
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2
            · cases h1
          · obtain ⟨a, b⟩ := e0; change s(some a, some b) = s(none, none) at h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      | some b =>
        constructor
        · intro h; have hbw : b = w := h; rw [hbw]; exact Or.inl rfl
        · rintro (h | ⟨e0, _, h⟩)
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Option.some.inj h2
            · cases h1
          · obtain ⟨a, c⟩ := e0; change s(some a, some c) = s(none, some b) at h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
    | some a =>
      cases y with
      | none =>
        constructor
        · intro h; have haw : a = w := h; rw [haw]; exact Or.inl Sym2.eq_swap
        · rintro (h | ⟨e0, _, h⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · exact Option.some.inj h1
          · obtain ⟨c, d⟩ := e0; change s(some c, some d) = s(some a, none) at h
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2
            · cases h1
      | some b =>
        constructor
        · intro h; exact Or.inr ⟨s(a, b), h, rfl⟩
        · rintro (h | ⟨e0, he0, h⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · obtain ⟨c, d⟩ := e0; change s(some c, some d) = s(some a, some b) at h
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← Option.some.inj h1, ← Option.some.inj h2]; exact he0
            · rw [← Option.some.inj h1, ← Option.some.inj h2]; exact he0.symm
  have hcard_e : T'.edgeFinset.card = T.edgeFinset.card + 1 := by
    rw [hedge_eq, card_insert_of_notMem,
      card_image_of_injective _ (Sym2.map.injective (Option.some_injective V))]
    intro hm; obtain ⟨e0, _, h⟩ := mem_image.mp hm
    obtain ⟨a, b⟩ := e0; change s(some a, some b) = s(none, some w) at h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · cases h1
    · cases h2
  have hdeg_w : T'.degree (some w) = T.degree w + 1 := by
    have hnb : T'.neighborFinset (some w) = insert none ((T.neighborFinset w).image some) := by
      ext z; simp only [T'.mem_neighborFinset, mem_insert, mem_image, T.mem_neighborFinset]
      cases z with
      | none => simp [T', addLeafGraph]
      | some b => simp [T', addLeafGraph]
    rw [← card_neighborFinset_eq_degree, hnb, card_insert_of_notMem (by simp),
      card_image_of_injective _ (Option.some_injective V), card_neighborFinset_eq_degree]
  have hdeg_other : ∀ x : V, x ≠ w → T'.degree (some x) = T.degree x := by
    intro x hxw
    have hnb : T'.neighborFinset (some x) = (T.neighborFinset x).image some := by
      ext z; simp only [T'.mem_neighborFinset, mem_image, T.mem_neighborFinset]
      cases z with
      | none => simp [T', addLeafGraph, hxw]
      | some b => simp [T', addLeafGraph]
    rw [← card_neighborFinset_eq_degree, hnb,
      card_image_of_injective _ (Option.some_injective V), card_neighborFinset_eq_degree]
  have hpath_some : ∀ x y : V,
      uniquePath hT' (some x) (some y) = (uniquePath hT x y).map emb.toHom := by
    intro x y
    refine (uniquePath_eq_of_isPath hT' ?_).symm
    exact (uniquePath_isPath hT x y).map (f := emb.toHom) (Option.some_injective V)
  have hpath_none : ∀ y : V,
      uniquePath hT' none (some y) = Walk.cons hnw ((uniquePath hT w y).map emb.toHom) := by
    intro y
    refine (uniquePath_eq_of_isPath hT' ?_).symm
    refine Walk.IsPath.cons
      ((uniquePath_isPath hT w y).map (f := emb.toHom) (Option.some_injective V)) ?_
    rw [Walk.support_map]; simp
  refine ⟨hT', hcard_e, hdeg_none, hnw, hdeg_w, hdeg_other, ?_, ?_⟩
  · intro x y; rw [hpath_some x y, Walk.length_map, Walk.edges_map]; exact ⟨rfl, rfl⟩
  · intro y; rw [hpath_none y, Walk.length_cons, Walk.length_map, Walk.edges_cons, Walk.edges_map]
    exact ⟨rfl, rfl⟩

/-! ### Part 5.2: Harb Theorem 5.2 (`ten_color_tree`) -/

private def TenColorValid {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (T : SimpleGraph V) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ) : Prop :=
  (∀ e ∈ T.edgeSet, 1 ≤ u e) ∧
  (∀ f : P, T.degree (s f) = 1) ∧
  (∀ f : P, T.degree (t f) = 1) ∧
  (∀ f : P, s f ≠ t f) ∧
  (∀ v w : V, T.degree v = 1 → T.Adj v w → ∀ f : P, (s f = v ∨ t f = v) → binId v f < u s(v, w)) ∧
  (∀ v : V, T.degree v = 1 → ∀ b : ℕ,
    (univ.filter (fun f : P => (s f = v ∨ t f = v) ∧ binId v f = b)).card ≤ 6) ∧
  (∀ x y : V, T.Adj x y → 2 ≤ T.degree x → 2 ≤ T.degree y →
    (univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f))).card ≤ 4 * u s(x, y) + 2)

private def TenColorSol {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (T : SimpleGraph V) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ)
    (col : P → Fin 10) : Prop :=
  (∀ v : V, T.degree v = 1 → ∀ f1 f2 : P, f1 ≠ f2 →
    (s f1 = v ∨ t f1 = v) → (s f2 = v ∨ t f2 = v) → binId v f1 = binId v f2 → col f1 ≠ col f2) ∧
  (∀ e ∈ T.edgeSet, ∀ c : Fin 10,
    (univ.filter (fun f : P => UsesTree T e (s f) (t f) ∧ col f = c)).card ≤ u e)

private noncomputable def treeMeasure {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {T : SimpleGraph V} (hT : T.IsTree) (s t : P → V) : ℕ :=
  T.edgeFinset.card + ∑ f : P, (uniquePath hT (s f) (t f)).length

private def TenColorIH (M : ℕ) : Prop :=
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ),
    treeMeasure hT s t < M → TenColorValid T u s t binId →
    ∃ col : P → Fin 10, TenColorSol T u s t binId col

-- Base case: ≤ 1 internal vertex (single vertex, K_2, or star)!
private lemma ten_color_base {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {T : SimpleGraph V} (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ)
    (hv : TenColorValid T u s t binId)
    (h1 : (univ.filter (fun v : V => 2 ≤ T.degree v)).card ≤ 1) :
    ∃ col : P → Fin 10, TenColorSol T u s t binId col := by
  obtain ⟨_, hls, hlt, hst, hblt, hbsz, _⟩ := hv
  let Bmax : ℕ := 1 + univ.sup (fun e : Sym2 V => u e)
  let B := V × Fin Bmax
  have hlt_max : ∀ (v : V) (f : P), T.degree v = 1 → (s f = v ∨ t f = v) → binId v f < Bmax := by
    intro v f hv1 hend
    have hne : (T.neighborFinset v).Nonempty := by
      rw [← card_pos, card_neighborFinset_eq_degree, hv1]; omega
    obtain ⟨w, hw⟩ := hne
    have hlt1 : binId v f < u s(v, w) := hblt v w hv1 ((T.mem_neighborFinset v w).mp hw) f hend
    have hle : u s(v, w) ≤ univ.sup (fun e : Sym2 V => u e) := le_sup (mem_univ s(v, w))
    omega
  let uB : P → B := fun f => (s f, ⟨binId (s f) f, hlt_max (s f) f (hls f) (Or.inl rfl)⟩)
  let vB : P → B := fun f => (t f, ⟨binId (t f) f, hlt_max (t f) f (hlt f) (Or.inr rfl)⟩)
  have huvB : ∀ f, uB f ≠ vB f := fun f h => hst f (congrArg Prod.fst h)
  have hdeg6 : ∀ b : B, (univ.filter (fun f : P => uB f = b ∨ vB f = b)).card +
      (∅ : Finset (Fin 10)).card ≤ 6 := by
    intro ⟨v, k⟩; rw [card_empty, add_zero]
    by_cases hv1 : T.degree v = 1
    · have hsub : univ.filter (fun f : P => uB f = (v, k) ∨ vB f = (v, k)) ⊆
          univ.filter (fun f : P => (s f = v ∨ t f = v) ∧ binId v f = k.1) := by
        intro f hf
        rw [mem_filter] at hf ⊢
        refine ⟨mem_univ _, ?_⟩
        rcases hf.2 with h1 | h2
        · have h1a : s f = v := congrArg Prod.fst h1
          have h1b : binId (s f) f = k.1 := congrArg (fun p : B => p.2.1) h1
          exact ⟨Or.inl h1a, h1a ▸ h1b⟩
        · have h2a : t f = v := congrArg Prod.fst h2
          have h2b : binId (t f) f = k.1 := congrArg (fun p : B => p.2.1) h2
          exact ⟨Or.inr h2a, h2a ▸ h2b⟩
      exact le_trans (card_le_card hsub) (hbsz v hv1 k.1)
    · have hemp : univ.filter (fun f : P => uB f = (v, k) ∨ vB f = (v, k)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro f hf
        rcases (mem_filter.mp hf).2 with h1 | h2
        · have hs : s f = v := congrArg Prod.fst h1; exact hv1 (hs ▸ hls f)
        · have ht : t f = v := congrArg Prod.fst h2; exact hv1 (ht ▸ hlt f)
      rw [hemp, card_empty]; omega
  obtain ⟨col, _, hcol_adj⟩ := bin_completion_a uB vB huvB (fun _ => ∅) (fun _ => by simp) hdeg6
  have hbin_col : ∀ v : V, T.degree v = 1 → ∀ f1 f2 : P, f1 ≠ f2 →
      (s f1 = v ∨ t f1 = v) → (s f2 = v ∨ t f2 = v) →
      binId v f1 = binId v f2 → col f1 ≠ col f2 := by
    intro v hv1 f1 f2 hne h1 h2 hbeq
    apply hcol_adj f1 f2 hne
    rcases h1 with hs1 | ht1 <;> rcases h2 with hs2 | ht2
    · left; ext <;> simp [uB, hs1, hs2, hbeq]
    · right; left; ext <;> simp [uB, vB, hs1, ht2, hbeq]
    · right; right; left; ext <;> simp [uB, vB, ht1, hs2, hbeq]
    · right; right; right; ext <;> simp [vB, ht1, ht2, hbeq]
  refine ⟨col, hbin_col, ?_⟩
  intro e he c
  obtain ⟨x, y⟩ := e
  have hxy : T.Adj x y := he
  have hx1 : 1 ≤ T.degree x := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y, (T.mem_neighborFinset x y).mpr hxy⟩
  have hy1 : 1 ≤ T.degree y := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x, (T.mem_neighborFinset y x).mpr hxy.symm⟩
  -- Since ≤ 1 internal vertex, either T.degree x = 1 or T.degree y = 1!
  by_cases hdx : T.degree x = 1
  · exact leaf_edge_color_cap hT hdx hxy u s t hst binId col (hblt x y hdx hxy) (hbin_col x hdx) c
  · have hdy : T.degree y = 1 := by
      by_contra hdy2
      have hsub : ({x, y} : Finset V) ⊆ univ.filter (fun z => 2 ≤ T.degree z) := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have h2 := le_trans (by rw [card_pair hxy.ne]) (card_le_card hsub)
      omega
    have hcap := leaf_edge_color_cap hT hdy hxy.symm u s t hst binId col
      (hblt y x hdy hxy.symm) (hbin_col y hdy) c
    simpa [Sym2.eq_swap] using hcap

-- Helper: Case A of Harb Theorem 5.2 (contract leaves `L` into `v`, pack, recurse, complete)!
private lemma ten_color_caseA {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {T : SimpleGraph V} (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ)
    (hv : TenColorValid T u s t binId)
    {v w : V} (hvw : T.Adj v w) (hv2 : 2 ≤ T.degree v) (hw2 : 2 ≤ T.degree w)
    (hLleaf : ∀ a : V, T.Adj v a → a ≠ w → T.degree a = 1)
    (ih : TenColorIH (treeMeasure hT s t))
    (hCaseA : u s(v, w) = 1 ∨
      ∀ a ∈ (T.neighborFinset v).erase w, ∀ b < u s(a, v),
        (univ.filter (fun f : P => ¬ (s f ∈ (T.neighborFinset v).erase w ∧
          t f ∈ (T.neighborFinset v).erase w) ∧ (s f = a ∨ t f = a) ∧ binId a f = b)).card ≤ 4) :
    ∃ col : P → Fin 10, TenColorSol T u s t binId col := by
  obtain ⟨hupos, hls, hlt, hst, hblt, hbsz, hload_int⟩ := hv
  let L : Finset V := (T.neighborFinset v).erase w
  have hv_notL : v ∉ L := fun h => ((T.mem_neighborFinset v v).mp (mem_erase.mp h).2).ne rfl
  have hw_notL : w ∉ L := fun h => (mem_erase.mp h).1 rfl
  have hL_info : ∀ a ∈ L, T.degree a = 1 ∧ T.Adj v a := fun a ha => by
    obtain ⟨haw, hnb⟩ := mem_erase.mp ha
    have hva := (T.mem_neighborFinset v a).mp hnb
    exact ⟨hLleaf a hva haw, hva⟩
  let V' := {x : V // x ∉ L}
  let T' : SimpleGraph V' := T.induce {x : V | x ∉ L}
  obtain ⟨hT', hcard_lt, hdeg_v', hdeg_other', hlen_eq', huses_eq', hleaf_path', hloc_nuse'⟩ :=
    tree_delete_leaves hT hvw hv2 hLleaf
  have hv'_deg1 : T'.degree ⟨v, hv_notL⟩ = 1 := (hdeg_v' hv_notL hw_notL).1
  have hv'_adjw : T'.Adj ⟨v, hv_notL⟩ ⟨w, hw_notL⟩ := (hdeg_v' hv_notL hw_notL).2
  -- Surviving paths (non-local)
  let P' := {f : P // ¬ (s f ∈ L ∧ t f ∈ L)}
  let s' : P' → V' := fun f => if h : s f.1 ∈ L then ⟨v, hv_notL⟩ else ⟨s f.1, h⟩
  let t' : P' → V' := fun f => if h : t f.1 ∈ L then ⟨v, hv_notL⟩ else ⟨t f.1, h⟩
  -- Blocks at leaves of L for Packing Lemma A.1
  let Idx := Σ a : L, Fin (u s(a.1, v))
  let crossOf : Idx → Finset P' := fun i =>
    univ.filter (fun f : P' => (s f.1 = i.1.1 ∨ t f.1 = i.1.1) ∧ binId i.1.1 f.1 = i.2.1)
  let sz : Idx → ℕ := fun i => (crossOf i).card
  have hsz6 : ∀ i ∈ (univ : Finset Idx), sz i ≤ 6 := by
    intro ⟨⟨a, haL⟩, ⟨b, hb⟩⟩ _
    have hinj : Function.Injective (Subtype.val : P' → P) := Subtype.val_injective
    have hsub : (crossOf ⟨⟨a, haL⟩, ⟨b, hb⟩⟩).image Subtype.val ⊆
        univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b) := by
      intro f hf; obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩
    dsimp [sz]
    rw [← card_image_of_injective _ hinj]
    exact le_trans (card_le_card hsub) (hbsz a (hL_info a haL).1 b)
  -- Every crossing path belongs to a UNIQUE block i ∈ Idx and uses s(v, w) in T!
  let Pcross : Finset P' := univ.filter (fun f : P' => s f.1 ∈ L ∨ t f.1 ∈ L)
  have hcross_uses_vw : ∀ f ∈ Pcross, UsesTree T s(v, w) (s f.1) (t f.1) := by
    intro f hf
    have hor := (mem_filter.mp hf).2
    have hnot_both := f.2
    have hvw_e : s(⟨v, hv_notL⟩, ⟨w, hw_notL⟩) ∈ T'.edgeSet := hv'_adjw
    rcases hor with hsL | htL
    · have ht_not : t f.1 ∉ L := fun h => hnot_both ⟨hsL, h⟩
      have ht_nev : t f.1 ≠ v := fun h => by have := hlt f.1; rw [h] at this; omega
      have hu1 := (hleaf_path' (s f.1) hsL hv_notL ⟨t f.1, ht_not⟩).2
        s(⟨v, hv_notL⟩, ⟨w, hw_notL⟩) hvw_e
      change UsesTree T s(v, w) (s f.1) (t f.1) ↔ _ at hu1
      rw [hu1]
      exact (usesTree_of_leaf_incident hT' hv'_adjw hv'_deg1).1 ⟨t f.1, ht_not⟩
        (fun h => ht_nev (congrArg Subtype.val h))
    · have hs_not : s f.1 ∉ L := fun h => hnot_both ⟨h, htL⟩
      have hs_nev : s f.1 ≠ v := fun h => by have := hls f.1; rw [h] at this; omega
      have hu1 := (hleaf_path' (t f.1) htL hv_notL ⟨s f.1, hs_not⟩).2
        s(⟨v, hv_notL⟩, ⟨w, hw_notL⟩) hvw_e
      change UsesTree T s(v, w) (t f.1) (s f.1) ↔ _ at hu1
      rw [usesTree_symm, hu1]
      exact (usesTree_of_leaf_incident hT' hv'_adjw hv'_deg1).1 ⟨s f.1, hs_not⟩
        (fun h => hs_nev (congrArg Subtype.val h))
  have hsum_sz : ∑ i : Idx, sz i = Pcross.card := by
    rw [← card_biUnion]
    · congr 1; ext f
      simp only [mem_biUnion, mem_univ, true_and, Pcross, mem_filter, crossOf]
      constructor
      · rintro ⟨⟨⟨a, haL⟩, _⟩, (hs | ht), _⟩
        · exact Or.inl (hs ▸ haL)
        · exact Or.inr (ht ▸ haL)
      · rintro (hsL | htL)
        · have hlt_b : binId (s f.1) f.1 < u s(s f.1, v) :=
            hblt (s f.1) v (hL_info _ hsL).1 (hL_info _ hsL).2.symm f.1 (Or.inl rfl)
          exact ⟨⟨⟨s f.1, hsL⟩, ⟨binId (s f.1) f.1, hlt_b⟩⟩, Or.inl rfl, rfl⟩
        · have hlt_b : binId (t f.1) f.1 < u s(t f.1, v) :=
            hblt (t f.1) v (hL_info _ htL).1 (hL_info _ htL).2.symm f.1 (Or.inr rfl)
          exact ⟨⟨⟨t f.1, htL⟩, ⟨binId (t f.1) f.1, hlt_b⟩⟩, Or.inr rfl, rfl⟩
    · intro i1 _ i2 _ hne
      change Disjoint (crossOf i1) (crossOf i2)
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨hor1, hb1⟩ := (mem_filter.mp h1).2
      obtain ⟨hor2, hb2⟩ := (mem_filter.mp h2).2
      have haeq : i1.1 = i2.1 := by
        apply Subtype.ext
        rcases hor1 with hs1 | ht1 <;> rcases hor2 with hs2 | ht2
        · exact hs1.symm.trans hs2
        · exfalso; exact f.2 ⟨hs1 ▸ i1.1.2, ht2 ▸ i2.1.2⟩
        · exfalso; exact f.2 ⟨hs2 ▸ i2.1.2, ht1 ▸ i1.1.2⟩
        · exact ht1.symm.trans ht2
      apply hne
      cases i1 with | mk a1 b1 =>
      cases i2 with | mk a2 b2 =>
      dsimp at haeq hb1 hb2
      subst haeq
      congr 1; exact Fin.ext (hb1.symm.trans hb2)
  have hsum_le : ∑ i ∈ (univ : Finset Idx), sz i ≤ 4 * u s(v, w) + 2 := by
    rw [hsum_sz]
    have hsub : Pcross.image Subtype.val ⊆
        univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f)) := by
      intro f hf; obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨mem_univ _, hcross_uses_vw g hg⟩
    rw [← card_image_of_injective Pcross Subtype.val_injective]
    exact le_trans (card_le_card hsub) (hload_int v w hvw hv2 hw2)
  obtain ⟨pack, hpack_lt, hpack_sz⟩ :=
    packing_lemma (univ : Finset Idx) sz (u := u s(v, w)) (hupos s(v, w) hvw) hsz6 hsum_le
  -- Define u' and binId' on T'
  let u' : Sym2 V' → ℕ := fun e' => u (e'.map Subtype.val)
  let blockOf : P' → Option Idx := fun f =>
    if hs : s f.1 ∈ L then
      some ⟨⟨s f.1, hs⟩, ⟨binId (s f.1) f.1,
        hblt (s f.1) v (hL_info _ hs).1 (hL_info _ hs).2.symm f.1 (Or.inl rfl)⟩⟩
    else if ht : t f.1 ∈ L then
      some ⟨⟨t f.1, ht⟩, ⟨binId (t f.1) f.1,
        hblt (t f.1) v (hL_info _ ht).1 (hL_info _ ht).2.symm f.1 (Or.inr rfl)⟩⟩
    else none
  let binId' : V' → P' → ℕ := fun x f =>
    if x.1 = v then
      match blockOf f with
      | some i => pack i
      | none => 0
    else binId x.1 f.1
  have hdeg_eq' : ∀ {x y : V'} [Fintype (T'.neighborSet x)] [Fintype (T'.neighborSet y)],
      x = y → @SimpleGraph.degree V' T' x ‹_› = @SimpleGraph.degree V' T' y ‹_› := by
    intro x y _ _ h; subst h; congr 1; exact Subsingleton.elim _ _
  have hlen_congr : ∀ {x1 x2 y1 y2 : V'}, x1 = x2 → y1 = y2 →
      (uniquePath hT' x1 y1).length = (uniquePath hT' x2 y2).length :=
    fun h1 h2 => h1 ▸ h2 ▸ rfl
  -- Check measure M' < M
  have hM_lt : treeMeasure hT' s' t' < treeMeasure hT s t := by
    dsimp [treeMeasure]
    have hsum_le_len : ∑ f : P', (uniquePath hT' (s' f) (t' f)).length ≤
        ∑ f : P, (uniquePath hT (s f) (t f)).length := by
      have h1 : ∀ f : P', (uniquePath hT' (s' f) (t' f)).length ≤
          (uniquePath hT (s f.1) (t f.1)).length := by
        intro f
        by_cases hs : s f.1 ∈ L
        · have ht : t f.1 ∉ L := fun h => f.2 ⟨hs, h⟩
          have hs' : s' f = ⟨v, hv_notL⟩ := by simp [s', hs]
          have ht' : t' f = ⟨t f.1, ht⟩ := by simp [t', ht]
          rw [hlen_congr hs' ht']
          have := (hleaf_path' (s f.1) hs hv_notL ⟨t f.1, ht⟩).1; dsimp only at this; omega
        · by_cases ht : t f.1 ∈ L
          · have hs' : s' f = ⟨s f.1, hs⟩ := by simp [s', hs]
            have ht' : t' f = ⟨v, hv_notL⟩ := by simp [t', ht]
            rw [hlen_congr hs' ht']
            have hsym1 : (uniquePath hT' ⟨s f.1, hs⟩ ⟨v, hv_notL⟩).length =
                (uniquePath hT' ⟨v, hv_notL⟩ ⟨s f.1, hs⟩).length := by
              rw [uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            have hsym2 : (uniquePath hT (s f.1) (t f.1)).length =
                (uniquePath hT (t f.1) (s f.1)).length := by
              rw [uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            rw [hsym1, hsym2]
            have := (hleaf_path' (t f.1) ht hv_notL ⟨s f.1, hs⟩).1; dsimp only at this; omega
          · have hs' : s' f = ⟨s f.1, hs⟩ := by simp [s', hs]
            have ht' : t' f = ⟨t f.1, ht⟩ := by simp [t', ht]
            rw [hlen_congr hs' ht', hlen_eq' ⟨s f.1, hs⟩ ⟨t f.1, ht⟩]
      calc ∑ f : P', (uniquePath hT' (s' f) (t' f)).length
          ≤ ∑ f : P', (uniquePath hT (s f.1) (t f.1)).length := sum_le_sum fun f _ => h1 f
        _ = ∑ f ∈ (univ : Finset P').image Subtype.val, (uniquePath hT (s f) (t f)).length := by
            rw [sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
        _ ≤ ∑ f : P, (uniquePath hT (s f) (t f)).length :=
            sum_le_sum_of_subset (subset_univ _)
    have hcard_lt' : T'.edgeFinset.card < T.edgeFinset.card := by convert hcard_lt
    exact Nat.add_lt_add_of_lt_of_le hcard_lt' hsum_le_len
  -- Check TenColorValid on T'
  have hvalid' : TenColorValid T' u' s' t' binId' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e' he'
      obtain ⟨x, y⟩ := e'
      exact hupos s(x.1, y.1) he'
    · intro f
      by_cases hs : s f.1 ∈ L
      · have hs' : s' f = ⟨v, hv_notL⟩ := by simp [s', hs]
        exact (hdeg_eq' hs').trans hv'_deg1
      · have hs' : s' f = ⟨s f.1, hs⟩ := by simp [s', hs]
        have hnev : s f.1 ≠ v := fun h => by have := hls f.1; rw [h] at this; omega
        exact (hdeg_eq' hs').trans ((hdeg_other' ⟨s f.1, hs⟩ hnev).trans (hls f.1))
    · intro f
      by_cases ht : t f.1 ∈ L
      · have ht' : t' f = ⟨v, hv_notL⟩ := by simp [t', ht]
        exact (hdeg_eq' ht').trans hv'_deg1
      · have ht' : t' f = ⟨t f.1, ht⟩ := by simp [t', ht]
        have hnev : t f.1 ≠ v := fun h => by have := hlt f.1; rw [h] at this; omega
        exact (hdeg_eq' ht').trans ((hdeg_other' ⟨t f.1, ht⟩ hnev).trans (hlt f.1))
    · intro f
      by_cases hs : s f.1 ∈ L
      · have ht : t f.1 ∉ L := fun h => f.2 ⟨hs, h⟩
        have hs' : s' f = ⟨v, hv_notL⟩ := by simp [s', hs]
        have ht' : t' f = ⟨t f.1, ht⟩ := by simp [t', ht]
        rw [hs', ht']
        intro hEq; have hveq : v = t f.1 := congrArg Subtype.val hEq
        have := hlt f.1; rw [← hveq] at this; omega
      · by_cases ht : t f.1 ∈ L
        · have hs' : s' f = ⟨s f.1, hs⟩ := by simp [s', hs]
          have ht' : t' f = ⟨v, hv_notL⟩ := by simp [t', ht]
          rw [hs', ht']
          intro hEq; have hveq : s f.1 = v := congrArg Subtype.val hEq
          have := hls f.1; rw [hveq] at this; omega
        · have hs' : s' f = ⟨s f.1, hs⟩ := by simp [s', hs]
          have ht' : t' f = ⟨t f.1, ht⟩ := by simp [t', ht]
          rw [hs', ht']
          intro hEq; exact hst f.1 (congrArg Subtype.val hEq)
    · intro x y hx1 hxy f hend
      by_cases hxv : x.1 = v
      · have hx_eq : x = ⟨v, hv_notL⟩ := Subtype.ext hxv
        have hyw : y = ⟨w, hw_notL⟩ :=
          leaf_unique_neighbor hv'_adjw hv'_deg1 y (hx_eq ▸ hxy)
        have hu_eq : u' s(x, y) = u s(v, w) := by
          dsimp [u']; rw [hx_eq, hyw]
        rw [hu_eq]; dsimp [binId']; simp only [hxv, ite_true]
        -- Since s' f = x ∨ t' f = x and x.1 = v, f must be crossing -> blockOf f = some i!
        have horL : s f.1 ∈ L ∨ t f.1 ∈ L := by
          rcases hend with hs' | ht'
          · dsimp [s'] at hs'; by_cases hs : s f.1 ∈ L
            · exact Or.inl hs
            · simp only [hs, dite_false] at hs'
              have h1 : s f.1 = x.1 := congrArg Subtype.val hs'
              have := hls f.1; rw [h1, hxv] at this; omega
          · dsimp [t'] at ht'; by_cases ht : t f.1 ∈ L
            · exact Or.inr ht
            · simp only [ht, dite_false] at ht'
              have h1 : t f.1 = x.1 := congrArg Subtype.val ht'
              have := hlt f.1; rw [h1, hxv] at this; omega
        dsimp [blockOf]
        by_cases hs : s f.1 ∈ L
        · simp only [hs, dite_true]; exact hpack_lt _ (mem_univ _)
        · have ht : t f.1 ∈ L := horL.resolve_left hs
          simp only [hs, dite_false, ht, dite_true]; exact hpack_lt _ (mem_univ _)
      · dsimp [binId']; simp only [hxv, ite_false]
        have hx1T : T.degree x.1 = 1 := by rwa [← hdeg_other' x hxv]
        have hendT : s f.1 = x.1 ∨ t f.1 = x.1 := by
          rcases hend with hs' | ht'
          · dsimp [s'] at hs'; by_cases hs : s f.1 ∈ L
            · simp only [hs, dite_true] at hs'; exact absurd (congrArg Subtype.val hs').symm hxv
            · simp only [hs, dite_false] at hs'; exact Or.inl (congrArg Subtype.val hs')
          · dsimp [t'] at ht'; by_cases ht : t f.1 ∈ L
            · simp only [ht, dite_true] at ht'; exact absurd (congrArg Subtype.val ht').symm hxv
            · simp only [ht, dite_false] at ht'; exact Or.inr (congrArg Subtype.val ht')
        exact hblt x.1 y.1 hx1T hxy f.1 hendT
    · intro x hx1 b
      by_cases hxv : x.1 = v
      · -- Paths in bin b at v are union of crossOf i over pack i = b -> card ≤ 6 by hpack_sz!
        have hsub : univ.filter (fun f : P' => (s' f = x ∨ t' f = x) ∧ binId' x f = b) ⊆
            (univ.filter (fun i : Idx => pack i = b)).biUnion crossOf := by
          intro f hf
          obtain ⟨hend, hbf⟩ := (mem_filter.mp hf).2
          dsimp [binId'] at hbf; simp only [hxv, ite_true] at hbf
          have horL : s f.1 ∈ L ∨ t f.1 ∈ L := by
            rcases hend with hs' | ht'
            · dsimp [s'] at hs'; by_cases hs : s f.1 ∈ L
              · exact Or.inl hs
              · simp only [hs, dite_false] at hs'
                have h1 : s f.1 = x.1 := congrArg Subtype.val hs'
                have := hls f.1; rw [h1, hxv] at this; omega
            · dsimp [t'] at ht'; by_cases ht : t f.1 ∈ L
              · exact Or.inr ht
              · simp only [ht, dite_false] at ht'
                have h1 : t f.1 = x.1 := congrArg Subtype.val ht'
                have := hlt f.1; rw [h1, hxv] at this; omega
          rw [mem_biUnion]
          dsimp [blockOf] at hbf
          by_cases hs : s f.1 ∈ L
          · simp only [hs, dite_true] at hbf
            refine ⟨⟨⟨s f.1, hs⟩, ⟨binId (s f.1) f.1,
              hblt (s f.1) v (hL_info _ hs).1 (hL_info _ hs).2.symm f.1 (Or.inl rfl)⟩⟩,
              mem_filter.mpr ⟨mem_univ _, hbf⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl, rfl⟩⟩
          · have ht : t f.1 ∈ L := horL.resolve_left hs
            simp only [hs, dite_false, ht, dite_true] at hbf
            refine ⟨⟨⟨t f.1, ht⟩, ⟨binId (t f.1) f.1,
              hblt (t f.1) v (hL_info _ ht).1 (hL_info _ ht).2.symm f.1 (Or.inr rfl)⟩⟩,
              mem_filter.mpr ⟨mem_univ _, hbf⟩, mem_filter.mpr ⟨mem_univ _, Or.inr rfl, rfl⟩⟩
        by_cases hbu : b < u s(v, w)
        · exact le_trans (card_le_card hsub) (le_trans card_biUnion_le (hpack_sz b hbu))
        · have hemp : univ.filter (fun i : Idx => pack i = b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro i hi
            have := hpack_lt i (mem_univ i); have := (mem_filter.mp hi).2; omega
          rw [hemp, biUnion_empty] at hsub
          have h0 := card_le_card hsub; rw [card_empty] at h0; omega
      · have hx1T : T.degree x.1 = 1 := by rwa [← hdeg_other' x hxv]
        have hsub : (univ.filter (fun f : P' => (s' f = x ∨ t' f = x) ∧ binId' x f = b)).image
            Subtype.val ⊆ univ.filter (fun f : P => (s f = x.1 ∨ t f = x.1) ∧ binId x.1 f = b) := by
          intro f hf; obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
          obtain ⟨hend, hbg⟩ := (mem_filter.mp hg).2
          dsimp [binId'] at hbg; simp only [hxv, ite_false] at hbg
          refine mem_filter.mpr ⟨mem_univ _, ?_, hbg⟩
          rcases hend with hs' | ht'
          · dsimp [s'] at hs'; by_cases hs : s g.1 ∈ L
            · simp only [hs, dite_true] at hs'; exact absurd (congrArg Subtype.val hs').symm hxv
            · simp only [hs, dite_false] at hs'; exact Or.inl (congrArg Subtype.val hs')
          · dsimp [t'] at ht'; by_cases ht : t g.1 ∈ L
            · simp only [ht, dite_true] at ht'; exact absurd (congrArg Subtype.val ht').symm hxv
            · simp only [ht, dite_false] at ht'; exact Or.inr (congrArg Subtype.val ht')
        rw [← card_image_of_injective _ Subtype.val_injective]
        exact le_trans (card_le_card hsub) (hbsz x.1 hx1T b)
    · intro x y hxy hx2 hy2
      have hxv : x.1 ≠ v := fun h => by
        have hle : 2 ≤ 1 := calc
          2 ≤ T'.degree x := hx2
          _ = T'.degree ⟨v, hv_notL⟩ := hdeg_eq' (Subtype.ext h)
          _ = 1 := hv'_deg1
        omega
      have hyv : y.1 ≠ v := fun h => by
        have hle : 2 ≤ 1 := calc
          2 ≤ T'.degree y := hy2
          _ = T'.degree ⟨v, hv_notL⟩ := hdeg_eq' (Subtype.ext h)
          _ = 1 := hv'_deg1
        omega
      have hx2T : 2 ≤ T.degree x.1 := by rwa [← hdeg_other' x hxv]
      have hy2T : 2 ≤ T.degree y.1 := by rwa [← hdeg_other' y hyv]
      have hsub : (univ.filter (fun f : P' => UsesTree T' s(x, y) (s' f) (t' f))).image
          Subtype.val ⊆ univ.filter (fun f : P => UsesTree T s(x.1, y.1) (s f) (t f)) := by
        intro f hf; obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
        have hu' := (mem_filter.mp hg).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp [s', t'] at hu'
        by_cases hs : s g.1 ∈ L
        · have ht : t g.1 ∉ L := fun h => g.2 ⟨hs, h⟩
          simp only [hs, dite_true, ht, dite_false] at hu'
          exact ((hleaf_path' (s g.1) hs hv_notL ⟨t g.1, ht⟩).2 s(x, y) hxy).mpr hu'
        · by_cases ht : t g.1 ∈ L
          · simp only [hs, dite_false, ht, dite_true] at hu'
            rw [usesTree_symm]
            exact ((hleaf_path' (t g.1) ht hv_notL ⟨s g.1, hs⟩).2 s(x, y) hxy).mpr
              ((usesTree_symm T' s(x, y) _ _).mp hu')
          · simp only [hs, dite_false, ht] at hu'
            exact (huses_eq' s(x, y) hxy ⟨s g.1, hs⟩ ⟨t g.1, ht⟩).mp hu'
      rw [← card_image_of_injective _ Subtype.val_injective]
      exact le_trans (card_le_card hsub) (hload_int x.1 y.1 hxy hx2T hy2T)
  -- Recurse on T'!
  obtain ⟨col', hcol'_bin, hcol'_cap⟩ := ih V' P' T' hT' u' s' t' binId' hM_lt hvalid'
  -- Local paths P_loc and their endpoints in bin set `Idx`
  let Ploc := {f : P // s f ∈ L ∧ t f ∈ L}
  let uL : Ploc → Idx := fun f =>
    ⟨⟨s f.1, f.2.1⟩, ⟨binId (s f.1) f.1,
      hblt (s f.1) v (hL_info _ f.2.1).1 (hL_info _ f.2.1).2.symm f.1 (Or.inl rfl)⟩⟩
  let vL : Ploc → Idx := fun f =>
    ⟨⟨t f.1, f.2.2⟩, ⟨binId (t f.1) f.1,
      hblt (t f.1) v (hL_info _ f.2.2).1 (hL_info _ f.2.2).2.symm f.1 (Or.inr rfl)⟩⟩
  have huvL : ∀ f : Ploc, uL f ≠ vL f := fun f h =>
    hst f.1 (congrArg (fun i : Idx => i.1.1) h)
  -- For every bin i : Idx, local count + crossing count ≤ 6!
  have hloc_cross_6 : ∀ i : Idx,
      (univ.filter (fun f : Ploc => uL f = i ∨ vL f = i)).card + (crossOf i).card ≤ 6 := by
    intro ⟨⟨a, haL⟩, ⟨b, hb⟩⟩
    let Sloc := (univ.filter (fun f : Ploc => uL f = ⟨⟨a, haL⟩, ⟨b, hb⟩⟩ ∨
      vL f = ⟨⟨a, haL⟩, ⟨b, hb⟩⟩)).image Subtype.val
    let Scross := (crossOf ⟨⟨a, haL⟩, ⟨b, hb⟩⟩).image Subtype.val
    have hdisj : Disjoint Sloc Scross := by
      rw [Finset.disjoint_left]; intro f h1 h2
      obtain ⟨g1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨g2, _, hEq⟩ := mem_image.mp h2
      exact g2.2 (hEq ▸ g1.2)
    have hsub : Sloc ∪ Scross ⊆ univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b) := by
      intro f hf
      rcases mem_union.mp hf with h1 | h2
      · obtain ⟨g, hg, rfl⟩ := mem_image.mp h1
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases (mem_filter.mp hg).2 with hu | hv'
        · have ha' : s g.1 = a := congrArg (fun i : Idx => i.1.1) hu
          have hb' : binId (s g.1) g.1 = b := by
            have := congrArg (fun i : Idx => i.2.1) hu; exact this
          exact ⟨Or.inl ha', ha' ▸ hb'⟩
        · have ha' : t g.1 = a := congrArg (fun i : Idx => i.1.1) hv'
          have hb' : binId (t g.1) g.1 = b := by
            have := congrArg (fun i : Idx => i.2.1) hv'; exact this
          exact ⟨Or.inr ha', ha' ▸ hb'⟩
      · obtain ⟨g, hg, rfl⟩ := mem_image.mp h2
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩
    have hcard := le_trans (card_le_card hsub) (hbsz a (hL_info a haL).1 b)
    rw [card_union_of_disjoint hdisj,
      card_image_of_injective _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective] at hcard
    exact hcard
  -- Complete local paths using bin_completion_a or bin_completion_b!
  have hex_colL : ∃ colL : Ploc → Fin 10,
      (∀ (e : Ploc) (i : Idx), (uL e = i ∨ vL e = i) → ∀ g ∈ crossOf i, colL e ≠ col' g) ∧
      (∀ e1 e2 : Ploc, e1 ≠ e2 →
        (uL e1 = uL e2 ∨ uL e1 = vL e2 ∨ vL e1 = uL e2 ∨ vL e1 = vL e2) → colL e1 ≠ colL e2) := by
    rcases hCaseA with hu1 | hle4
    · -- Subcase u s(v, w) = 1: apply bin_completion_b!
      let Ecross := {g : P' // s g.1 ∈ L ∨ t g.1 ∈ L}
      let uC : Ecross → Idx := fun g =>
        if hs : s g.1.1 ∈ L then
          ⟨⟨s g.1.1, hs⟩, ⟨binId (s g.1.1) g.1.1,
            hblt (s g.1.1) v (hL_info _ hs).1 (hL_info _ hs).2.symm g.1.1 (Or.inl rfl)⟩⟩
        else
          ⟨⟨t g.1.1, g.2.resolve_left hs⟩, ⟨binId (t g.1.1) g.1.1,
            hblt (t g.1.1) v (hL_info _ (g.2.resolve_left hs)).1
              (hL_info _ (g.2.resolve_left hs)).2.symm g.1.1 (Or.inr rfl)⟩⟩
      let colC : Ecross → Fin 10 := fun g => col' g.1
      have hbin0 : ∀ g : Ecross, (s' g.1 = ⟨v, hv_notL⟩ ∨ t' g.1 = ⟨v, hv_notL⟩) ∧
          binId' ⟨v, hv_notL⟩ g.1 = 0 := by
        intro g
        constructor
        · rcases g.2 with hs | ht
          · left; dsimp [s']; simp only [hs, dite_true]
          · right; dsimp [t']; simp only [ht, dite_true]
        · have hlt1 := hvalid'.2.2.2.2.1 ⟨v, hv_notL⟩ ⟨w, hw_notL⟩ hv'_deg1 hv'_adjw g.1
            (by rcases g.2 with hs | ht
                · left; dsimp [s']; simp only [hs, dite_true]
                · right; dsimp [t']; simp only [ht, dite_true])
          have hu_eq : u' s(⟨v, hv_notL⟩, ⟨w, hw_notL⟩) = 1 := hu1
          omega
      have hcross6 : Fintype.card Ecross ≤ 6 := by
        have hsub : (univ : Finset Ecross).image Subtype.val ⊆
            univ.filter (fun g : P' => (s' g = ⟨v, hv_notL⟩ ∨ t' g = ⟨v, hv_notL⟩) ∧
              binId' ⟨v, hv_notL⟩ g = 0) := by
          intro g hg; obtain ⟨e, _, rfl⟩ := mem_image.mp hg
          exact mem_filter.mpr ⟨mem_univ _, hbin0 e⟩
        rw [← card_univ, ← card_image_of_injective _ Subtype.val_injective]
        exact le_trans (card_le_card hsub) (hvalid'.2.2.2.2.2.1 ⟨v, hv_notL⟩ hv'_deg1 0)
      have hcross_inj : Function.Injective colC := by
        intro g1 g2 hEq; by_contra hne
        exact hcol'_bin ⟨v, hv_notL⟩ hv'_deg1 g1.1 g2.1 (fun h => hne (Subtype.ext h))
          (hbin0 g1).1 (hbin0 g2).1 ((hbin0 g1).2.trans (hbin0 g2).2.symm) hEq
      have hdeg_b : ∀ i : Idx,
          (univ.filter (fun f : Ploc => uL f = i ∨ vL f = i)).card +
          (univ.filter (fun g : Ecross => uC g = i)).card ≤ 6 := by
        intro i
        have hce : (univ.filter (fun g : Ecross => uC g = i)).card ≤ (crossOf i).card := by
          have hsub : (univ.filter (fun g : Ecross => uC g = i)).image Subtype.val ⊆ crossOf i := by
            intro g hg; obtain ⟨e, he, rfl⟩ := mem_image.mp hg
            have huCe := (mem_filter.mp he).2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp [uC] at huCe
            by_cases hs : s e.1.1 ∈ L
            · simp only [hs, dite_true] at huCe
              have ha' : s e.1.1 = i.1.1 := congrArg (fun j : Idx => j.1.1) huCe
              have hb' : binId (s e.1.1) e.1.1 = i.2.1 := congrArg (fun j : Idx => j.2.1) huCe
              rw [ha'] at hb'; exact ⟨Or.inl ha', hb'⟩
            · simp only [hs, dite_false] at huCe
              have ha' : t e.1.1 = i.1.1 := congrArg (fun j : Idx => j.1.1) huCe
              have hb' : binId (t e.1.1) e.1.1 = i.2.1 := congrArg (fun j : Idx => j.2.1) huCe
              rw [ha'] at hb'; exact ⟨Or.inr ha', hb'⟩
          rw [← card_image_of_injective _ Subtype.val_injective]
          exact card_le_card hsub
        have := hloc_cross_6 i; omega
      obtain ⟨colL, hcolL_c, hcolL_l⟩ :=
        bin_completion_b uL vL huvL uC colC hcross6 hcross_inj hdeg_b
      refine ⟨colL, ?_, hcolL_l⟩
      intro e i hor g hg
      obtain ⟨hor_g, hbg⟩ := (mem_filter.mp hg).2
      have hgL : s g.1 ∈ L ∨ t g.1 ∈ L := by
        rcases hor_g with h | h
        · exact Or.inl (h ▸ i.1.2)
        · exact Or.inr (h ▸ i.1.2)
      have huCg : uC ⟨g, hgL⟩ = i := by
        dsimp [uC]
        by_cases hs : s g.1 ∈ L
        · simp only [hs, dite_true]
          have hsg : s g.1 = i.1.1 := by
            rcases hor_g with h | h
            · exact h
            · exact absurd ⟨hs, h ▸ i.1.2⟩ g.2
          cases i with | mk ia ib =>
          dsimp at hsg hbg ⊢
          have h1 : (⟨s g.1, hs⟩ : L) = ia := Subtype.ext hsg
          subst h1; congr 1; exact Fin.ext hbg
        · simp only [hs, dite_false]
          have htg : t g.1 = i.1.1 := by
            rcases hor_g with h | h
            · exact absurd (h ▸ i.1.2) hs
            · exact h
          cases i with | mk ia ib =>
          dsimp at htg hbg ⊢
          have h1 : (⟨t g.1, hgL.resolve_left hs⟩ : L) = ia := Subtype.ext htg
          subst h1; congr 1; exact Fin.ext hbg
      exact hcolL_c e ⟨g, hgL⟩ (by
        rcases hor with h | h
        · exact Or.inl (h.trans huCg.symm)
        · exact Or.inr (h.trans huCg.symm))
    · -- Subcase every bin at L has ≤ 4 crossing paths: apply bin_completion_a!
      let K : Idx → Finset (Fin 10) := fun i => (crossOf i).image col'
      have hK4 : ∀ i : Idx, (K i).card ≤ 4 := by
        intro ⟨⟨a, haL⟩, ⟨b, hb⟩⟩
        refine le_trans card_image_le ?_
        have hsub : (crossOf ⟨⟨a, haL⟩, ⟨b, hb⟩⟩).image Subtype.val ⊆
            univ.filter (fun f : P => ¬ (s f ∈ L ∧ t f ∈ L) ∧ (s f = a ∨ t f = a) ∧
              binId a f = b) := by
          intro f hf; obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
          exact mem_filter.mpr ⟨mem_univ _, g.2, (mem_filter.mp hg).2⟩
        rw [← card_image_of_injective _ Subtype.val_injective]
        exact le_trans (card_le_card hsub) (hle4 a haL b hb)
      have hdeg_a : ∀ i : Idx,
          (univ.filter (fun f : Ploc => uL f = i ∨ vL f = i)).card + (K i).card ≤ 6 := fun i =>
        le_trans (Nat.add_le_add_left card_image_le _) (hloc_cross_6 i)
      obtain ⟨colL, hcolL_K, hcolL_l⟩ := bin_completion_a uL vL huvL K hK4 hdeg_a
      refine ⟨colL, ?_, hcolL_l⟩
      intro e i hor g hg heq
      have hmem : colL e ∈ K i := mem_image.mpr ⟨g, hg, heq.symm⟩
      rcases hor with hu | hv'
      · exact (hcolL_K e).1 (hu ▸ hmem)
      · exact (hcolL_K e).2 (hv' ▸ hmem)
  obtain ⟨colL, hcolL_c, hcolL_l⟩ := hex_colL
  have hIdx_eq : ∀ (i1 i2 : Idx), i1.1.1 = i2.1.1 → i1.2.1 = i2.2.1 → i1 = i2 := by
    rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ h1 h2
    dsimp at h1 h2; subst h1; congr 1; exact Fin.ext h2
  -- Assemble full coloring col : P → Fin 10!
  let col : P → Fin 10 := fun f =>
    if h : s f ∈ L ∧ t f ∈ L then colL ⟨f, h⟩ else col' ⟨f, h⟩
  have hbin_col : ∀ x : V, T.degree x = 1 → ∀ f1 f2 : P, f1 ≠ f2 →
      (s f1 = x ∨ t f1 = x) → (s f2 = x ∨ t f2 = x) →
      binId x f1 = binId x f2 → col f1 ≠ col f2 := by
    intro x hx1 f1 f2 hne h1 h2 hbeq
    by_cases hxL : x ∈ L
    · let b : ℕ := binId x f1
      have hblt_x : b < u s(x, v) := hblt x v hx1 (hL_info x hxL).2.symm f1 h1
      let idx : Idx := ⟨⟨x, hxL⟩, ⟨b, hblt_x⟩⟩
      by_cases hl1 : s f1 ∈ L ∧ t f1 ∈ L <;> by_cases hl2 : s f2 ∈ L ∧ t f2 ∈ L
      · have hc1 : col f1 = colL ⟨f1, hl1⟩ := by simp [col, hl1]
        have hc2 : col f2 = colL ⟨f2, hl2⟩ := by simp [col, hl2]
        rw [hc1, hc2]
        have hu1 : uL ⟨f1, hl1⟩ = idx ∨ vL ⟨f1, hl1⟩ = idx := by
          rcases h1 with hs1 | ht1
          · exact Or.inl (hIdx_eq _ _ hs1 (by simp [uL, idx, hs1, b]))
          · exact Or.inr (hIdx_eq _ _ ht1 (by simp [vL, idx, ht1, b]))
        have hu2 : uL ⟨f2, hl2⟩ = idx ∨ vL ⟨f2, hl2⟩ = idx := by
          rcases h2 with hs2 | ht2
          · exact Or.inl (hIdx_eq _ _ hs2 (by simp [uL, idx, hs2, b, hbeq]))
          · exact Or.inr (hIdx_eq _ _ ht2 (by simp [vL, idx, ht2, b, hbeq]))
        apply hcolL_l ⟨f1, hl1⟩ ⟨f2, hl2⟩ (fun h => hne (congrArg Subtype.val h))
        rcases hu1 with ha | ha <;> rcases hu2 with hb | hb
        · exact Or.inl (ha.trans hb.symm)
        · exact Or.inr (Or.inl (ha.trans hb.symm))
        · exact Or.inr (Or.inr (Or.inl (ha.trans hb.symm)))
        · exact Or.inr (Or.inr (Or.inr (ha.trans hb.symm)))
      · have hc1 : col f1 = colL ⟨f1, hl1⟩ := by simp [col, hl1]
        have hc2 : col f2 = col' ⟨f2, hl2⟩ := by simp [col, hl2]
        rw [hc1, hc2]
        have hu1 : uL ⟨f1, hl1⟩ = idx ∨ vL ⟨f1, hl1⟩ = idx := by
          rcases h1 with hs1 | ht1
          · exact Or.inl (hIdx_eq _ _ hs1 (by simp [uL, idx, hs1, b]))
          · exact Or.inr (hIdx_eq _ _ ht1 (by simp [vL, idx, ht1, b]))
        exact hcolL_c ⟨f1, hl1⟩ idx hu1 ⟨f2, hl2⟩ (mem_filter.mpr ⟨mem_univ _, h2, hbeq.symm⟩)
      · have hc1 : col f1 = col' ⟨f1, hl1⟩ := by simp [col, hl1]
        have hc2 : col f2 = colL ⟨f2, hl2⟩ := by simp [col, hl2]
        rw [hc1, hc2]
        have hu2 : uL ⟨f2, hl2⟩ = idx ∨ vL ⟨f2, hl2⟩ = idx := by
          rcases h2 with hs2 | ht2
          · exact Or.inl (hIdx_eq _ _ hs2 (by simp [uL, idx, hs2, b, hbeq]))
          · exact Or.inr (hIdx_eq _ _ ht2 (by simp [vL, idx, ht2, b, hbeq]))
        exact (hcolL_c ⟨f2, hl2⟩ idx hu2 ⟨f1, hl1⟩ (mem_filter.mpr ⟨mem_univ _, h1, rfl⟩)).symm
      · have hc1 : col f1 = col' ⟨f1, hl1⟩ := by simp [col, hl1]
        have hc2 : col f2 = col' ⟨f2, hl2⟩ := by simp [col, hl2]
        rw [hc1, hc2]
        -- Both crossing paths in the SAME block idx -> packed into the SAME bin at v in T'!
        have hv1 : s' ⟨f1, hl1⟩ = ⟨v, hv_notL⟩ ∨ t' ⟨f1, hl1⟩ = ⟨v, hv_notL⟩ := by
          rcases h1 with hs1 | ht1
          · left; dsimp [s']; simp only [hs1 ▸ hxL, dite_true]
          · right; dsimp [t']; simp only [ht1 ▸ hxL, dite_true]
        have hv2 : s' ⟨f2, hl2⟩ = ⟨v, hv_notL⟩ ∨ t' ⟨f2, hl2⟩ = ⟨v, hv_notL⟩ := by
          rcases h2 with hs2 | ht2
          · left; dsimp [s']; simp only [hs2 ▸ hxL, dite_true]
          · right; dsimp [t']; simp only [ht2 ▸ hxL, dite_true]
        have hblk1 : blockOf ⟨f1, hl1⟩ = some idx := by
          dsimp [blockOf]
          rcases h1 with hs1 | ht1
          · simp only [hs1 ▸ hxL, dite_true]
            exact congrArg some (hIdx_eq _ _ hs1 (by simp [idx, hs1, b]))
          · have hns : s f1 ∉ L := fun h => hl1 ⟨h, ht1 ▸ hxL⟩
            simp only [hns, dite_false, ht1 ▸ hxL, dite_true]
            exact congrArg some (hIdx_eq _ _ ht1 (by simp [idx, ht1, b]))
        have hblk2 : blockOf ⟨f2, hl2⟩ = some idx := by
          dsimp [blockOf]
          rcases h2 with hs2 | ht2
          · simp only [hs2 ▸ hxL, dite_true]
            exact congrArg some (hIdx_eq _ _ hs2 (by simp [idx, hs2, b, hbeq]))
          · have hns : s f2 ∉ L := fun h => hl2 ⟨h, ht2 ▸ hxL⟩
            simp only [hns, dite_false, ht2 ▸ hxL, dite_true]
            exact congrArg some (hIdx_eq _ _ ht2 (by simp [idx, ht2, b, hbeq]))
        have hbv : binId' ⟨v, hv_notL⟩ ⟨f1, hl1⟩ = binId' ⟨v, hv_notL⟩ ⟨f2, hl2⟩ := by
          dsimp [binId']; simp only [ite_true, hblk1, hblk2]
        exact hcol'_bin ⟨v, hv_notL⟩ hv'_deg1 ⟨f1, hl1⟩ ⟨f2, hl2⟩
          (fun h => hne (congrArg Subtype.val h)) hv1 hv2 hbv
    · -- x ∉ L: neither f1 nor f2 is local, and x ≠ v since T.degree x = 1!
      have hxv : x ≠ v := fun h => by rw [h] at hx1; omega
      have hnl1 : ¬ (s f1 ∈ L ∧ t f1 ∈ L) := fun ⟨hs, ht⟩ => by
        rcases h1 with h | h <;> exact hxL (h ▸ ‹_›)
      have hnl2 : ¬ (s f2 ∈ L ∧ t f2 ∈ L) := fun ⟨hs, ht⟩ => by
        rcases h2 with h | h <;> exact hxL (h ▸ ‹_›)
      have hc1 : col f1 = col' ⟨f1, hnl1⟩ := by simp [col, hnl1]
      have hc2 : col f2 = col' ⟨f2, hnl2⟩ := by simp [col, hnl2]
      rw [hc1, hc2]
      have hx1' : T'.degree ⟨x, hxL⟩ = 1 := by rw [hdeg_other' ⟨x, hxL⟩ hxv]; exact hx1
      have h1' : s' ⟨f1, hnl1⟩ = ⟨x, hxL⟩ ∨ t' ⟨f1, hnl1⟩ = ⟨x, hxL⟩ := by
        rcases h1 with hs1 | ht1
        · left; dsimp [s']; simp only [hs1 ▸ hxL, dite_false]; exact Subtype.ext hs1
        · right; dsimp [t']; simp only [ht1 ▸ hxL, dite_false]; exact Subtype.ext ht1
      have h2' : s' ⟨f2, hnl2⟩ = ⟨x, hxL⟩ ∨ t' ⟨f2, hnl2⟩ = ⟨x, hxL⟩ := by
        rcases h2 with hs2 | ht2
        · left; dsimp [s']; simp only [hs2 ▸ hxL, dite_false]; exact Subtype.ext hs2
        · right; dsimp [t']; simp only [ht2 ▸ hxL, dite_false]; exact Subtype.ext ht2
      have hbeq' : binId' ⟨x, hxL⟩ ⟨f1, hnl1⟩ = binId' ⟨x, hxL⟩ ⟨f2, hnl2⟩ := by
        dsimp [binId']; simp only [hxv, ite_false]; exact hbeq
      exact hcol'_bin ⟨x, hxL⟩ hx1' ⟨f1, hnl1⟩ ⟨f2, hnl2⟩
        (fun h => hne (congrArg Subtype.val h)) h1' h2' hbeq'
  refine ⟨col, hbin_col, ?_⟩
  intro e he c
  obtain ⟨x, y⟩ := e
  have hxy : T.Adj x y := he
  by_cases hxL : x ∈ L
  · have hy_eq : y = v := leaf_unique_neighbor (hL_info x hxL).2.symm (hL_info x hxL).1 y hxy
    subst y
    exact leaf_edge_color_cap hT (hL_info x hxL).1 hxy u s t hst binId col
      (hblt x v (hL_info x hxL).1 hxy) (hbin_col x (hL_info x hxL).1) c
  · by_cases hyL : y ∈ L
    · have hx_eq : x = v := leaf_unique_neighbor (hL_info y hyL).2.symm (hL_info y hyL).1 x hxy.symm
      subst x
      have hcap := leaf_edge_color_cap hT (hL_info y hyL).1 hxy.symm u s t hst binId col
        (hblt y v (hL_info y hyL).1 hxy.symm) (hbin_col y (hL_info y hyL).1) c
      simpa [Sym2.eq_swap] using hcap
    · -- Edge e = s(x, y) is an edge of T' (no local path uses it)!
      let e' : Sym2 V' := s(⟨x, hxL⟩, ⟨y, hyL⟩)
      have he' : e' ∈ T'.edgeSet := hxy
      have hsub : univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f) ∧ col f = c) ⊆
          (univ.filter (fun g : P' => UsesTree T' e' (s' g) (t' g) ∧ col' g = c)).image
            Subtype.val := by
        intro f hf
        obtain ⟨huse, hcolf⟩ := (mem_filter.mp hf).2
        have hnl : ¬ (s f ∈ L ∧ t f ∈ L) := fun ⟨hs, ht⟩ =>
          hloc_nuse' (s f) (t f) hs ht e' he' huse
        refine mem_image.mpr ⟨⟨f, hnl⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
        · dsimp [s', t']
          by_cases hs : s f ∈ L
          · have ht : t f ∉ L := fun h => hnl ⟨hs, h⟩
            simp only [hs, dite_true, ht, dite_false]
            exact ((hleaf_path' (s f) hs hv_notL ⟨t f, ht⟩).2 e' he').mp huse
          · by_cases ht : t f ∈ L
            · simp only [hs, dite_false, ht, dite_true]
              rw [usesTree_symm]
              exact ((hleaf_path' (t f) ht hv_notL ⟨s f, hs⟩).2 e' he').mp
                ((usesTree_symm T s(x, y) _ _).mp huse)
            · simp only [hs, dite_false, ht]
              exact (huses_eq' e' he' ⟨s f, hs⟩ ⟨t f, ht⟩).mpr huse
        · dsimp [col] at hcolf; simp only [hnl, dite_false] at hcolf; exact hcolf
      exact le_trans (card_le_card hsub)
        (le_trans card_image_le (hcol'_cap e' he' c))

-- Helper: Case B1 of Harb Theorem 5.2 (`u_vw ≥ 2`, `u_av = 1`, reattach leaf `a` to `w`)!
private lemma ten_color_caseB1 {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {T : SimpleGraph V} (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ)
    (hv : TenColorValid T u s t binId)
    {v w a : V} (hvw : T.Adj v w) (hv2 : 2 ≤ T.degree v) (hw2 : 2 ≤ T.degree w)
    (hav : T.Adj a v) (ha1 : T.degree a = 1) (haw : a ≠ w)
    (huvw2 : 2 ≤ u s(v, w)) (huav1 : u s(a, v) = 1)
    (hcross5 : 5 ≤ (univ.filter (fun f : P =>
      (s f = a ∨ t f = a) ∧ UsesTree T s(v, w) (s f) (t f))).card)
    (ih : TenColorIH (treeMeasure hT s t)) :
    ∃ col : P → Fin 10, TenColorSol T u s t binId col := by
  obtain ⟨hupos, hls, hlt, hst, hblt, hbsz, hload_int⟩ := hv
  let T' := reattachGraph T a v w
  obtain ⟨hT', hcard_e, ha1', haw', hdeg_v', hdeg_w', hdeg_other', hpath_noa', hpath_a'⟩ :=
    tree_reattach_leaf hT ha1 hav hvw haw
  have hne_aw : ¬ T.Adj a w := fun h => hvw.ne.symm (leaf_unique_neighbor hav ha1 w h)
  have hbin0_a : ∀ f : P, (s f = a ∨ t f = a) → binId a f = 0 := fun f h => by
    have := hblt a v ha1 hav f h; omega
  have ha_tot6 : (univ.filter (fun f : P => s f = a ∨ t f = a)).card ≤ 6 := by
    have hsub : univ.filter (fun f : P => s f = a ∨ t f = a) ⊆
        univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = 0) := fun f hf =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2, hbin0_a f (mem_filter.mp hf).2⟩
    exact le_trans (card_le_card hsub) (hbsz a ha1 0)
  let FaC := univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ UsesTree T s(v, w) (s f) (t f))
  let FaL := univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ ¬ UsesTree T s(v, w) (s f) (t f))
  have hFaL1 : FaL.card ≤ 1 := by
    have hdisj : Disjoint FaC FaL := by
      rw [Finset.disjoint_left]; intro f h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hsub : FaC ∪ FaL ⊆ univ.filter (fun f : P => s f = a ∨ t f = a) := by
      intro f hf; rcases mem_union.mp hf with h | h <;>
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
    have := le_trans (card_le_card hsub) ha_tot6
    rw [card_union_of_disjoint hdisj] at this
    have hFaC5 : 5 ≤ FaC.card := hcross5; omega
  let u' : Sym2 V → ℕ := fun e =>
    if e = s(a, w) then 1 else if e = s(v, w) then u s(v, w) - 1 else u e
  have hne_aw_vw : s(a, w) ≠ s(v, w) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hav.ne h1
    · exact haw h1
  -- Measure strictly decreases: Δ|E| = 0, Δ∑len = |FaL| - |FaC| ≤ 1 - 5 = -4!
  have hM_lt : treeMeasure hT' s t < treeMeasure hT s t := by
    dsimp [treeMeasure]
    rw [hcard_e]
    have hlen_f : ∀ f : P,
        (uniquePath hT' (s f) (t f)).length + (if f ∈ FaC then 1 else 0) =
        (uniquePath hT (s f) (t f)).length + (if f ∈ FaL then 1 else 0) := by
      intro f
      by_cases hsa : s f = a
      · have hta : t f ≠ a := fun h => hst f (hsa.trans h.symm)
        by_cases hu : UsesTree T s(v, w) (s f) (t f)
        · have hC : f ∈ FaC := mem_filter.mpr ⟨mem_univ _, Or.inl hsa, hu⟩
          have hL : f ∉ FaL := fun h => (mem_filter.mp h).2.2 hu
          simp only [hC, ite_true, hL, ite_false, add_zero]
          have h1 := ((hpath_a' (t f) hta).1 (hsa ▸ hu)).1
          rw [hsa]; exact h1
        · have hC : f ∉ FaC := fun h => hu (mem_filter.mp h).2.2
          have hL : f ∈ FaL := mem_filter.mpr ⟨mem_univ _, Or.inl hsa, hu⟩
          simp only [hC, ite_false, hL, ite_true, add_zero]
          have h1 := ((hpath_a' (t f) hta).2 (hsa ▸ hu)).1
          rw [hsa]; exact h1
      · by_cases hta : t f = a
        · by_cases hu : UsesTree T s(v, w) (s f) (t f)
          · have hC : f ∈ FaC := mem_filter.mpr ⟨mem_univ _, Or.inr hta, hu⟩
            have hL : f ∉ FaL := fun h => (mem_filter.mp h).2.2 hu
            simp only [hC, ite_true, hL, ite_false, add_zero]
            have h1 := ((hpath_a' (s f) hsa).1 (hta ▸ (usesTree_symm T s(v, w) _ _).mp hu)).1
            have hsym1 : (uniquePath hT' (s f) (t f)).length = (uniquePath hT' a (s f)).length := by
              rw [hta, uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            have hsym2 : (uniquePath hT (s f) (t f)).length = (uniquePath hT a (s f)).length := by
              rw [hta, uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            rw [hsym1, hsym2]; exact h1
          · have hC : f ∉ FaC := fun h => hu (mem_filter.mp h).2.2
            have hL : f ∈ FaL := mem_filter.mpr ⟨mem_univ _, Or.inr hta, hu⟩
            simp only [hC, ite_false, hL, ite_true, add_zero]
            have h1 := ((hpath_a' (s f) hsa).2
              (fun h => hu ((usesTree_symm T s(v, w) _ _).mpr (hta ▸ h)))).1
            have hsym1 : (uniquePath hT' (s f) (t f)).length = (uniquePath hT' a (s f)).length := by
              rw [hta, uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            have hsym2 : (uniquePath hT (s f) (t f)).length = (uniquePath hT a (s f)).length := by
              rw [hta, uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
            rw [hsym1, hsym2]; exact h1
        · have hC : f ∉ FaC := fun h => by
            rcases (mem_filter.mp h).2.1 with h1 | h1 <;> [exact hsa h1; exact hta h1]
          have hL : f ∉ FaL := fun h => by
            rcases (mem_filter.mp h).2.1 with h1 | h1 <;> [exact hsa h1; exact hta h1]
          simp only [hC, ite_false, hL, add_zero]
          exact (hpath_noa' (s f) (t f) hsa hta).1
    have hsum := sum_congr (rfl : (univ : Finset P) = univ) (fun f _ => hlen_f f)
    simp only [sum_add_distrib, sum_boole, Nat.cast_id] at hsum
    have hfc : (univ.filter (fun f => f ∈ FaC)).card = FaC.card := by congr 1; ext f; simp
    have hfl : (univ.filter (fun f => f ∈ FaL)).card = FaL.card := by congr 1; ext f; simp
    have hFaC5 : 5 ≤ FaC.card := hcross5
    rw [hfc, hfl] at hsum; omega
  -- Helper: any vertex x ≠ a, v, w has unchanged degree and neighbor in T'
  have hvalid' : TenColorValid T' u' s t binId := by
    refine ⟨?_, ?_, ?_, hst, ?_, ?_, ?_⟩
    · intro e he; obtain ⟨x, y⟩ := e
      dsimp [u']
      by_cases h1 : s(x, y) = s(a, w)
      · simp only [h1, ite_true]; omega
      · simp only [h1, ite_false]
        by_cases h2 : s(x, y) = s(v, w)
        · simp only [h2, ite_true]; omega
        · simp only [h2, ite_false]
          have hxyT : T.Adj x y := by
            rcases he with ⟨hTxy, _⟩ | ⟨hEq, _⟩
            · exact hTxy
            · exact absurd hEq h1
          exact hupos s(x, y) hxyT
    · intro f
      by_cases hsa : s f = a
      · exact hsa ▸ ha1'
      · have hsv : s f ≠ v := fun h => by have := hls f; rw [h] at this; omega
        have hsw : s f ≠ w := fun h => by have := hls f; rw [h] at this; omega
        rw [hdeg_other' (s f) hsa hsv hsw]; exact hls f
    · intro f
      by_cases hta : t f = a
      · exact hta ▸ ha1'
      · have htv : t f ≠ v := fun h => by have := hlt f; rw [h] at this; omega
        have htw : t f ≠ w := fun h => by have := hlt f; rw [h] at this; omega
        rw [hdeg_other' (t f) hta htv htw]; exact hlt f
    · intro x y hx1 hxy f hend
      by_cases hxa : x = a
      · subst hxa
        have hyw : y = w := leaf_unique_neighbor haw' ha1' y hxy
        rw [hyw]; dsimp [u']; simp only [ite_true]; rw [hbin0_a f hend]; omega
      · have hxv : x ≠ v := fun h => by
          rcases hend with hs | ht
          · have := hls f; rw [hs, h] at this; omega
          · have := hlt f; rw [ht, h] at this; omega
        have hxw : x ≠ w := fun h => by rw [h, hdeg_w'] at hx1; omega
        have hx1T : T.degree x = 1 := by rw [← hdeg_other' x hxa hxv hxw]; exact hx1
        have hxyT : T.Adj x y := by
          rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exfalso; rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hxa h
            · exact hxw h
        have hne1 : s(x, y) ≠ s(a, w) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxa h1; exact hxw h1]
        have hne2 : s(x, y) ≠ s(v, w) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxv h1; exact hxw h1]
        dsimp [u']; simp only [hne1, ite_false, hne2]
        exact hblt x y hx1T hxyT f hend
    · intro x hx1 b
      by_cases hxa : x = a
      · exact hxa ▸ hbsz a ha1 b
      · by_cases hxv : x = v
        · have hemp : univ.filter (fun f : P => (s f = x ∨ t f = x) ∧ binId x f = b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro f hf
            rcases (mem_filter.mp hf).2.1 with h | h
            · have := hls f; rw [h, hxv] at this; omega
            · have := hlt f; rw [h, hxv] at this; omega
          rw [hemp, card_empty]; omega
        · have hxw : x ≠ w := fun h => by rw [h, hdeg_w'] at hx1; omega
          exact hbsz x (by rw [← hdeg_other' x hxa hxv hxw]; exact hx1) b
    · intro x y hxy hx2 hy2
      have hxa : x ≠ a := fun h => by rw [h, ha1'] at hx2; omega
      have hya : y ≠ a := fun h => by rw [h, ha1'] at hy2; omega
      have hne_aw' : s(x, y) ≠ s(a, w) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hxa h1; exact hya h2]
      have hne_av' : s(x, y) ≠ s(a, v) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hxa h1; exact hya h2]
      by_cases hvw_eq : s(x, y) = s(v, w)
      · rw [hvw_eq]
        dsimp [u']; simp only [hne_aw_vw.symm, ite_false, ite_true]
        -- Load on s(v, w) in T' = old - |FaC| + |FaL| ≤ (4*u_vw + 2) - 5 + 1 = 4*(u_vw - 1) + 2
        let S_old := univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f))
        let S_new := univ.filter (fun f : P => UsesTree T' s(v, w) (s f) (t f))
        have hnew_sub : S_new ⊆ (S_old \ FaC) ∪ FaL := by
          intro f hf
          have hu' := (mem_filter.mp hf).2
          by_cases hsa : s f = a
          · have hta : t f ≠ a := fun h => hst f (hsa.trans h.symm)
            have hnu : ¬ UsesTree T s(v, w) (s f) (t f) := fun hu => by
              have hu_a : UsesTree T s(v, w) a (t f) := hsa ▸ hu
              have hu'_a : UsesTree T' s(v, w) a (t f) := hsa ▸ hu'
              exact ((hpath_a' (t f) hta).1 hu_a).2.1 hu'_a
            exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl hsa, hnu⟩)
          · by_cases hta : t f = a
            · have hnu : ¬ UsesTree T s(v, w) (s f) (t f) := fun hu => by
                have hu_a : UsesTree T s(v, w) a (s f) := hta ▸ (usesTree_symm T s(v, w) _ _).mp hu
                have hu'_a : UsesTree T' s(v, w) a (s f) :=
                  hta ▸ (usesTree_symm T' s(v, w) _ _).mp hu'
                exact ((hpath_a' (s f) hsa).1 hu_a).2.1 hu'_a
              exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr hta, hnu⟩)
            · have hu : UsesTree T s(v, w) (s f) (t f) := by
                rw [usesTree_iff_mem_edges_uniquePath hT, ← (hpath_noa' (s f) (t f) hsa hta).2]
                exact (usesTree_iff_mem_edges_uniquePath hT' _ _ _).mp hu'
              refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu⟩, ?_⟩)
              intro hc; rcases (mem_filter.mp hc).2.1 with h | h <;> [exact hsa h; exact hta h]
        have hFaC_sub : FaC ⊆ S_old := fun f hf =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2⟩
        have hcard_le := le_trans (card_le_card hnew_sub) (card_union_le _ _)
        have hsdiff := card_sdiff_add_card_eq_card hFaC_sub
        have hold_le := hload_int v w hvw hv2 hw2
        have hFaC5 : 5 ≤ FaC.card := hcross5
        dsimp [S_old, S_new] at hcard_le hsdiff ⊢
        omega
      · -- Other internal edge e ≠ s(v, w), s(a, v), s(a, w): exact same load as in T!
        dsimp [u']; simp only [hne_aw', ite_false, hvw_eq]
        have hxyT : T.Adj x y := by
          rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd h1 hne_aw'
        have hx2T : 2 ≤ T.degree x := by
          by_cases hxv : x = v
          · exact hxv ▸ hv2
          · by_cases hxw : x = w
            · exact hxw ▸ hw2
            · rw [← hdeg_other' x hxa hxv hxw]; exact hx2
        have hy2T : 2 ≤ T.degree y := by
          by_cases hyv : y = v
          · exact hyv ▸ hv2
          · by_cases hyw : y = w
            · exact hyw ▸ hw2
            · rw [← hdeg_other' y hya hyv hyw]; exact hy2
        have heq_f : univ.filter (fun f : P => UsesTree T' s(x, y) (s f) (t f)) =
            univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f)) := by
          ext f; simp only [mem_filter, mem_univ, true_and]
          by_cases hsa : s f = a
          · have hta : t f ≠ a := fun h => hst f (hsa.trans h.symm)
            rw [hsa]
            by_cases hu : UsesTree T s(v, w) a (t f)
            · exact ((hpath_a' (t f) hta).1 hu).2.2 s(x, y) hne_av' hne_aw' hvw_eq
            · exact ((hpath_a' (t f) hta).2 hu).2.2 s(x, y) hne_av' hne_aw' hvw_eq
          · by_cases hta : t f = a
            · rw [hta, usesTree_symm T' s(x, y), usesTree_symm T s(x, y)]
              by_cases hu : UsesTree T s(v, w) a (s f)
              · exact ((hpath_a' (s f) hsa).1 hu).2.2 s(x, y) hne_av' hne_aw' hvw_eq
              · exact ((hpath_a' (s f) hsa).2 hu).2.2 s(x, y) hne_av' hne_aw' hvw_eq
            · rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
                (hpath_noa' (s f) (t f) hsa hta).2]
        rw [heq_f]; exact hload_int x y hxyT hx2T hy2T
  -- Recurse on T'!
  obtain ⟨col, hcol_bin', hcol_cap'⟩ := ih V P T' hT' u' s t binId hM_lt hvalid'
  -- Verify TenColorSol on T!
  have hbin_col : ∀ x : V, T.degree x = 1 → ∀ f1 f2 : P, f1 ≠ f2 →
      (s f1 = x ∨ t f1 = x) → (s f2 = x ∨ t f2 = x) →
      binId x f1 = binId x f2 → col f1 ≠ col f2 := by
    intro x hx1 f1 f2 hne h1 h2 hbeq
    by_cases hxa : x = a
    · exact hcol_bin' a ha1' f1 f2 hne (hxa ▸ h1) (hxa ▸ h2) (hxa ▸ hbeq)
    · have hxv : x ≠ v := fun h => by rw [h] at hx1; omega
      have hxw : x ≠ w := fun h => by rw [h] at hx1; omega
      exact hcol_bin' x (by rw [hdeg_other' x hxa hxv hxw]; exact hx1) f1 f2 hne h1 h2 hbeq
  refine ⟨col, hbin_col, ?_⟩
  intro e he c
  obtain ⟨x, y⟩ := e
  have hxy : T.Adj x y := he
  change (univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f) ∧ col f = c)).card ≤ u s(x, y)
  by_cases hav_eq : s(x, y) = s(a, v)
  · rw [hav_eq]
    exact leaf_edge_color_cap hT ha1 hav u s t hst binId col (hblt a v ha1 hav) (hbin_col a ha1) c
  · by_cases hvw_eq : s(x, y) = s(v, w)
    · rw [hvw_eq]
      -- Split color-c paths on s(v, w) in T: not touching a (≤ u_vw - 1 in T') + touching a (≤ 1)
      let S1 := univ.filter (fun f : P => UsesTree T' s(v, w) (s f) (t f) ∧ col f = c)
      let S2 := univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ col f = c)
      have hsub : univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f) ∧ col f = c) ⊆
          S1 ∪ S2 := by
        intro f hf; obtain ⟨huse, hcolf⟩ := (mem_filter.mp hf).2
        by_cases ha_end : s f = a ∨ t f = a
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha_end, hcolf⟩)
        · push Not at ha_end
          refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_, hcolf⟩)
          rw [usesTree_iff_mem_edges_uniquePath hT', (hpath_noa' (s f) (t f) ha_end.1 ha_end.2).2]
          exact (usesTree_iff_mem_edges_uniquePath hT _ _ _).mp huse
      have hS1_le : S1.card ≤ u s(v, w) - 1 := by
        have hvw' : T'.Adj v w := Or.inl ⟨hvw, fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hav.ne.symm h1
          · exact haw h2.symm⟩
        have hcap := hcol_cap' s(v, w) hvw' c
        dsimp [u'] at hcap; simp only [hne_aw_vw.symm, ite_false, ite_true] at hcap; exact hcap
      have hS2_le : S2.card ≤ 1 := by
        apply card_le_one.mpr; intro f1 hf1 f2 hf2
        by_contra hne
        obtain ⟨he1, hc1⟩ := (mem_filter.mp hf1).2
        obtain ⟨he2, hc2⟩ := (mem_filter.mp hf2).2
        exact hbin_col a ha1 f1 f2 hne he1 he2 ((hbin0_a f1 he1).trans (hbin0_a f2 he2).symm)
          (hc1.trans hc2.symm)
      have hle := le_trans (card_le_card hsub) (card_union_le S1 S2); omega
    · -- Other edge of T (≠ s(a, v), s(v, w), s(a, w)): exact same paths in T'!
      have hne_aw' : s(x, y) ≠ s(a, w) := fun h => by
        have : s(a, w) ∈ T.edgeSet := h ▸ he
        exact hne_aw this
      have hxy' : T'.Adj x y := Or.inl ⟨hxy, hav_eq⟩
      have heq_f : univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f) ∧ col f = c) =
          univ.filter (fun f : P => UsesTree T' s(x, y) (s f) (t f) ∧ col f = c) := by
        ext f; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_left fun _ => ?_
        by_cases hsa : s f = a
        · have hta : t f ≠ a := fun h => hst f (hsa.trans h.symm)
          rw [hsa]
          by_cases hu : UsesTree T s(v, w) a (t f)
          · exact (((hpath_a' (t f) hta).1 hu).2.2 s(x, y) hav_eq hne_aw' hvw_eq).symm
          · exact (((hpath_a' (t f) hta).2 hu).2.2 s(x, y) hav_eq hne_aw' hvw_eq).symm
        · by_cases hta : t f = a
          · rw [hta, usesTree_symm T s(x, y), usesTree_symm T' s(x, y)]
            by_cases hu : UsesTree T s(v, w) a (s f)
            · exact (((hpath_a' (s f) hsa).1 hu).2.2 s(x, y) hav_eq hne_aw' hvw_eq).symm
            · exact (((hpath_a' (s f) hsa).2 hu).2.2 s(x, y) hav_eq hne_aw' hvw_eq).symm
          · rw [usesTree_iff_mem_edges_uniquePath hT, usesTree_iff_mem_edges_uniquePath hT',
              (hpath_noa' (s f) (t f) hsa hta).2]
      rw [heq_f]
      have hcap := hcol_cap' s(x, y) hxy' c
      dsimp [u'] at hcap; simp only [hne_aw', ite_false, hvw_eq] at hcap; exact hcap

-- Helper: Case B2 of Harb Theorem 5.2 (`u_vw ≥ 2`, `u_av ≥ 2`, split bin `b0` to new leaf at `w`)!
private lemma ten_color_caseB2 {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {T : SimpleGraph V} (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ)
    (hv : TenColorValid T u s t binId)
    {v w a : V} (hvw : T.Adj v w) (hv2 : 2 ≤ T.degree v) (hw2 : 2 ≤ T.degree w)
    (hav : T.Adj a v) (ha1 : T.degree a = 1) (haw : a ≠ w)
    (huvw2 : 2 ≤ u s(v, w)) (huav2 : 2 ≤ u s(a, v)) {b0 : ℕ} (hb0 : b0 < u s(a, v))
    (hcross5 : 5 ≤ (univ.filter (fun f : P =>
      (s f = a ∨ t f = a) ∧ binId a f = b0 ∧ UsesTree T s(v, w) (s f) (t f))).card)
    (ih : TenColorIH (treeMeasure hT s t)) :
    ∃ col : P → Fin 10, TenColorSol T u s t binId col := by
  obtain ⟨hupos, hls, hlt, hst, hblt, hbsz, hload_int⟩ := hv
  let T' := addLeafGraph T w
  obtain ⟨hT', hcard_e, hnone1, hnw', hdeg_w', hdeg_other', hpath_some', hpath_none'⟩ :=
    tree_add_leaf hT w
  -- Paths in bin (a, b0): split into crossing (≥ 5) and local (≤ 1)!
  let inB0 : P → Prop := fun f => (s f = a ∨ t f = a) ∧ binId a f = b0
  let FbC := univ.filter (fun f : P => inB0 f ∧ UsesTree T s(v, w) (s f) (t f))
  let FbL := univ.filter (fun f : P => inB0 f ∧ ¬ UsesTree T s(v, w) (s f) (t f))
  have hFbC5 : 5 ≤ FbC.card := by
    have heq : FbC = univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0 ∧
        UsesTree T s(v, w) (s f) (t f)) := by ext f; simp [FbC, inB0, and_assoc]
    rw [heq]; exact hcross5
  have hFbL1 : FbL.card ≤ 1 := by
    have hdisj : Disjoint FbC FbL := by
      rw [Finset.disjoint_left]; intro f h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hsub : FbC ∪ FbL ⊆ univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0) := by
      intro f hf; rcases mem_union.mp hf with h | h <;>
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
    have := le_trans (card_le_card hsub) (hbsz a ha1 b0)
    rw [card_union_of_disjoint hdisj] at this
    omega
  -- Path comparison between (a, y) and (w, y) in T (same lemma as reattach!)
  have hpath_a_T : ∀ y : V, y ≠ a → uniquePath hT a y = Walk.cons hav (uniquePath hT v y) := by
    intro y hya; refine (uniquePath_eq_of_isPath hT ?_).symm
    exact Walk.IsPath.cons (uniquePath_isPath hT v y)
      (leaf_not_mem_path_support hav ha1 hav.ne.symm hya (uniquePath_isPath hT v y))
  have hcmp_aw : ∀ y : V, y ≠ a →
      (UsesTree T s(v, w) a y →
        (uniquePath hT w y).length + 2 = (uniquePath hT a y).length ∧
        s(v, w) ∉ (uniquePath hT w y).edges ∧
        ∀ e : Sym2 V, e ≠ s(a, v) → e ≠ s(v, w) →
          (e ∈ (uniquePath hT w y).edges ↔ e ∈ (uniquePath hT a y).edges)) ∧
      (¬ UsesTree T s(v, w) a y →
        (uniquePath hT w y).length = (uniquePath hT a y).length ∧
        s(v, w) ∈ (uniquePath hT w y).edges ∧
        ∀ e : Sym2 V, e ≠ s(a, v) → e ≠ s(v, w) →
          (e ∈ (uniquePath hT w y).edges ↔ e ∈ (uniquePath hT a y).edges)) := by
    intro y hya
    have huse_iff : UsesTree T s(v, w) a y ↔ w ∈ (uniquePath hT v y).support := by
      rw [usesTree_iff_mem_edges_uniquePath hT, hpath_a_T y hya, Walk.edges_cons, List.mem_cons]
      have hne : s(v, w) ≠ s(a, v) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hav.ne.symm h1
        · exact haw h2.symm
      simp only [hne, false_or]
      constructor
      · intro hm; exact Walk.snd_mem_support_of_mem_edges (uniquePath hT v y) hm
      · intro hw_in
        let p1 := (uniquePath hT v y).takeUntil w hw_in
        have hEq1 : p1 = Walk.cons hvw Walk.nil :=
          (uniquePath_eq_of_isPath hT ((uniquePath_isPath hT v y).takeUntil hw_in)).trans
            (uniquePath_eq_of_isPath hT (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne]))).symm
        apply Walk.edges_takeUntil_subset_edges (uniquePath hT v y) hw_in
        change s(v, w) ∈ p1.edges; rw [hEq1]; simp
    constructor
    · intro huse
      have hw_in := huse_iff.mp huse
      have hsplit : uniquePath hT v y = Walk.cons hvw (uniquePath hT w y) := by
        refine (uniquePath_eq_of_isPath hT ?_).symm
        refine Walk.IsPath.cons (uniquePath_isPath hT w y) ?_
        have hdeq : (uniquePath hT v y).dropUntil w hw_in = uniquePath hT w y :=
          uniquePath_eq_of_isPath hT ((uniquePath_isPath hT v y).dropUntil hw_in)
        rw [← hdeq]; intro hv_in
        have htake_eq : (uniquePath hT v y).takeUntil w hw_in = Walk.cons hvw Walk.nil :=
          (uniquePath_eq_of_isPath hT ((uniquePath_isPath hT v y).takeUntil hw_in)).trans
            (uniquePath_eq_of_isPath hT (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne]))).symm
        have hspec := Walk.take_spec (uniquePath hT v y) hw_in
        have hnd := (uniquePath_isPath hT v y).support_nodup
        rw [← hspec, htake_eq] at hnd
        simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hv_in
      refine ⟨?_, ?_, ?_⟩
      · rw [hpath_a_T y hya, hsplit, Walk.length_cons, Walk.length_cons]
      · have hnd := (uniquePath_isPath hT v y).edges_nodup
        rw [hsplit, Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
      · intro e he1 he2
        rw [hpath_a_T y hya, hsplit, Walk.edges_cons, Walk.edges_cons]
        simp [he1, he2]
    · intro hnuse
      have hw_not : w ∉ (uniquePath hT v y).support := fun h => hnuse (huse_iff.mpr h)
      have hsplit : uniquePath hT w y = Walk.cons hvw.symm (uniquePath hT v y) :=
        (uniquePath_eq_of_isPath hT (Walk.IsPath.cons (uniquePath_isPath hT v y) hw_not)).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hpath_a_T y hya, hsplit, Walk.length_cons, Walk.length_cons]
      · rw [hsplit, Walk.edges_cons, List.mem_cons]; exact Or.inl Sym2.eq_swap
      · intro e he1 he2
        have he2' : e ≠ s(w, v) := fun h => he2 (h.trans Sym2.eq_swap)
        rw [hpath_a_T y hya, hsplit, Walk.edges_cons, Walk.edges_cons]
        simp [he1, he2']
  -- Capacities u' on Option V, redirected endpoints s' t', swapped binId'
  let uBase : Sym2 (Option V) → ℕ :=
    Sym2.lift ⟨fun x y => match x, y with
      | some x', some y' => u s(x', y')
      | _, _ => 1,
      fun x y => by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  let u' : Sym2 (Option V) → ℕ := fun e =>
    if e = s(some a, some v) then u s(a, v) - 1
    else if e = s(some v, some w) then u s(v, w) - 1
    else uBase e
  let s' : P → Option V := fun f => if s f = a ∧ binId a f = b0 then none else some (s f)
  let t' : P → Option V := fun f => if t f = a ∧ binId a f = b0 then none else some (t f)
  let bLast := u s(a, v) - 1
  let binSwap : ℕ → ℕ := fun b => if b = b0 then bLast else if b = bLast then b0 else b
  let binId' : Option V → P → ℕ := fun x f =>
    match x with
    | none => 0
    | some x' => if x' = a then binSwap (binId a f) else binId x' f
  have hswap_inj : Function.Injective binSwap := by
    intro b1 b2 hEq; dsimp [binSwap] at hEq
    split_ifs at hEq <;> omega
  have hswap_lt : ∀ b < u s(a, v), b ≠ b0 → binSwap b < u s(a, v) - 1 := by
    intro b hlt hne; dsimp [binSwap, bLast]
    split_ifs with h1 h2
    · exact absurd h1 hne
    · omega
    · omega
  have hne_av_vw : s(some a, some v) ≠ s(some v, some w) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hav.ne (Option.some.inj h1)
    · exact haw (Option.some.inj h1)
  -- Measure strictly decreases: Δ|E| = +1, Δ∑len = |FbL| - |FbC| ≤ 1 - 5 = -4 -> ΔM ≤ -3!
  have hM_lt : treeMeasure hT' s' t' < treeMeasure hT s t := by
    dsimp [treeMeasure]
    rw [hcard_e]
    have hlen_f : ∀ f : P,
        (uniquePath hT' (s' f) (t' f)).length + (if f ∈ FbC then 1 else 0) =
        (uniquePath hT (s f) (t f)).length + (if f ∈ FbL then 1 else 0) := by
      intro f
      by_cases hs0 : s f = a ∧ binId a f = b0
      · have ht0 : ¬ (t f = a ∧ binId a f = b0) := fun h => hst f (hs0.1.trans h.1.symm)
        have hta : t f ≠ a := fun h => hst f (hs0.1.trans h.symm)
        have h1s : s' f = none := by simp [s', hs0]
        have h1t : t' f = some (t f) := by simp [t', ht0]
        rw [h1s, h1t, (hpath_none' (t f)).1]
        by_cases hu : UsesTree T s(v, w) (s f) (t f)
        · have hC : f ∈ FbC := mem_filter.mpr ⟨mem_univ _, ⟨Or.inl hs0.1, hs0.2⟩, hu⟩
          have hL : f ∉ FbL := fun h => (mem_filter.mp h).2.2 hu
          simp only [hC, ite_true, hL, ite_false, add_zero]
          have hc := ((hcmp_aw (t f) hta).1 (hs0.1 ▸ hu)).1; rw [hs0.1]; omega
        · have hC : f ∉ FbC := fun h => hu (mem_filter.mp h).2.2
          have hL : f ∈ FbL := mem_filter.mpr ⟨mem_univ _, ⟨Or.inl hs0.1, hs0.2⟩, hu⟩
          simp only [hC, ite_false, hL, ite_true, add_zero]
          have hc := ((hcmp_aw (t f) hta).2 (hs0.1 ▸ hu)).1; rw [hs0.1]; omega
      · by_cases ht0 : t f = a ∧ binId a f = b0
        · have hsa : s f ≠ a := fun h => hst f (h.trans ht0.1.symm)
          have h1s : s' f = some (s f) := by simp [s', hs0]
          have h1t : t' f = none := by simp [t', ht0]
          have hsym1 : (uniquePath hT' (s' f) (t' f)).length =
              (uniquePath hT' none (some (s f))).length := by
            rw [h1s, h1t, uniquePath_length_eq_dist, uniquePath_length_eq_dist,
              SimpleGraph.dist_comm]
          have hsym2 : (uniquePath hT (s f) (t f)).length = (uniquePath hT a (s f)).length := by
            rw [ht0.1, uniquePath_length_eq_dist, uniquePath_length_eq_dist, SimpleGraph.dist_comm]
          rw [hsym1, hsym2, (hpath_none' (s f)).1]
          by_cases hu : UsesTree T s(v, w) (s f) (t f)
          · have hC : f ∈ FbC := mem_filter.mpr ⟨mem_univ _, ⟨Or.inr ht0.1, ht0.2⟩, hu⟩
            have hL : f ∉ FbL := fun h => (mem_filter.mp h).2.2 hu
            simp only [hC, ite_true, hL, ite_false, add_zero]
            have hc := ((hcmp_aw (s f) hsa).1 (ht0.1 ▸ (usesTree_symm T s(v, w) _ _).mp hu)).1
            omega
          · have hC : f ∉ FbC := fun h => hu (mem_filter.mp h).2.2
            have hL : f ∈ FbL := mem_filter.mpr ⟨mem_univ _, ⟨Or.inr ht0.1, ht0.2⟩, hu⟩
            simp only [hC, ite_false, hL, ite_true, add_zero]
            have hc := ((hcmp_aw (s f) hsa).2
              (fun h => hu ((usesTree_symm T s(v, w) _ _).mpr (ht0.1 ▸ h)))).1
            omega
        · have h1s : s' f = some (s f) := by simp [s', hs0]
          have h1t : t' f = some (t f) := by simp [t', ht0]
          have hC : f ∉ FbC := fun h => by
            obtain ⟨⟨hs | ht, hb⟩, _⟩ := (mem_filter.mp h).2
            · exact hs0 ⟨hs, hb⟩
            · exact ht0 ⟨ht, hb⟩
          have hL : f ∉ FbL := fun h => by
            obtain ⟨⟨hs | ht, hb⟩, _⟩ := (mem_filter.mp h).2
            · exact hs0 ⟨hs, hb⟩
            · exact ht0 ⟨ht, hb⟩
          rw [h1s, h1t]; simp only [hC, ite_false, hL, add_zero]
          exact (hpath_some' (s f) (t f)).1
    have hsum := sum_congr (rfl : (univ : Finset P) = univ) (fun f _ => hlen_f f)
    simp only [sum_add_distrib, sum_boole, Nat.cast_id] at hsum
    have hfc : (univ.filter (fun f => f ∈ FbC)).card = FbC.card := by congr 1; ext f; simp
    have hfl : (univ.filter (fun f => f ∈ FbL)).card = FbL.card := by congr 1; ext f; simp
    rw [hfc, hfl] at hsum; omega
  -- Helper: UsesTree in T' on edge s(some x, some y)
  have huses_some : ∀ (x y : V) (f : P),
      s(x, y) ≠ s(a, v) → s(x, y) ≠ s(v, w) →
      (UsesTree T' s(some x, some y) (s' f) (t' f) ↔ UsesTree T s(x, y) (s f) (t f)) := by
    intro x y f h1 h2
    have hmem_map : ∀ (l : List (Sym2 V)),
        s(some x, some y) ∈ l.map (Sym2.map some) ↔ s(x, y) ∈ l := fun l => by
      rw [List.mem_map]; constructor
      · rintro ⟨e0, he0, hEq⟩
        have hEq' : Sym2.map some e0 = Sym2.map some s(x, y) := hEq
        exact (Sym2.map.injective (Option.some_injective V) hEq') ▸ he0
      · intro hm; exact ⟨s(x, y), hm, rfl⟩
    have hne_nw : s(some x, some y) ≠ s(none, some w) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
    by_cases hs0 : s f = a ∧ binId a f = b0
    · have ht0 : ¬ (t f = a ∧ binId a f = b0) := fun h => hst f (hs0.1.trans h.1.symm)
      have hta : t f ≠ a := fun h => hst f (hs0.1.trans h.symm)
      have h1s : s' f = none := by simp [s', hs0]
      have h1t : t' f = some (t f) := by simp [t', ht0]
      rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
        h1s, h1t, (hpath_none' (t f)).2, List.mem_cons, hmem_map, hs0.1]
      simp only [hne_nw, false_or]
      by_cases hu : UsesTree T s(v, w) a (t f)
      · exact ((hcmp_aw (t f) hta).1 hu).2.2 s(x, y) h1 h2
      · exact ((hcmp_aw (t f) hta).2 hu).2.2 s(x, y) h1 h2
    · by_cases ht0 : t f = a ∧ binId a f = b0
      · have hsa : s f ≠ a := fun h => hst f (h.trans ht0.1.symm)
        have h1s : s' f = some (s f) := by simp [s', hs0]
        have h1t : t' f = none := by simp [t', ht0]
        rw [usesTree_symm T' s(some x, some y), usesTree_symm T s(x, y),
          usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
          h1s, h1t, (hpath_none' (s f)).2, List.mem_cons, hmem_map, ht0.1]
        simp only [hne_nw, false_or]
        by_cases hu : UsesTree T s(v, w) a (s f)
        · exact ((hcmp_aw (s f) hsa).1 hu).2.2 s(x, y) h1 h2
        · exact ((hcmp_aw (s f) hsa).2 hu).2.2 s(x, y) h1 h2
      · have h1s : s' f = some (s f) := by simp [s', hs0]
        have h1t : t' f = some (t f) := by simp [t', ht0]
        rw [usesTree_iff_mem_edges_uniquePath hT', usesTree_iff_mem_edges_uniquePath hT,
          h1s, h1t, (hpath_some' (s f) (t f)).2, hmem_map]
  have hdeg_eq' : ∀ {x y : Option V}, x = y → T'.degree x = T'.degree y := fun h => h ▸ rfl
  -- Check TenColorValid on T'
  have hvalid' : TenColorValid T' u' s' t' binId' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; obtain ⟨x, y⟩ := e
      change 1 ≤ u' s(x, y); dsimp [u']
      by_cases h1 : s(x, y) = s(some a, some v)
      · simp only [h1, ite_true]; omega
      · simp only [h1, ite_false]
        by_cases h2 : s(x, y) = s(some v, some w)
        · simp only [h2, ite_true]; omega
        · simp only [h2, ite_false]
          cases x with
          | none => change 1 ≤ 1; omega
          | some x' => cases y with
            | none => change 1 ≤ 1; omega
            | some y' => exact hupos s(x', y') he
    · intro f
      by_cases h : s f = a ∧ binId a f = b0
      · have hs' : s' f = none := by simp [s', h]
        rw [hdeg_eq' hs']; exact hnone1
      · have hs' : s' f = some (s f) := by simp [s', h]
        rw [hdeg_eq' hs']
        have hsw : s f ≠ w := fun hEq => by have := hls f; rw [hEq] at this; omega
        rw [hdeg_other' (s f) hsw]; exact hls f
    · intro f
      by_cases h : t f = a ∧ binId a f = b0
      · have ht' : t' f = none := by simp [t', h]
        rw [hdeg_eq' ht']; exact hnone1
      · have ht' : t' f = some (t f) := by simp [t', h]
        rw [hdeg_eq' ht']
        have htw : t f ≠ w := fun hEq => by have := hlt f; rw [hEq] at this; omega
        rw [hdeg_other' (t f) htw]; exact hlt f
    · intro f
      by_cases h1 : s f = a ∧ binId a f = b0 <;> by_cases h2 : t f = a ∧ binId a f = b0
      · exact absurd (h1.1.trans h2.1.symm) (hst f)
      · have hs' : s' f = none := by simp [s', h1]
        have ht' : t' f = some (t f) := by simp [t', h2]
        rw [hs', ht']; intro h; cases h
      · have hs' : s' f = some (s f) := by simp [s', h1]
        have ht' : t' f = none := by simp [t', h2]
        rw [hs', ht']; intro h; cases h
      · have hs' : s' f = some (s f) := by simp [s', h1]
        have ht' : t' f = some (t f) := by simp [t', h2]
        rw [hs', ht']; exact fun h => hst f (Option.some.inj h)
    · intro x y hx1 hxy f hend
      cases x with
      | none =>
        have hyw : y = some w := leaf_unique_neighbor hnw' hnone1 y hxy
        rw [hyw]
        have hne1 : s(none, some w) ≠ s(some a, some v) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
        have hne2 : s(none, some w) ≠ s(some v, some w) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
        have hu1 : u' s(none, some w) = 1 := by simp [u', uBase, hne1, hne2]
        rw [hu1]; change 0 < 1; omega
      | some x' =>
        have hxw : x' ≠ w := fun h => by rw [h, hdeg_w'] at hx1; omega
        have hx1T : T.degree x' = 1 := by rw [← hdeg_other' x' hxw]; exact hx1
        cases y with
        | none => exact absurd hxy hxw
        | some y' =>
          have hxyT : T.Adj x' y' := hxy
          by_cases hxa : x' = a
          · subst x'
            have hyv : y' = v := leaf_unique_neighbor hav ha1 y' hxyT
            rw [hyv]; dsimp [u', binId']; simp only [ite_true]
            have hnb0 : (s f = a ∨ t f = a) ∧ binId a f ≠ b0 := by
              rcases hend with hs | ht
              · dsimp [s'] at hs
                by_cases h0 : s f = a ∧ binId a f = b0
                · simp only [h0, and_self, ite_true] at hs; cases hs
                · simp only [h0, ite_false] at hs
                  have hsa := Option.some.inj hs
                  exact ⟨Or.inl hsa, fun hb => h0 ⟨hsa, hb⟩⟩
              · dsimp [t'] at ht
                by_cases h0 : t f = a ∧ binId a f = b0
                · simp only [h0, and_self, ite_true] at ht; cases ht
                · simp only [h0, ite_false] at ht
                  have hta := Option.some.inj ht
                  exact ⟨Or.inr hta, fun hb => h0 ⟨hta, hb⟩⟩
            exact hswap_lt (binId a f) (hblt a v ha1 hav f hnb0.1) hnb0.2
          · dsimp [u', binId']; simp only [hxa, ite_false]
            have hne1 : s(some x', some y') ≠ s(some a, some v) := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxa (Option.some.inj h1)
              · have := Option.some.inj h1; rw [this] at hx1T; omega
            have hne2 : s(some x', some y') ≠ s(some v, some w) := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := Option.some.inj h1; rw [this] at hx1T; omega
              · exact hxw (Option.some.inj h1)
            simp only [hne1, ite_false, hne2]
            have hendT : s f = x' ∨ t f = x' := by
              rcases hend with hs | ht
              · dsimp [s'] at hs
                by_cases h0 : s f = a ∧ binId a f = b0
                · simp only [h0, and_self, ite_true] at hs; cases hs
                · simp only [h0, ite_false] at hs; exact Or.inl (Option.some.inj hs)
              · dsimp [t'] at ht
                by_cases h0 : t f = a ∧ binId a f = b0
                · simp only [h0, and_self, ite_true] at ht; cases ht
                · simp only [h0, ite_false] at ht; exact Or.inr (Option.some.inj ht)
            exact hblt x' y' hx1T hxyT f hendT
    · intro x hx1 b
      cases x with
      | none =>
        have hsub : univ.filter (fun f : P => (s' f = none ∨ t' f = none) ∧ binId' none f = b) ⊆
            univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0) := by
          intro f hf; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases (mem_filter.mp hf).2.1 with hs | ht
          · dsimp [s'] at hs
            by_cases h0 : s f = a ∧ binId a f = b0
            · exact ⟨Or.inl h0.1, h0.2⟩
            · simp only [h0, ite_false] at hs; cases hs
          · dsimp [t'] at ht
            by_cases h0 : t f = a ∧ binId a f = b0
            · exact ⟨Or.inr h0.1, h0.2⟩
            · simp only [h0, ite_false] at ht; cases ht
        exact le_trans (card_le_card hsub) (hbsz a ha1 b0)
      | some x' =>
        have hxw : x' ≠ w := fun h => by rw [h, hdeg_w'] at hx1; omega
        have hx1T : T.degree x' = 1 := by rw [← hdeg_other' x' hxw]; exact hx1
        by_cases hxa : x' = a
        · subst x'
          have hinv : ∀ z, binSwap (binSwap z) = z := fun z => by
            dsimp [binSwap]; split_ifs <;> omega
          have hsub : univ.filter (fun f : P =>
              (s' f = some a ∨ t' f = some a) ∧ binId' (some a) f = b) ⊆
              univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = binSwap b) := by
            intro f hf; obtain ⟨hend, hbf⟩ := (mem_filter.mp hf).2
            dsimp [binId'] at hbf; simp only [ite_true] at hbf
            refine mem_filter.mpr ⟨mem_univ _, ?_, by rw [← hbf, hinv]⟩
            rcases hend with hs | ht
            · dsimp [s'] at hs
              by_cases h0 : s f = a ∧ binId a f = b0
              · simp only [h0, and_self, ite_true] at hs; cases hs
              · simp only [h0, ite_false] at hs; exact Or.inl (Option.some.inj hs)
            · dsimp [t'] at ht
              by_cases h0 : t f = a ∧ binId a f = b0
              · simp only [h0, and_self, ite_true] at ht; cases ht
              · simp only [h0, ite_false] at ht; exact Or.inr (Option.some.inj ht)
          exact le_trans (card_le_card hsub) (hbsz a ha1 (binSwap b))
        · have hsub : univ.filter (fun f : P =>
              (s' f = some x' ∨ t' f = some x') ∧ binId' (some x') f = b) ⊆
              univ.filter (fun f : P => (s f = x' ∨ t f = x') ∧ binId x' f = b) := by
            intro f hf; obtain ⟨hend, hbf⟩ := (mem_filter.mp hf).2
            dsimp [binId'] at hbf; simp only [hxa, ite_false] at hbf
            refine mem_filter.mpr ⟨mem_univ _, ?_, hbf⟩
            rcases hend with hs | ht
            · dsimp [s'] at hs
              by_cases h0 : s f = a ∧ binId a f = b0
              · simp only [h0, and_self, ite_true] at hs; cases hs
              · simp only [h0, ite_false] at hs; exact Or.inl (Option.some.inj hs)
            · dsimp [t'] at ht
              by_cases h0 : t f = a ∧ binId a f = b0
              · simp only [h0, and_self, ite_true] at ht; cases ht
              · simp only [h0, ite_false] at ht; exact Or.inr (Option.some.inj ht)
          exact le_trans (card_le_card hsub) (hbsz x' hx1T b)
    · intro x y hxy hx2 hy2
      cases x with
      | none => rw [hnone1] at hx2; omega
      | some x' => cases y with
        | none => rw [hnone1] at hy2; omega
        | some y' =>
          have hxyT : T.Adj x' y' := hxy
          have hx2T : 2 ≤ T.degree x' := by
            by_cases hxw : x' = w
            · exact hxw ▸ hw2
            · rw [← hdeg_other' x' hxw]; exact hx2
          have hy2T : 2 ≤ T.degree y' := by
            by_cases hyw : y' = w
            · exact hyw ▸ hw2
            · rw [← hdeg_other' y' hyw]; exact hy2
          have hne_av : s(x', y') ≠ s(a, v) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
          have hne_av' : s(some x', some y') ≠ s(some a, some v) := fun h =>
            hne_av (Sym2.map.injective (Option.some_injective V) h)
          by_cases hvw_eq : s(x', y') = s(v, w)
          · have hvw_eq' : s(some x', some y') = s(some v, some w) :=
              congrArg (Sym2.map some) hvw_eq
            rw [hvw_eq']
            dsimp [u']; simp only [hne_av_vw.symm, ite_false, ite_true]
            let S_old := univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f))
            let S_new := univ.filter (fun f : P => UsesTree T' s(some v, some w) (s' f) (t' f))
            have hmem_map : ∀ (l : List (Sym2 V)),
                s(some v, some w) ∈ l.map (Sym2.map some) ↔ s(v, w) ∈ l := fun l => by
              rw [List.mem_map]; constructor
              · rintro ⟨e0, he0, hEq⟩
                have hEq' : Sym2.map some e0 = Sym2.map some s(v, w) := hEq
                exact (Sym2.map.injective (Option.some_injective V) hEq') ▸ he0
              · intro hm; exact ⟨s(v, w), hm, rfl⟩
            have hne_nw : s(some v, some w) ≠ s(none, some w) := fun h => by
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
            have hnew_sub : S_new ⊆ (S_old \ FbC) ∪ FbL := by
              intro f hf
              have hu' := (mem_filter.mp hf).2
              by_cases hs0 : s f = a ∧ binId a f = b0
              · have ht0 : ¬ (t f = a ∧ binId a f = b0) := fun h => hst f (hs0.1.trans h.1.symm)
                have hta : t f ≠ a := fun h => hst f (hs0.1.trans h.symm)
                have h1s : s' f = none := by simp [s', hs0]
                have h1t : t' f = some (t f) := by simp [t', ht0]
                rw [usesTree_iff_mem_edges_uniquePath hT', h1s, h1t, (hpath_none' (t f)).2,
                  List.mem_cons, hmem_map] at hu'
                simp only [hne_nw, false_or] at hu'
                have hnu : ¬ UsesTree T s(v, w) (s f) (t f) := fun hu =>
                  ((hcmp_aw (t f) hta).1 (hs0.1 ▸ hu)).2.1 hu'
                exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨Or.inl hs0.1, hs0.2⟩, hnu⟩)
              · by_cases ht0 : t f = a ∧ binId a f = b0
                · have hsa : s f ≠ a := fun h => hst f (h.trans ht0.1.symm)
                  have h1s : s' f = some (s f) := by simp [s', hs0]
                  have h1t : t' f = none := by simp [t', ht0]
                  rw [usesTree_symm, usesTree_iff_mem_edges_uniquePath hT', h1s, h1t,
                    (hpath_none' (s f)).2, List.mem_cons, hmem_map] at hu'
                  simp only [hne_nw, false_or] at hu'
                  have hnu : ¬ UsesTree T s(v, w) (s f) (t f) := fun hu =>
                    ((hcmp_aw (s f) hsa).1
                      (ht0.1 ▸ (usesTree_symm T s(v, w) _ _).mp hu)).2.1 hu'
                  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨Or.inr ht0.1, ht0.2⟩, hnu⟩)
                · have h1s : s' f = some (s f) := by simp [s', hs0]
                  have h1t : t' f = some (t f) := by simp [t', ht0]
                  rw [usesTree_iff_mem_edges_uniquePath hT', h1s, h1t,
                    (hpath_some' (s f) (t f)).2, hmem_map] at hu'
                  have hu : UsesTree T s(v, w) (s f) (t f) :=
                    (usesTree_iff_mem_edges_uniquePath hT _ _ _).mpr hu'
                  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu⟩, ?_⟩)
                  intro hc; obtain ⟨⟨hs | ht, hb⟩, _⟩ := (mem_filter.mp hc).2
                  · exact hs0 ⟨hs, hb⟩
                  · exact ht0 ⟨ht, hb⟩
            have hFbC_sub : FbC ⊆ S_old := fun f hf =>
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2⟩
            have hcard_le := le_trans (card_le_card hnew_sub) (card_union_le _ _)
            have hsdiff := card_sdiff_add_card_eq_card hFbC_sub
            have hold_le := hload_int v w hvw hv2 hw2
            dsimp [S_old, S_new] at hcard_le hsdiff ⊢; omega
          · have hvw_ne' : s(some x', some y') ≠ s(some v, some w) := fun h =>
              hvw_eq (Sym2.map.injective (Option.some_injective V) h)
            dsimp [u']; simp only [hne_av', ite_false, hvw_ne']
            have heq_f : univ.filter (fun f : P => UsesTree T' s(some x', some y') (s' f) (t' f)) =
                univ.filter (fun f : P => UsesTree T s(x', y') (s f) (t f)) := by
              ext f; simp only [mem_filter, mem_univ, true_and]
              exact huses_some x' y' f hne_av hvw_eq
            rw [heq_f]; exact hload_int x' y' hxyT hx2T hy2T
  -- Recurse on T'!
  obtain ⟨col, hcol_bin', hcol_cap'⟩ := ih (Option V) P T' hT' u' s' t' binId' hM_lt hvalid'
  have hbin_col : ∀ x : V, T.degree x = 1 → ∀ f1 f2 : P, f1 ≠ f2 →
      (s f1 = x ∨ t f1 = x) → (s f2 = x ∨ t f2 = x) →
      binId x f1 = binId x f2 → col f1 ≠ col f2 := by
    intro x hx1 f1 f2 hne h1 h2 hbeq
    have hxw : x ≠ w := fun h => by rw [h] at hx1; omega
    have hx1' : T'.degree (some x) = 1 := by rw [hdeg_other' x hxw]; exact hx1
    by_cases hxa : x = a
    · subst x
      by_cases hb : binId a f1 = b0
      · have hb2 : binId a f2 = b0 := hbeq.symm.trans hb
        have h1' : s' f1 = none ∨ t' f1 = none := by
          rcases h1 with hs | ht
          · left; simp [s', hs, hb]
          · right; simp [t', ht, hb]
        have h2' : s' f2 = none ∨ t' f2 = none := by
          rcases h2 with hs | ht
          · left; simp [s', hs, hb2]
          · right; simp [t', ht, hb2]
        exact hcol_bin' none hnone1 f1 f2 hne h1' h2' rfl
      · have hb2 : binId a f2 ≠ b0 := fun h => hb (hbeq.trans h)
        have h1' : s' f1 = some a ∨ t' f1 = some a := by
          rcases h1 with hs | ht
          · left; simp [s', hs, hb]
          · right; simp [t', ht, hb]
        have h2' : s' f2 = some a ∨ t' f2 = some a := by
          rcases h2 with hs | ht
          · left; simp [s', hs, hb2]
          · right; simp [t', ht, hb2]
        have hbeq' : binId' (some a) f1 = binId' (some a) f2 := by
          dsimp [binId']; simp only [ite_true, hbeq]
        exact hcol_bin' (some a) hx1' f1 f2 hne h1' h2' hbeq'
    · have h1' : s' f1 = some x ∨ t' f1 = some x := by
        rcases h1 with hs | ht
        · left; simp [s', hs, hxa]
        · right; simp [t', ht, hxa]
      have h2' : s' f2 = some x ∨ t' f2 = some x := by
        rcases h2 with hs | ht
        · left; simp [s', hs, hxa]
        · right; simp [t', ht, hxa]
      have hbeq' : binId' (some x) f1 = binId' (some x) f2 := by
        dsimp [binId']; simp only [hxa, ite_false]; exact hbeq
      exact hcol_bin' (some x) hx1' f1 f2 hne h1' h2' hbeq'
  refine ⟨col, hbin_col, ?_⟩
  intro e he c
  obtain ⟨x, y⟩ := e
  have hxy : T.Adj x y := he
  change (univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f) ∧ col f = c)).card ≤ u s(x, y)
  by_cases hav_eq : s(x, y) = s(a, v)
  · rw [hav_eq]
    exact leaf_edge_color_cap hT ha1 hav u s t hst binId col (hblt a v ha1 hav) (hbin_col a ha1) c
  · by_cases hvw_eq : s(x, y) = s(v, w)
    · rw [hvw_eq]
      let S1 := univ.filter (fun f : P => UsesTree T' s(some v, some w) (s' f) (t' f) ∧ col f = c)
      let S2 := univ.filter (fun f : P => inB0 f ∧ col f = c)
      have hsub : univ.filter (fun f : P => UsesTree T s(v, w) (s f) (t f) ∧ col f = c) ⊆
          S1 ∪ S2 := by
        intro f hf; obtain ⟨huse, hcolf⟩ := (mem_filter.mp hf).2
        by_cases hb : inB0 f
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hb, hcolf⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_, hcolf⟩)
          have hs0 : ¬ (s f = a ∧ binId a f = b0) := fun h => hb ⟨Or.inl h.1, h.2⟩
          have ht0 : ¬ (t f = a ∧ binId a f = b0) := fun h => hb ⟨Or.inr h.1, h.2⟩
          have h1s : s' f = some (s f) := by dsimp [s']; simp only [hs0, ite_false]
          have h1t : t' f = some (t f) := by dsimp [t']; simp only [ht0, ite_false]
          rw [usesTree_iff_mem_edges_uniquePath hT', h1s, h1t, (hpath_some' (s f) (t f)).2,
            List.mem_map]
          exact ⟨s(v, w), (usesTree_iff_mem_edges_uniquePath hT _ _ _).mp huse, rfl⟩
      have hS1_le : S1.card ≤ u s(v, w) - 1 := by
        have hcap := hcol_cap' s(some v, some w) hvw c
        dsimp [u'] at hcap; simp only [hne_av_vw.symm, ite_false, ite_true] at hcap; exact hcap
      have hS2_le : S2.card ≤ 1 := by
        apply card_le_one.mpr; intro f1 hf1 f2 hf2
        by_contra hne
        obtain ⟨⟨he1, hb1⟩, hc1⟩ := (mem_filter.mp hf1).2
        obtain ⟨⟨he2, hb2⟩, hc2⟩ := (mem_filter.mp hf2).2
        exact hbin_col a ha1 f1 f2 hne he1 he2 (hb1.trans hb2.symm) (hc1.trans hc2.symm)
      have hle := le_trans (card_le_card hsub) (card_union_le S1 S2); omega
    · have hne_av' : s(some x, some y) ≠ s(some a, some v) := fun h =>
        hav_eq (Sym2.map.injective (Option.some_injective V) h)
      have hvw_ne' : s(some x, some y) ≠ s(some v, some w) := fun h =>
        hvw_eq (Sym2.map.injective (Option.some_injective V) h)
      have heq_f : univ.filter (fun f : P => UsesTree T s(x, y) (s f) (t f) ∧ col f = c) =
          univ.filter (fun f : P => UsesTree T' s(some x, some y) (s' f) (t' f) ∧ col f = c) := by
        ext f; simp only [mem_filter, mem_univ, true_and]
        exact and_congr_left fun _ => (huses_some x y f hav_eq hvw_eq).symm
      rw [heq_f]
      have hcap := hcol_cap' s(some x, some y) hxy c
      dsimp [u'] at hcap; simp only [hne_av', ite_false, hvw_ne'] at hcap; exact hcap

-- Harb Theorem 5.2: main 10-coloring theorem by strong induction on `treeMeasure`!
private lemma ten_color_tree :
    ∀ M : ℕ, ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
      (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (s t : P → V) (binId : V → P → ℕ),
      treeMeasure hT s t = M → TenColorValid T u s t binId →
      ∃ col : P → Fin 10, TenColorSol T u s t binId col := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro V P _ _ _ _ T hT u s t binId hM hvalid
    have hIH : TenColorIH (treeMeasure hT s t) := fun V' P' _ _ _ _ T' hT' u' s' t' b' hlt hv' =>
      ih (treeMeasure hT' s' t') (hM ▸ hlt) V' P' T' hT' u' s' t' b' rfl hv'
    by_cases h1 : (univ.filter (fun v : V => 2 ≤ T.degree v)).card ≤ 1
    · exact ten_color_base hT u s t binId hvalid h1
    · obtain ⟨v, w, hvw, hv2, hw2, hLleaf⟩ := tree_farthest_internal hT (by omega)
      let L := (T.neighborFinset v).erase w
      by_cases hCaseA : u s(v, w) = 1 ∨
          ∀ a ∈ L, ∀ b < u s(a, v),
            (univ.filter (fun f : P => ¬ (s f ∈ L ∧ t f ∈ L) ∧ (s f = a ∨ t f = a) ∧
              binId a f = b)).card ≤ 4
      · exact ten_color_caseA hT u s t binId hvalid hvw hv2 hw2 hLleaf hIH hCaseA
      · push Not at hCaseA
        obtain ⟨huvw_ne1, a, haL, b0, hb0, h5⟩ := hCaseA
        have huvw2 : 2 ≤ u s(v, w) := by have := hvalid.1 s(v, w) hvw; omega
        obtain ⟨haw, hnb⟩ := mem_erase.mp haL
        have hva : T.Adj v a := (T.mem_neighborFinset v a).mp hnb
        have ha1 : T.degree a = 1 := hLleaf a hva haw
        -- Every non-local path ending at a ∈ L uses s(v, w) in T!
        have hcross_eq : univ.filter (fun f : P => ¬ (s f ∈ L ∧ t f ∈ L) ∧ (s f = a ∨ t f = a) ∧
            binId a f = b0) ⊆
            univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0 ∧
              UsesTree T s(v, w) (s f) (t f)) := by
          intro f hf
          obtain ⟨hnl, hend, hbf⟩ := (mem_filter.mp hf).2
          refine mem_filter.mpr ⟨mem_univ _, hend, hbf, ?_⟩
          -- The other endpoint y ∉ L ∪ {v} -> uniquePath hT a y goes a - v - w - ...!
          have huse_a : ∀ y : V, y ∉ L → y ≠ v → UsesTree T s(v, w) a y := by
            intro y hyL hyv
            cases hp : uniquePath hT v y with
            | nil => exact absurd rfl hyv
            | cons hvz p' =>
              rename_i z
              have hzw : z = w := by
                by_contra hne
                have hzL : z ∈ L := mem_erase.mpr ⟨hne, (T.mem_neighborFinset v z).mpr hvz⟩
                have hz1 : T.degree z = 1 := hLleaf z hvz hne
                have hzy : z ≠ y := fun h => hyL (h ▸ hzL)
                have hnot : z ∉ (uniquePath hT v y).support :=
                  leaf_not_mem_path_support hvz.symm hz1 hvz.ne hzy.symm
                    (uniquePath_isPath hT v y)
                rw [hp] at hnot; exact hnot (by simp)
              subst z
              have hpa : uniquePath hT a y = Walk.cons hva.symm (uniquePath hT v y) := by
                refine (uniquePath_eq_of_isPath hT ?_).symm
                exact Walk.IsPath.cons (uniquePath_isPath hT v y)
                  (leaf_not_mem_path_support hva.symm ha1 hva.ne
                    (fun (h : y = a) => hyL (by rwa [h])) (uniquePath_isPath hT v y))
              rw [usesTree_iff_mem_edges_uniquePath hT, hpa, hp, Walk.edges_cons, Walk.edges_cons]
              simp
          rcases hend with hsa | hta
          · have htL : t f ∉ L := fun h => hnl ⟨hsa ▸ haL, h⟩
            have htv : t f ≠ v := fun h => by have := hvalid.2.2.1 f; rw [h] at this; omega
            rw [hsa]; exact huse_a (t f) htL htv
          · have hsL : s f ∉ L := fun h => hnl ⟨h, hta ▸ haL⟩
            have hsv : s f ≠ v := fun h => by have := hvalid.2.1 f; rw [h] at this; omega
            rw [hta, usesTree_symm]; exact huse_a (s f) hsL hsv
        have h5' : 5 ≤ (univ.filter (fun f : P => ¬ (s f ∈ L ∧ t f ∈ L) ∧
            (s f = a ∨ t f = a) ∧ binId a f = b0)).card := by
          have heq : univ.filter (fun f : P => ¬ (s f ∈ L ∧ t f ∈ L) ∧ (s f = a ∨ t f = a) ∧
              binId a f = b0) =
              univ.filter (fun f : P => (s f ∈ L → t f ∉ L) ∧ (s f = a ∨ t f = a) ∧
                binId a f = b0) := by ext f; simp [not_and]
          rw [heq]; omega
        have hcross5 : 5 ≤ (univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0 ∧
            UsesTree T s(v, w) (s f) (t f))).card :=
          le_trans h5' (card_le_card hcross_eq)
        have huav_pos : 1 ≤ u s(a, v) := hvalid.1 s(a, v) hva.symm
        by_cases huav1 : u s(a, v) = 1
        · have hsub1 : univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ binId a f = b0 ∧
              UsesTree T s(v, w) (s f) (t f)) ⊆
              univ.filter (fun f : P => (s f = a ∨ t f = a) ∧ UsesTree T s(v, w) (s f) (t f)) := by
            intro f hf; obtain ⟨h1, _, h3⟩ := (mem_filter.mp hf).2
            exact mem_filter.mpr ⟨mem_univ _, h1, h3⟩
          exact ten_color_caseB1 hT u s t binId hvalid hvw hv2 hw2 hva.symm ha1 haw huvw2 huav1
            (le_trans hcross5 (card_le_card hsub1)) hIH
        · exact ten_color_caseB2 hT u s t binId hvalid hvw hv2 hw2 hva.symm ha1 haw huvw2
            (by omega) hb0 hcross5 hIH

/-! ### Part 5.3: Private-Leaf Gadget (`attachLeavesGraph`) -/

private def attachLeavesGraph {V K : Type} (T : SimpleGraph V) (anc : K → V) :
    SimpleGraph (V ⊕ K) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => T.Adj a b
    | Sum.inr k, Sum.inl b => anc k = b
    | Sum.inl a, Sum.inr k => a = anc k
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm, eq_comm]⟩
  loopless := ⟨fun x h => by cases x <;> simp_all⟩

private lemma tree_attach_leaves {V K : Type} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K]
    {T : SimpleGraph V} (hT : T.IsTree) (anc : K → V) :
    let Tb := attachLeavesGraph T anc
    ∃ _ : Tb.IsTree,
      (∀ k : K, Tb.degree (Sum.inr k) = 1 ∧ Tb.Adj (Sum.inr k) (Sum.inl (anc k))) ∧
      (∀ (k1 k2 : K), k1 ≠ k2 →
        (∀ e : Sym2 V, UsesTree Tb (e.map Sum.inl) (Sum.inr k1) (Sum.inr k2) ↔
          UsesTree T e (anc k1) (anc k2)) ∧
        (∀ k : K, UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (Sum.inr k1) (Sum.inr k2) ↔
          (k = k1 ∨ k = k2))) := by
  intro Tb
  let emb : T ↪g Tb :=
    { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
  have hnb_inr : ∀ k : K, Tb.neighborFinset (Sum.inr k) = {Sum.inl (anc k)} := by
    intro k; ext z; rw [Tb.mem_neighborFinset, mem_singleton]
    cases z with
    | inl b => simp [Tb, attachLeavesGraph, eq_comm]
    | inr k' => simp [Tb, attachLeavesGraph]
  have hdeg_inr : ∀ k : K, Tb.degree (Sum.inr k) = 1 := fun k => by
    rw [← card_neighborFinset_eq_degree, hnb_inr k, card_singleton]
  have hadj_inr : ∀ k : K, Tb.Adj (Sum.inr k) (Sum.inl (anc k)) := fun _ => rfl
  have hTb_conn : Tb.Connected := by
    obtain ⟨v0⟩ := hT.connected.nonempty
    have : Nonempty (V ⊕ K) := ⟨Sum.inl v0⟩
    have hreach : ∀ x : V ⊕ K, Tb.Reachable x (Sum.inl v0) := by
      rintro (a | k)
      · obtain ⟨p⟩ := hT.connected a v0; exact ⟨p.map emb.toHom⟩
      · obtain ⟨p⟩ := hT.connected (anc k) v0
        exact (hadj_inr k).reachable.trans ⟨p.map emb.toHom⟩
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  have hTb_acyc : Tb.IsAcyclic := by
    intro u c hc
    have hno_inr : ∀ k : K, Sum.inr k ∉ c.support := by
      intro k hmem
      let c' := c.rotate (Sum.inr k) hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      cases hc1 : c' with
      | nil => rw [hc1] at hlen3; simp at hlen3
      | @cons _ b1 _ hb1 rest =>
        cases hc2 : c'.reverse with
        | nil =>
          have h0 := congrArg Walk.length hc2
          simp only [Walk.length_reverse, Walk.length_nil] at h0; omega
        | @cons _ b2 _ hb2 _ =>
          have hb1w : b1 = Sum.inl (anc k) := by
            have := (Tb.mem_neighborFinset (Sum.inr k) b1).mpr hb1
            rw [hnb_inr k, mem_singleton] at this; exact this
          have hb2w : b2 = Sum.inl (anc k) := by
            have := (Tb.mem_neighborFinset (Sum.inr k) b2).mpr hb2
            rw [hnb_inr k, mem_singleton] at this; exact this
          have hnd : c'.edges.Nodup := hc'.edges_nodup
          have hfirst : c'.edges.head? = some s(Sum.inr k, Sum.inl (anc k)) := by
            rw [hc1, Walk.edges_cons, List.head?_cons, hb1w]
          have hlast : c'.edges.getLast? = some s(Sum.inr k, Sum.inl (anc k)) := by
            rw [← List.head?_reverse, ← Walk.edges_reverse, hc2, Walk.edges_cons, List.head?_cons,
              hb2w]
          have hlen_e : 2 ≤ c'.edges.length := by rw [Walk.length_edges]; omega
          cases he : c'.edges with
          | nil => rw [he] at hlen_e; simp at hlen_e
          | cons e0 es =>
            cases es with
            | nil => rw [he] at hlen_e; simp at hlen_e
            | cons e1 es' =>
              rw [he] at hnd hfirst hlast
              rw [List.nodup_cons] at hnd
              have he0 : e0 = s(Sum.inr k, Sum.inl (anc k)) :=
                Option.some.inj (by simpa using hfirst)
              have hml := List.mem_of_getLast? (show (e1 :: es').getLast? =
                  some s(Sum.inr k, Sum.inl (anc k)) by simpa using hlast)
              exact hnd.1 (he0.symm ▸ hml)
    have hback : ∀ {x y : V} (p : Tb.Walk (Sum.inl x) (Sum.inl y)),
        (∀ k : K, Sum.inr k ∉ p.support) →
        ∃ p0 : T.Walk x y, p0.length = p.length ∧
          p0.edges.map (Sym2.map Sum.inl) = p.edges ∧ p0.support.map Sum.inl = p.support := by
      intro x y p
      induction hn : p.length generalizing x y with
      | zero =>
        cases p with
        | nil => intro _; exact ⟨Walk.nil, rfl, rfl, rfl⟩
        | cons _ _ => simp at hn
      | succ n ih =>
        cases p with
        | nil => simp at hn
        | @cons _ z _ hxz p' =>
          intro hno
          cases z with
          | inr k => exact absurd (by simp) (hno k)
          | inl z' =>
            have hxzT : T.Adj x z' := hxz
            obtain ⟨q0, hql, hqe, hqs⟩ := ih p' (by simp at hn; exact hn)
              (fun k hm => hno k (by simp [hm]))
            exact ⟨Walk.cons hxzT q0, by simp [hql], by simp [hqe], by simp [hqs]⟩
    cases u with
    | inr k => exact hno_inr k (Walk.start_mem_support c)
    | inl u' =>
      obtain ⟨c0, hcl, hce, hcs⟩ := hback c hno_inr
      have hc0_cyc : c0.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · exact List.Nodup.of_map _ (hce ▸ hc.edges_nodup)
        · intro hnil; exact hc.ne_nil (by
            cases c with
            | nil => rfl
            | cons _ _ => simp [hnil] at hcl)
        · exact List.Nodup.of_map Sum.inl (by
            have h := hc.support_nodup; rw [← hcs] at h; rwa [List.map_tail])
      exact hT.isAcyclic c0 hc0_cyc
  have hTb : Tb.IsTree := ⟨hTb_conn, hTb_acyc⟩
  refine ⟨hTb, fun k => ⟨hdeg_inr k, hadj_inr k⟩, ?_⟩
  intro k1 k2 hk12
  -- Unique path from inr k1 to inr k2 goes inr k1 -> inl (anc k1) -> ... -> inl (anc k2) -> inr k2
  have hpath_k : uniquePath hTb (Sum.inr k1) (Sum.inr k2) =
      Walk.cons (hadj_inr k1)
        (((uniquePath hT (anc k1) (anc k2)).map emb.toHom).concat (hadj_inr k2).symm) := by
    refine (uniquePath_eq_of_isPath hTb ?_).symm
    have hmid : ((uniquePath hT (anc k1) (anc k2)).map emb.toHom).IsPath :=
      (uniquePath_isPath hT (anc k1) (anc k2)).map (f := emb.toHom) Sum.inl_injective
    have hcat : (((uniquePath hT (anc k1) (anc k2)).map emb.toHom).concat
        (hadj_inr k2).symm).IsPath := by
      refine hmid.concat ?_ (hadj_inr k2).symm
      rw [Walk.support_map]; simp
    refine Walk.IsPath.cons hcat ?_
    rw [Walk.support_concat, List.mem_append, Walk.support_map]
    simp [hk12]
  have hedges_k : (uniquePath hTb (Sum.inr k1) (Sum.inr k2)).edges =
      s(Sum.inr k1, Sum.inl (anc k1)) ::
        ((uniquePath hT (anc k1) (anc k2)).edges.map (Sym2.map Sum.inl) ++
          [s(Sum.inl (anc k2), Sum.inr k2)]) := by
    rw [hpath_k, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, Walk.edges_map]; rfl
  constructor
  · intro e
    obtain ⟨x, y⟩ := e
    change UsesTree Tb s(Sum.inl x, Sum.inl y) (Sum.inr k1) (Sum.inr k2) ↔
      UsesTree T s(x, y) (anc k1) (anc k2)
    rw [usesTree_iff_mem_edges_uniquePath hTb, usesTree_iff_mem_edges_uniquePath hT, hedges_k]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_map]
    have hne1 : s(Sum.inl x, Sum.inl y) ≠ s(Sum.inr k1, Sum.inl (anc k1)) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
    have hne2 : s(Sum.inl x, Sum.inl y) ≠ s(Sum.inl (anc k2), Sum.inr k2) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
    simp only [hne1, hne2, false_or, or_false]
    constructor
    · rintro ⟨e0, he0, hEq⟩
      have hEq' : Sym2.map Sum.inl e0 = Sym2.map Sum.inl s(x, y) := hEq
      exact (Sym2.map.injective Sum.inl_injective hEq') ▸ he0
    · intro hm; exact ⟨s(x, y), hm, rfl⟩
  · intro k
    rw [usesTree_iff_mem_edges_uniquePath hTb, hedges_k]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_map]
    have hnot_mid : ¬ ∃ a ∈ (uniquePath hT (anc k1) (anc k2)).edges,
        Sym2.map Sum.inl a = s(Sum.inr k, Sum.inl (anc k)) := by
      rintro ⟨e0, _, hEq⟩; obtain ⟨x, y⟩ := e0
      change s(Sum.inl x, Sum.inl y) = s(Sum.inr k, Sum.inl (anc k)) at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
    simp only [hnot_mid, false_or]
    constructor
    · rintro (h1 | h2)
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact Or.inl (Sum.inr.inj h')
        · cases h'
      · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
        · cases h'
        · exact Or.inr (Sum.inr.inj h')
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr Sym2.eq_swap

/-! ### Part 5.4: Final Proof of `TreeMulticommodityFlowGap.Lower` (`2/5`) -/

private theorem tree_mcf_gap_lower :
    Boundless.Problems.Curated.TreeMulticommodityFlowGap.Lower := by
  intro n m I x hfrac
  obtain ⟨hx01, hxcap⟩ := hfrac
  let Sself : Finset (Fin m) := univ.filter (fun f => I.src f = I.dst f)
  let Fsurv : Finset (Fin m) := univ.filter (fun f => I.src f ≠ I.dst f ∧ 0 < x f)
  have hdisj_SF : Disjoint Sself Fsurv := by
    rw [Finset.disjoint_left]; intro f h1 h2
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
  -- Partition sum over univ into Sself, Fsurv, and zero-value requests
  have hfrac_split : ∑ f : Fin m, I.w f * x f =
      (∑ f ∈ Sself, I.w f * x f) + (∑ f ∈ Fsurv, I.w f * x f) := by
    rw [← sum_union hdisj_SF]
    symm; refine sum_subset (subset_univ _) fun f _ hnot => ?_
    have hx0 : x f = 0 := by
      by_cases hsd : I.src f = I.dst f
      · exact absurd (mem_union_left Fsurv (mem_filter.mpr ⟨mem_univ _, hsd⟩)) hnot
      · have hle0 : ¬ 0 < x f := fun hp =>
          hnot (mem_union_right Sself (mem_filter.mpr ⟨mem_univ _, hsd, hp⟩))
        linarith [(hx01 f).1]
    rw [hx0, mul_zero]
  have hself_le : ∑ f ∈ Sself, I.w f * x f ≤ ∑ f ∈ Sself, I.w f := by
    refine sum_le_sum fun f _ => ?_
    nlinarith [I.w_nonneg f, (hx01 f).2]
  -- If Fsurv = ∅, S = Sself works immediately!
  by_cases hFemp : Fsurv = ∅
  · refine ⟨Sself, ?_, ?_⟩
    · intro e _
      have hemp : Sself.filter (fun f => Uses I e f) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro f hf
        obtain ⟨hfS, huse⟩ := mem_filter.mp hf
        have huse' : UsesTree I.G e (I.src f) (I.dst f) := huse
        rw [(mem_filter.mp hfS).2] at huse'
        exact usesTree_self I.G e (I.dst f) huse'
      rw [hemp, card_empty]; exact Nat.zero_le _
    · rw [hfrac_split, hFemp, sum_empty, add_zero]
      have hnn : 0 ≤ ∑ f ∈ Sself, I.w f := sum_nonneg fun f _ => I.w_nonneg f
      linarith
  -- Otherwise, attach 2 private leaves per surviving request and make 4 copies!
  let K := Fsurv × Bool
  have hne_ft : ∀ z : Fsurv, (z, false) ≠ (z, true) := fun _ h =>
    Bool.false_ne_true (congrArg Prod.snd h)
  let anc : K → Fin n := fun k => if k.2 then I.dst k.1.1 else I.src k.1.1
  let Tb := attachLeavesGraph I.G anc
  obtain ⟨hTb, hdeg_K, huses_K⟩ := tree_attach_leaves I.isTree anc
  -- Big edge capacities: max 1 (I.cap e) on original edges, 1 on leaf edges!
  let uBig : Sym2 (Fin n ⊕ K) → ℕ :=
    Sym2.lift ⟨fun a b => match a, b with
      | Sum.inl x1, Sum.inl x2 => max 1 (I.cap s(x1, x2))
      | _, _ => 1,
      fun a b => by cases a <;> cases b <;> simp [Sym2.eq_swap]⟩
  have huBig_pos : ∀ e ∈ Tb.edgeSet, 1 ≤ uBig e := by
    intro e _; obtain ⟨a, b⟩ := e
    cases a <;> cases b <;> simp [uBig]
  -- Enumerate 4 copies of Fsurv as `Fin q` (where `q = 4 * Fsurv.card`)
  let q := 4 * Fsurv.card
  let eCopy : Fin q ≃ Fin 4 × Fsurv :=
    (Fintype.equivOfCardEq (by simp [q, Fintype.card_fin, Fintype.card_coe]))
  let srcB : Fin q → Fin n ⊕ K := fun g => Sum.inr ((eCopy g).2, false)
  let dstB : Fin q → Fin n ⊕ K := fun g => Sum.inr ((eCopy g).2, true)
  let wB : Fin q → ℝ := fun g => I.w (eCopy g).2.1
  let xB : Fin q → ℝ := fun g => x (eCopy g).2.1
  -- No surviving request uses a 0-capacity edge of I.G!
  have hzero_cap : ∀ e ∈ I.G.edgeSet, I.cap e = 0 → ∀ f ∈ Fsurv, ¬ Uses I e f := by
    intro e he hcap0 f hf huse
    have hsum0 := hxcap e he
    rw [hcap0, Nat.cast_zero] at hsum0
    have hle : x f ≤ ∑ g ∈ univ.filter (fun g => Uses I e g), x g :=
      single_le_sum (fun g _ => (hx01 g).1) (mem_filter.mpr ⟨mem_univ _, huse⟩)
    linarith [(mem_filter.mp hf).2.2]
  -- Check xB is feasible for `4 * uBig` on EVERY edge of Tb!
  have hcapB : ∀ e ∈ Tb.edgeFinset,
      (∑ g ∈ univ.filter (fun g : Fin q => UsesTree Tb e (srcB g) (dstB g)), xB g) ≤
        ((4 * uBig e : ℕ) : ℝ) := by
    intro e he
    obtain ⟨a, b⟩ := e
    have hab : Tb.Adj a b := mem_edgeFinset.mp he
    cases a with
    | inl x1 => cases b with
      | inl x2 =>
        have h12 : I.G.Adj x1 x2 := hab
        have hu_eq : uBig s(Sum.inl x1, Sum.inl x2) = max 1 (I.cap s(x1, x2)) := rfl
        rw [hu_eq]
        -- Reindex via eCopy : Fin q ≃ Fin 4 × Fsurv
        have hsum_eq : (∑ g ∈ univ.filter (fun g : Fin q =>
            UsesTree Tb s(Sum.inl x1, Sum.inl x2) (srcB g) (dstB g)), xB g) =
            4 * (∑ f ∈ Fsurv.filter (fun f => Uses I s(x1, x2) f), x f) := by
          rw [sum_filter]
          have h1 : (∑ g : Fin q, if UsesTree Tb s(Sum.inl x1, Sum.inl x2) (srcB g) (dstB g)
              then xB g else 0) =
              ∑ p : Fin 4 × Fsurv, if Uses I s(x1, x2) p.2.1 then x p.2.1 else 0 := by
            refine Fintype.sum_equiv eCopy _ _ fun g => ?_
            have hiff := (huses_K ((eCopy g).2, false) ((eCopy g).2, true)
              (hne_ft _)).1 s(x1, x2)
            change (if UsesTree Tb (Sym2.map Sum.inl s(x1, x2)) _ _ then _ else _) = _
            rw [hiff]; rfl
          have h1' : (∑ p : Fin 4 × Fsurv, if Uses I s(x1, x2) p.2.1 then x p.2.1 else 0) =
              ∑ _r : Fin 4, ∑ y : Fsurv, if Uses I s(x1, x2) y.1 then x y.1 else 0 :=
            Fintype.sum_prod_type _
          rw [h1, h1', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
            Finset.sum_coe_sort Fsurv (fun f => if Uses I s(x1, x2) f then x f else 0),
            ← sum_filter]
        rw [hsum_eq]
        have hsub : Fsurv.filter (fun f => Uses I s(x1, x2) f) ⊆
            univ.filter (fun f => Uses I s(x1, x2) f) := filter_subset_filter _ (subset_univ _)
        have hle := sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => (hx01 f).1)
        have hcap_le := le_trans hle (hxcap s(x1, x2) h12)
        have hmax : (I.cap s(x1, x2) : ℝ) ≤ (max 1 (I.cap s(x1, x2)) : ℝ) := by
          exact_mod_cast le_max_right 1 (I.cap s(x1, x2))
        push_cast; linarith
      | inr k =>
        -- Leaf edge s(inl (anc k), inr k): only the 4 copies of k.1 use it!
        have hanc : x1 = anc k := hab
        have hu_eq : uBig s(Sum.inl x1, Sum.inr k) = 1 := rfl
        rw [hu_eq, hanc]
        have hsub : univ.filter (fun g : Fin q =>
            UsesTree Tb s(Sum.inl (anc k), Sum.inr k) (srcB g) (dstB g)) ⊆
            (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)) := by
          intro g hg
          have hu := (mem_filter.mp hg).2
          rw [Sym2.eq_swap] at hu
          have hor := ((huses_K ((eCopy g).2, false) ((eCopy g).2, true) (hne_ft _)).2 k).mp hu
          have hf_eq : (eCopy g).2 = k.1 := by
            rcases hor with h | h <;> exact (congrArg Prod.fst h).symm
          refine mem_image.mpr ⟨(eCopy g).1, mem_univ _, ?_⟩
          rw [← hf_eq, Prod.mk.eta, Equiv.symm_apply_apply]
        have hle1 : (∑ g ∈ univ.filter (fun g : Fin q =>
            UsesTree Tb s(Sum.inl (anc k), Sum.inr k) (srcB g) (dstB g)), xB g) ≤
            ∑ g ∈ (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)), (1 : ℝ) := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => (hx01 _).1))
            (sum_le_sum fun g _ => (hx01 _).2)
        have hle4 : (∑ _g ∈ (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)),
            (1 : ℝ)) ≤ 4 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          have : ((univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1))).card ≤ 4 :=
            le_trans card_image_le (by rw [card_univ, Fintype.card_fin])
          exact_mod_cast this
        have h4 : ((4 * 1 : ℕ) : ℝ) = 4 := by norm_num
        linarith
    | inr k => cases b with
      | inl x2 =>
        have hanc : anc k = x2 := hab
        have hu_eq : uBig s(Sum.inr k, Sum.inl x2) = 1 := rfl
        rw [hu_eq, ← hanc]
        have hsub : univ.filter (fun g : Fin q =>
            UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (srcB g) (dstB g)) ⊆
            (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)) := by
          intro g hg
          have hu := (mem_filter.mp hg).2
          have hor := ((huses_K ((eCopy g).2, false) ((eCopy g).2, true) (hne_ft _)).2 k).mp hu
          have hf_eq : (eCopy g).2 = k.1 := by
            rcases hor with h | h <;> exact (congrArg Prod.fst h).symm
          refine mem_image.mpr ⟨(eCopy g).1, mem_univ _, ?_⟩
          rw [← hf_eq, Prod.mk.eta, Equiv.symm_apply_apply]
        have hle1 : (∑ g ∈ univ.filter (fun g : Fin q =>
            UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (srcB g) (dstB g)), xB g) ≤
            ∑ g ∈ (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)), (1 : ℝ) := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => (hx01 _).1))
            (sum_le_sum fun g _ => (hx01 _).2)
        have hle4 : (∑ _g ∈ (univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1)),
            (1 : ℝ)) ≤ 4 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          have : ((univ : Finset (Fin 4)).image (fun r => eCopy.symm (r, k.1))).card ≤ 4 :=
            le_trans card_image_le (by rw [card_univ, Fintype.card_fin])
          exact_mod_cast this
        have h4 : ((4 * 1 : ℕ) : ℝ) = 4 := by norm_num
        linarith
      | inr _ => exact absurd hab (by simp [Tb, attachLeavesGraph])
  -- Step 1: KPP iterative LP rounding with +2 additive edge violation!
  obtain ⟨J, _, hJ_obj, hJ_cap⟩ := kpp_rounding hTb srcB dstB wB (fun g => I.w_nonneg _)
    (Fintype.card (Fin q) + Tb.edgeFinset.card) univ Tb.edgeFinset (fun e => 4 * uBig e) xB
    (by rw [card_univ]) (Subset.refl _) (fun g _ => hx01 _) hcapB
  have hJ_obj4 : 4 * (∑ f ∈ Fsurv, I.w f * x f) ≤ ∑ g ∈ J, wB g := by
    refine le_trans ?_ hJ_obj
    have heq : (∑ g : Fin q, wB g * xB g) = 4 * (∑ f ∈ Fsurv, I.w f * x f) := by
      have h1 : (∑ g : Fin q, wB g * xB g) = ∑ p : Fin 4 × Fsurv, I.w p.2.1 * x p.2.1 :=
        Fintype.sum_equiv eCopy _ _ (fun _ => rfl)
      rw [h1, Fintype.sum_prod_type]; dsimp only
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Finset.sum_coe_sort Fsurv (fun f => I.w f * x f)]
    rw [heq]
  -- Step 2: 10-color J on Tb via Harb Theorem 5.2!
  let sJ : J → Fin n ⊕ K := fun g => srcB g.1
  let tJ : J → Fin n ⊕ K := fun g => dstB g.1
  let bin0 : (Fin n ⊕ K) → J → ℕ := fun _ _ => 0
  have hvalidJ : TenColorValid Tb uBig sJ tJ bin0 := by
    refine ⟨huBig_pos, fun g => (hdeg_K _).1, fun g => (hdeg_K _).1,
      fun g h => hne_ft (eCopy g.1).2 (Sum.inr.inj h), ?_, ?_, ?_⟩
    · intro x y hx1 hxy g _; dsimp [bin0]; exact huBig_pos s(x, y) hxy
    · intro x hx1 b
      cases x with
      | inl a =>
        have hemp : univ.filter (fun g : J => (sJ g = Sum.inl a ∨ tJ g = Sum.inl a) ∧
            bin0 (Sum.inl a) g = b) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro g hg
          rcases (mem_filter.mp hg).2.1 with h | h <;> cases h
        rw [hemp, card_empty]; omega
      | inr k =>
        have hsub : (univ.filter (fun g : J => (sJ g = Sum.inr k ∨ tJ g = Sum.inr k) ∧
            bin0 (Sum.inr k) g = b)).image Subtype.val ⊆
            J.filter (fun g : Fin q =>
              UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (srcB g) (dstB g)) := by
          intro g hg; obtain ⟨g', hg', rfl⟩ := mem_image.mp hg
          refine mem_filter.mpr ⟨g'.2, ?_⟩
          rcases (mem_filter.mp hg').2.1 with hs | ht
          · exact ((huses_K _ _ (hne_ft _)).2 k).mpr (Or.inl (Sum.inr.inj hs).symm)
          · exact ((huses_K _ _ (hne_ft _)).2 k).mpr (Or.inr (Sum.inr.inj ht).symm)
        rw [← card_image_of_injective _ Subtype.val_injective]
        have hcap := hJ_cap s(Sum.inr k, Sum.inl (anc k)) (mem_edgeFinset.mpr (hdeg_K k).2)
        have hu1 : uBig s(Sum.inr k, Sum.inl (anc k)) = 1 := rfl
        rw [hu1] at hcap
        exact le_trans (card_le_card hsub) hcap
    · intro x y hxy _ _
      have hsub : (univ.filter (fun g : J => UsesTree Tb s(x, y) (sJ g) (tJ g))).image
          Subtype.val ⊆ J.filter (fun g : Fin q => UsesTree Tb s(x, y) (srcB g) (dstB g)) := by
        intro g hg; obtain ⟨g', hg', rfl⟩ := mem_image.mp hg
        exact mem_filter.mpr ⟨g'.2, (mem_filter.mp hg').2⟩
      rw [← card_image_of_injective _ Subtype.val_injective]
      exact le_trans (card_le_card hsub) (hJ_cap s(x, y) (mem_edgeFinset.mpr hxy))
  obtain ⟨col, _, hcol_cap⟩ := ten_color_tree (treeMeasure hTb sJ tJ) (Fin n ⊕ K) J Tb hTb uBig
    sJ tJ bin0 rfl hvalidJ
  -- Step 3: Pigeonhole over `Fin 10`!
  have hsum_cols : ∑ c : Fin 10, ∑ g ∈ univ.filter (fun g : J => col g = c), wB g.1 =
      ∑ g ∈ J, wB g := by
    rw [← sum_biUnion]
    · rw [← Finset.sum_coe_sort J wB]
      congr 1; ext g; simp
    · intro c1 _ c2 _ hne
      exact Finset.disjoint_left.mpr fun g h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hex_c0 : ∃ c0 : Fin 10,
      (∑ g ∈ J, wB g) ≤ 10 * ∑ g ∈ univ.filter (fun g : J => col g = c0), wB g.1 := by
    by_contra hall; push Not at hall
    have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 10)))
      ⟨0, mem_univ _⟩ (fun c _ => hall c)
    rw [← mul_sum, hsum_cols, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hlt
    linarith
  obtain ⟨c0, hc0⟩ := hex_c0
  let Jc0 := univ.filter (fun g : J => col g = c0)
  -- At most 1 copy per surviving request f ∈ Fsurv has color c0 (private leaf capacity = 1)!
  have hproj_inj : Set.InjOn (fun g : J => (eCopy g.1).2.1) (Jc0 : Set J) := by
    intro g1 hg1 g2 hg2 hEq
    by_contra hne
    have hf_eq : (eCopy g1.1).2 = (eCopy g2.1).2 := Subtype.ext hEq
    let k : K := ((eCopy g1.1).2, false)
    have h1u : UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (sJ g1) (tJ g1) :=
      ((huses_K _ _ (hne_ft _)).2 k).mpr (Or.inl rfl)
    have h2u : UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (sJ g2) (tJ g2) :=
      ((huses_K _ _ (hne_ft _)).2 k).mpr (Or.inl (by simp [k, hf_eq]))
    have hsub : ({g1, g2} : Finset J) ⊆
        univ.filter (fun g : J => UsesTree Tb s(Sum.inr k, Sum.inl (anc k)) (sJ g) (tJ g) ∧
          col g = c0) := by
      intro g hg; rcases mem_insert.mp hg with rfl | hg'
      · exact mem_filter.mpr ⟨mem_univ _, h1u, (mem_filter.mp (mem_coe.mp hg1)).2⟩
      · rw [mem_singleton.mp hg']
        exact mem_filter.mpr ⟨mem_univ _, h2u, (mem_filter.mp (mem_coe.mp hg2)).2⟩
    have hle := le_trans (by rw [card_pair hne]) (card_le_card hsub)
    have hcap1 := hcol_cap s(Sum.inr k, Sum.inl (anc k)) (hdeg_K k).2 c0
    have hu1 : uBig s(Sum.inr k, Sum.inl (anc k)) = 1 := rfl
    rw [hu1] at hcap1; omega
  let Ssurv : Finset (Fin m) := Jc0.image (fun g : J => (eCopy g.1).2.1)
  have hSsurv_sub : Ssurv ⊆ Fsurv := by
    intro f hf; obtain ⟨g, _, rfl⟩ := mem_image.mp hf; exact (eCopy g.1).2.2
  have hdisj_S : Disjoint Sself Ssurv := disjoint_of_subset_right hSsurv_sub hdisj_SF
  refine ⟨Sself ∪ Ssurv, ?_, ?_⟩
  · -- IntFeasible I (Sself ∪ Ssurv)
    intro e he
    obtain ⟨x1, x2⟩ := e
    have h12 : I.G.Adj x1 x2 := he
    by_cases hcap0 : I.cap s(x1, x2) = 0
    · have hemp : (Sself ∪ Ssurv).filter (fun f => Uses I s(x1, x2) f) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro f hf
        obtain ⟨hfU, huse⟩ := mem_filter.mp hf
        rcases mem_union.mp hfU with hf1 | hf2
        · have huse' : UsesTree I.G s(x1, x2) (I.src f) (I.dst f) := huse
          rw [(mem_filter.mp hf1).2] at huse'
          exact usesTree_self I.G s(x1, x2) (I.dst f) huse'
        · exact hzero_cap s(x1, x2) h12 hcap0 f (hSsurv_sub hf2) huse
      rw [hemp, card_empty]; omega
    · have hsub : (Sself ∪ Ssurv).filter (fun f => Uses I s(x1, x2) f) ⊆
          (univ.filter (fun g : J =>
            UsesTree Tb s(Sum.inl x1, Sum.inl x2) (sJ g) (tJ g) ∧ col g = c0)).image
            (fun g : J => (eCopy g.1).2.1) := by
        intro f hf; obtain ⟨hfU, huse⟩ := mem_filter.mp hf
        rcases mem_union.mp hfU with hf1 | hf2
        · have huse' : UsesTree I.G s(x1, x2) (I.src f) (I.dst f) := huse
          rw [(mem_filter.mp hf1).2] at huse'
          exact absurd huse' (usesTree_self I.G s(x1, x2) (I.dst f))
        · obtain ⟨g, hg, rfl⟩ := mem_image.mp hf2
          refine mem_image.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, ?_, (mem_filter.mp hg).2⟩, rfl⟩
          exact ((huses_K ((eCopy g.1).2, false) ((eCopy g.1).2, true)
            (hne_ft _)).1 s(x1, x2)).mpr huse
      have hcap := hcol_cap s(Sum.inl x1, Sum.inl x2) h12 c0
      have hu_eq : uBig s(Sum.inl x1, Sum.inl x2) = I.cap s(x1, x2) := by
        change max 1 (I.cap s(x1, x2)) = I.cap s(x1, x2); omega
      rw [hu_eq] at hcap
      exact le_trans (card_le_card hsub) (le_trans card_image_le hcap)
  · -- Weight bound: (2 / 5) * ∑ w * x ≤ ∑_{Sself ∪ Ssurv} w
    rw [sum_union hdisj_S, hfrac_split]
    have hSsurv_w : ∑ f ∈ Ssurv, I.w f = ∑ g ∈ Jc0, wB g.1 := sum_image hproj_inj
    rw [hSsurv_w]
    have hself_nn : 0 ≤ ∑ f ∈ Sself, I.w f := sum_nonneg fun f _ => I.w_nonneg f
    linarith

end CsBRout0031Lower

theorem BR.solution : Boundless.Problems.Curated.TreeMulticommodityFlowGap.Lower :=
  CsBRout0031Lower.tree_mcf_gap_lower

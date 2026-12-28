import Boundless.Problems.FC.WowiiConjecture84
import Mathlib.Tactic

namespace Wowii84Proof

open SimpleGraph Boundless.Problems.FC.WowiiConjecture84

section Section1

variable {α : Type*}

lemma bddAbove_inducedTreeSizes [Fintype α] (G : SimpleGraph α) :
    BddAbove { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree } := by
  refine ⟨Fintype.card α, ?_⟩
  rintro n ⟨s, rfl, _⟩
  exact Finset.card_le_univ s

lemma card_le_largestInducedTreeSize [Fintype α] (G : SimpleGraph α) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsTree) : s.card ≤ largestInducedTreeSize G :=
  le_csSup (bddAbove_inducedTreeSizes G) ⟨s, rfl, hs⟩

lemma exists_max_induced_tree [Fintype α] [Nonempty α] (G : SimpleGraph α) :
    ∃ s : Finset α, s.card = largestInducedTreeSize G ∧ (G.induce (s : Set α)).IsTree := by
  obtain ⟨v⟩ := ‹Nonempty α›
  have hne : { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }.Nonempty := by
    refine ⟨1, {v}, Finset.card_singleton v, ?_⟩
    rw [SimpleGraph.isTree_iff]
    have : Nonempty (({v} : Finset α) : Set α) := ⟨⟨v, by simp⟩⟩
    refine ⟨Connected.mk (fun a b => ?_), fun a c hc => ?_⟩
    · have ha : a.1 = v := by simpa using a.2
      have hb : b.1 = v := by simpa using b.2
      have : a = b := Subtype.ext (ha.trans hb.symm)
      subst this; exact Reachable.refl _
    · have hlen := hc.three_le_length
      have h1 := c.adj_getVert_succ (i := 0) (by omega)
      have ha : (c.getVert 0).1 = v := by simpa using (c.getVert 0).2
      have hb : (c.getVert 1).1 = v := by simpa using (c.getVert 1).2
      have h1' : G.Adj (c.getVert 0).1 (c.getVert 1).1 := h1
      rw [ha, hb] at h1'
      exact G.loopless.irrefl v h1'
  exact Nat.sSup_mem hne (bddAbove_inducedTreeSizes G)

lemma dist_triangle_conn (G : SimpleGraph α) (hG : G.Connected) (u v w : α) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
  have hle := G.dist_le (p.append q)
  rw [Walk.length_append, hp, hq] at hle
  exact hle

lemma edist_eq_coe_dist_conn (G : SimpleGraph α) (hG : G.Connected) (u v : α) :
    G.edist u v = (G.dist u v : ℕ∞) := by
  have hreach : G.Reachable u v := hG u v
  have hne : G.edist u v ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
  rw [SimpleGraph.dist]
  exact (ENat.natCast_toNat hne).symm

lemma dist_le_one_of_adj (G : SimpleGraph α) {u v : α} (h : G.Adj u v) : G.dist u v ≤ 1 := by
  have := G.dist_le (Walk.cons h Walk.nil)
  simpa using this

lemma dist_eq_one_of_adj (G : SimpleGraph α) {u v : α} (h : G.Adj u v) : G.dist u v = 1 := by
  have hle := dist_le_one_of_adj G h
  have hne : G.dist u v ≠ 0 := by
    intro h0
    have hreach : G.Reachable u v := h.reachable
    rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0
    rcases h0 with rfl | hnr
    · exact G.loopless.irrefl u h
    · exact hnr hreach
  omega

lemma dist_eq_zero_iff_conn (G : SimpleGraph α) (hG : G.Connected) (u v : α) :
    G.dist u v = 0 ↔ u = v := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h => h.resolve_right (fun hnr => hnr (hG u v)), Or.inl⟩

lemma eccent_le_coe_iff (G : SimpleGraph α) (hG : G.Connected) (u : α) (k : ℕ) :
    G.eccent u ≤ (k : ℕ∞) ↔ ∀ v : α, G.dist u v ≤ k := by
  rw [SimpleGraph.eccent, iSup_le_iff]
  constructor
  · intro h v
    have hv := h v
    rw [edist_eq_coe_dist_conn G hG u v] at hv
    exact Nat.cast_le.mp hv
  · intro h v
    rw [edist_eq_coe_dist_conn G hG u v]
    exact Nat.cast_le.mpr (h v)

lemma exists_dist_ge_of_coe_le_eccent [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) (u : α) (k : ℕ)
    (h : (k : ℕ∞) ≤ G.eccent u) : ∃ v : α, k ≤ G.dist u v := by
  by_contra hno
  push Not at hno
  cases k with
  | zero =>
    obtain ⟨v⟩ := ‹Nonempty α›
    exact absurd (hno v) (Nat.not_lt_zero _)
  | succ k' =>
    have hle : G.eccent u ≤ (k' : ℕ∞) := (eccent_le_coe_iff G hG u k').mpr (fun v => Nat.lt_succ_iff.mp (hno v))
    have hlt : (k' : ℕ∞) < ((k' + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k')
    exact not_lt_of_ge (le_trans h hle) hlt

lemma radius_ne_top_conn [Fintype α] [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    G.radius ≠ ⊤ := by
  obtain ⟨u⟩ := ‹Nonempty α›
  let M : ℕ := Finset.univ.sup (fun v => G.dist u v)
  have h1 : G.radius ≤ G.eccent u := iInf_le _ u
  have h2 : G.eccent u ≤ (M : ℕ∞) := by
    rw [eccent_le_coe_iff G hG u M]
    intro v
    exact Finset.le_sup (f := fun v => G.dist u v) (Finset.mem_univ v)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) (le_trans h1 h2)

lemma radius_eq_coe_toNat [Fintype α] [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    G.radius = (G.radius.toNat : ℕ∞) :=
  (ENat.natCast_toNat (radius_ne_top_conn G hG)).symm

lemma radius_toNat_le_iff [Fintype α] [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) (k : ℕ) :
    G.radius.toNat ≤ k ↔ ∃ u : α, ∀ v : α, G.dist u v ≤ k := by
  have hr : G.radius = (G.radius.toNat : ℕ∞) := radius_eq_coe_toNat G hG
  constructor
  · intro h
    have hle : G.radius ≤ (k : ℕ∞) := by rw [hr]; exact Nat.cast_le.mpr h
    obtain ⟨u, hu⟩ : ∃ u : α, G.eccent u = G.radius := by
      have : ∃ u ∈ (Finset.univ : Finset α), ∀ v ∈ (Finset.univ : Finset α), G.eccent u ≤ G.eccent v :=
        Finset.exists_min_image Finset.univ G.eccent Finset.univ_nonempty
      obtain ⟨u, _, hu⟩ := this
      refine ⟨u, le_antisymm ?_ (iInf_le _ u)⟩
      exact le_iInf (fun v => hu v (Finset.mem_univ v))
    refine ⟨u, (eccent_le_coe_iff G hG u k).mp ?_⟩
    rw [hu]; exact hle
  · rintro ⟨u, hu⟩
    have h1 : G.radius ≤ (k : ℕ∞) := le_trans (iInf_le _ u) ((eccent_le_coe_iff G hG u k).mpr hu)
    rw [hr] at h1
    exact Nat.cast_le.mp h1

lemma exists_dist_ge_radius [Fintype α] [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) (u : α) :
    ∃ v : α, G.radius.toNat ≤ G.dist u v := by
  apply exists_dist_ge_of_coe_le_eccent G hG u G.radius.toNat
  rw [← radius_eq_coe_toNat G hG]
  exact iInf_le _ u

lemma induce_dist_ge (G : SimpleGraph α) (S : Set α) (x y : S)
    (hreach : (G.induce S).Reachable x y) : G.dist x.1 y.1 ≤ (G.induce S).dist x y := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hle := G.dist_le (p.map (Embedding.induce S).toHom)
  rw [Walk.length_map, hp] at hle
  exact hle

lemma largestInducedTreeSize_induce_le [Fintype α] (G : SimpleGraph α) (S : Set α) [Fintype S] :
    largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G := by
  by_cases hne : Nonempty S
  · obtain ⟨t, ht_card, ht_tree⟩ := exists_max_induced_tree (G.induce S)
    rw [← ht_card]
    let s : Finset α := t.map (Function.Embedding.subtype _)
    have hs_card : s.card = t.card := Finset.card_map _
    rw [← hs_card]
    apply card_le_largestInducedTreeSize G
    let e : (t : Set S) ≃ (s : Set α) :=
      { toFun := fun x => ⟨x.1.1, by
          simp only [s, Finset.coe_map, Set.mem_image, Function.Embedding.coe_subtype]
          exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hy : ∃ z ∈ t, z.1 = y.1 := by
            have := y.2
            simp only [s, Finset.coe_map, Set.mem_image, Function.Embedding.coe_subtype] at this
            exact this
          ⟨⟨y.1, by obtain ⟨z, _, hz⟩ := hy; rw [← hz]; exact z.2⟩, by
            obtain ⟨z, hz, hzeq⟩ := hy
            have hzeq' : (⟨y.1, by rw [← hzeq]; exact z.2⟩ : S) = z := Subtype.ext hzeq.symm
            rw [Finset.mem_coe, hzeq']; exact hz⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    let iso : ((G.induce S).induce (t : Set S)) ≃g (G.induce (s : Set α)) :=
      { toEquiv := e
        map_rel_iff' := fun {_ _} => Iff.rfl }
    rw [SimpleGraph.isTree_iff] at ht_tree ⊢
    exact ⟨iso.connected_iff.mp ht_tree.1, iso.isAcyclic_iff.mp ht_tree.2⟩
  · have hemp : { n | ∃ t : Finset S, t.card = n ∧ ((G.induce S).induce (t : Set S)).IsTree } = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t _ ht
      have hconn := (SimpleGraph.isTree_iff _).mp ht |>.1
      obtain ⟨x⟩ := hconn.nonempty
      exact hne ⟨x.1⟩
    unfold largestInducedTreeSize
    rw [hemp, csSup_empty]
    exact Nat.zero_le _

/-- Walk prefix of length `i`. -/
def walkTake {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ), i ≤ p.length →
    G.Walk u (p.getVert i)
  | _, _, .nil, 0, _ => .nil
  | _, _, .cons _ _, 0, _ => .nil
  | _, _, .cons h p, i + 1, hi => .cons h (walkTake p i (Nat.le_of_succ_le_succ hi))

lemma walkTake_length {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length),
    (walkTake p i hi).length = i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi => by simp [walkTake, walkTake_length p i _]

lemma walkTake_getVert {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length)
    (k : ℕ), k ≤ i → (walkTake p i hi).getVert k = p.getVert k
  | _, _, .nil, 0, _, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | _, _, .cons _ _, 0, _, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | _, _, .cons _ p, i + 1, hi, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi, k + 1, hk => by
    simp only [walkTake, Walk.getVert_cons_succ]
    exact walkTake_getVert p i (Nat.le_of_succ_le_succ hi) k (Nat.le_of_succ_le_succ hk)

/-- Walk suffix starting at index `i`. -/
def walkDrop {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ), i ≤ p.length →
    G.Walk (p.getVert i) v
  | _, _, .nil, 0, _ => .nil
  | _, _, .cons h p, 0, _ => .cons h p
  | _, _, .cons _ p, i + 1, hi => walkDrop p i (Nat.le_of_succ_le_succ hi)

lemma walkDrop_length {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length),
    (walkDrop p i hi).length = p.length - i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi => by
    simp only [walkDrop, Walk.length_cons, Nat.add_sub_add_right]
    exact walkDrop_length p i _

lemma walkDrop_getVert {G : SimpleGraph α} : ∀ {u v : α} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) (k : ℕ),
    (walkDrop p i hi).getVert k = p.getVert (i + k)
  | _, _, .nil, 0, _, k => by simp only [walkDrop, Nat.zero_add]; rfl
  | _, _, .cons _ _, 0, _, k => by simp only [walkDrop, Nat.zero_add]; rfl
  | _, _, .cons _ p, i + 1, hi, k => by
    simp only [walkDrop, Nat.succ_add, Walk.getVert_cons_succ]
    exact walkDrop_getVert p i (Nat.le_of_succ_le_succ hi) k

lemma shortest_walk_dist_left (G : SimpleGraph α) (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h1 : G.dist u (p.getVert i) ≤ i := by
    have := G.dist_le (walkTake p i hi)
    rwa [walkTake_length] at this
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have := G.dist_le (walkDrop p i hi)
    rwa [walkDrop_length] at this
  have htri := dist_triangle_conn G hG u (p.getVert i) v
  omega

lemma shortest_walk_dist_right (G : SimpleGraph α) (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) v = p.length - i := by
  have h1 := shortest_walk_dist_left G hG p hp hi
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have := G.dist_le (walkDrop p i hi)
    rwa [walkDrop_length] at this
  have htri := dist_triangle_conn G hG u (p.getVert i) v
  omega

lemma shortest_walk_dist_between (G : SimpleGraph α) (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hdi := shortest_walk_dist_left G hG p hp (le_trans hij hj)
  have hdj := shortest_walk_dist_left G hG p hp hj
  have hle : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    let q := walkDrop p i (le_trans hij hj)
    have hqlen : q.length = p.length - i := walkDrop_length p i (le_trans hij hj)
    have hji : j - i ≤ q.length := by omega
    have hget : q.getVert (j - i) = p.getVert j := by
      have := walkDrop_getVert p i (le_trans hij hj) (j - i)
      have hsum : i + (j - i) = j := by omega
      rwa [hsum] at this
    have htake := G.dist_le (walkTake q (j - i) hji)
    rw [walkTake_length, hget] at htake
    exact htake
  have htri := dist_triangle_conn G hG u (p.getVert i) (p.getVert j)
  omega

/-- Path graph on `Fin m`. -/
def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

lemma pathGraph_connected (m : ℕ) [Nonempty (Fin m)] : (pathGraph m).Connected := by
  have hreach0 : ∀ i : Fin m, (pathGraph m).Reachable ⟨0, Fin.pos i⟩ i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 := ih hk'
      have hadj : (pathGraph m).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact h1.trans hadj.reachable
  exact Connected.mk (fun u v => (hreach0 u).symm.trans (hreach0 v))

lemma pathGraph_isAcyclic (m : ℕ) : (pathGraph m).IsAcyclic := by
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, by simp⟩
  obtain ⟨mx, hmx_mem, hmx_max⟩ := Finset.exists_max_image c.support.toFinset (fun x : Fin m => x.1) hne
  have hmx_sup : mx ∈ c.support := List.mem_toFinset.mp hmx_mem
  let c' := c.rotate mx hmx_sup
  have hc' : c'.IsCycle := hc.rotate hmx_sup
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_eq : ∀ x : Fin m, x ∈ c'.support → x.1 ≤ mx.1 := by
    intro x hx
    have : x ∈ c.support := (Walk.mem_support_rotate_iff c mx hmx_sup).mp hx
    exact hmx_max x (List.mem_toFinset.mpr this)
  have ha_adj : (pathGraph m).Adj mx (c'.getVert 1) := by
    have hstep := c'.adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at hstep
  have hb_adj : (pathGraph m).Adj (c'.getVert (c'.length - 1)) mx := by
    have hstep := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have heq : c'.length - 1 + 1 = c'.length := by omega
    rw [heq, Walk.getVert_length] at hstep
    exact hstep
  have ha_le : (c'.getVert 1).1 ≤ mx.1 := hsupp_eq _ (Walk.getVert_mem_support c' 1)
  have hb_le : (c'.getVert (c'.length - 1)).1 ≤ mx.1 := hsupp_eq _ (Walk.getVert_mem_support c' (c'.length - 1))
  have ha_eq : (c'.getVert 1).1 + 1 = mx.1 := by
    rcases ha_adj with h1 | h2 <;> omega
  have hb_eq : (c'.getVert (c'.length - 1)).1 + 1 = mx.1 := by
    rcases hb_adj with h1 | h2 <;> omega
  have hab : c'.getVert 1 = c'.getVert (c'.length - 1) := Fin.ext (by omega)
  have hnd := hc'.support_nodup
  have hget1 : c'.support.tail[0]'(by simp [Walk.length_support]; omega) = c'.getVert 1 := by
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem c' (by omega)]
  have hget2 : c'.support.tail[c'.length - 2]'(by simp [Walk.length_support]; omega) = c'.getVert (c'.length - 1) := by
    rw [List.getElem_tail]
    have heq : c'.length - 2 + 1 = c'.length - 1 := by omega
    simp only [heq]
    exact (Walk.getVert_eq_support_getElem c' (by omega)).symm
  have heq_idx : 0 = c'.length - 2 :=
    (List.Nodup.getElem_inj_iff hnd).mp (hget1.trans (hab.trans hget2.symm))
  omega

lemma pathGraph_isTree (m : ℕ) (hm : 0 < m) : (pathGraph m).IsTree := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [SimpleGraph.isTree_iff]
  exact ⟨pathGraph_connected m, pathGraph_isAcyclic m⟩

/-- Any induced path of `m ≥ 1` vertices gives `m ≤ largestInducedTreeSize G`. -/
lemma induced_path_le_tree [Fintype α] [DecidableEq α] (G : SimpleGraph α) {m : ℕ} (hm : 0 < m)
    (f : Fin m → α) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i j : Fin m, G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    m ≤ largestInducedTreeSize G := by
  let s : Finset α := Finset.univ.image f
  have hcard : s.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply card_le_largestInducedTreeSize G
  have hmem : ∀ i : Fin m, f i ∈ (s : Set α) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  let e : Fin m ≃ (s : Set α) := Equiv.ofBijective (fun i => ⟨f i, hmem i⟩)
    ⟨fun i j h => hf_inj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
       exact ⟨i, rfl⟩⟩
  let iso : pathGraph m ≃g G.induce (s : Set α) :=
    { toEquiv := e
      map_rel_iff' := fun {i j} => hf_adj i j }
  have htree := (SimpleGraph.isTree_iff _).mp (pathGraph_isTree m hm)
  rw [SimpleGraph.isTree_iff]
  exact ⟨iso.connected_iff.mp htree.1, iso.isAcyclic_iff.mp htree.2⟩

/-- A shortest walk of length `L` yields `L + 1 ≤ largestInducedTreeSize G`. -/
lemma shortest_walk_le_tree [Fintype α] [DecidableEq α] (G : SimpleGraph α) (hG : G.Connected)
    {u v : α} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.length + 1 ≤ largestInducedTreeSize G := by
  apply induced_path_le_tree G (Nat.succ_pos _) (fun i : Fin (p.length + 1) => p.getVert i.1)
  · intro i j hij
    dsimp only at hij
    have hi := shortest_walk_dist_left G hG p hp (Nat.le_of_lt_succ i.2)
    have hj := shortest_walk_dist_left G hG p hp (Nat.le_of_lt_succ j.2)
    rw [hij] at hi
    exact Fin.ext (by omega)
  · intro i j
    constructor
    · intro hadj
      have hi := shortest_walk_dist_left G hG p hp (Nat.le_of_lt_succ i.2)
      have hj := shortest_walk_dist_left G hG p hp (Nat.le_of_lt_succ j.2)
      have h1 := dist_triangle_conn G hG u (p.getVert i.1) (p.getVert j.1)
      have h2 := dist_triangle_conn G hG u (p.getVert j.1) (p.getVert i.1)
      have hd := dist_eq_one_of_adj G hadj
      have hds := dist_eq_one_of_adj G hadj.symm
      have hne : i.1 ≠ j.1 := by
        intro heq
        have : p.getVert i.1 = p.getVert j.1 := by rw [heq]
        exact G.loopless.irrefl _ (this ▸ hadj)
      omega
    · rintro (h | h)
      · rw [← h]
        exact p.adj_getVert_succ (by omega)
      · rw [← h]
        exact (p.adj_getVert_succ (by omega)).symm

/-- Attaching a degree-1 leaf to an induced tree preserves `IsTree`. -/
lemma attach_leaf_isTree [DecidableEq α] (G : SimpleGraph α) {s : Finset α} {v c : α}
    (hs : (G.induce (s : Set α)).IsTree) (hc : c ∈ s)
    (hadj : G.Adj v c) (huniq : ∀ x ∈ s, G.Adj v x → x = c) :
    (G.induce ((insert v s : Finset α) : Set α)).IsTree := by
  have hs' := (SimpleGraph.isTree_iff _).mp hs
  rw [SimpleGraph.isTree_iff]
  have hsub : ∀ x : (s : Set α), x.1 ∈ ((insert v s : Finset α) : Set α) := fun x =>
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem x.2)
  let incHom : (G.induce (s : Set α)) →g (G.induce ((insert v s : Finset α) : Set α)) :=
    { toFun := fun z => ⟨z.1, hsub z⟩
      map_rel' := fun h => h }
  have hinc_reach : ∀ x y : (s : Set α),
      (G.induce ((insert v s : Finset α) : Set α)).Reachable ⟨x.1, hsub x⟩ ⟨y.1, hsub y⟩ := by
    intro x y
    obtain ⟨w⟩ := hs'.1 x y
    exact ⟨w.map incHom⟩
  have : Nonempty ((insert v s : Finset α) : Set α) := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩⟩
  refine ⟨Connected.mk (fun a b => ?_), ?_⟩
  · have ha : a.1 = v ∨ a.1 ∈ s := by simpa using a.2
    have hb : b.1 = v ∨ b.1 ∈ s := by simpa using b.2
    have hvc : (G.induce ((insert v s : Finset α) : Set α)).Adj
        ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩ ⟨c, hsub ⟨c, hc⟩⟩ := hadj
    rcases ha with hav | has <;> rcases hb with hbv | hbs
    · have : a = b := Subtype.ext (hav.trans hbv.symm)
      subst this; exact Reachable.refl _
    · have haeq : a = ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩ := Subtype.ext hav
      rw [haeq]
      exact hvc.reachable.trans (hinc_reach ⟨c, hc⟩ ⟨b.1, hbs⟩)
    · have hbeq : b = ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩ := Subtype.ext hbv
      rw [hbeq]
      exact (hinc_reach ⟨a.1, has⟩ ⟨c, hc⟩).trans hvc.symm.reachable
    · exact hinc_reach ⟨a.1, has⟩ ⟨b.1, hbs⟩
  · intro x cyc hcyc
    let v' : ((insert v s : Finset α) : Set α) := ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v s)⟩
    by_cases hv_in : v' ∈ cyc.support
    · let cyc' := cyc.rotate v' hv_in
      have hcyc' : cyc'.IsCycle := hcyc.rotate hv_in
      have hlen : 3 ≤ cyc'.length := hcyc'.three_le_length
      have h1 : G.Adj v (cyc'.getVert 1).1 := by
        have hstep := cyc'.adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero] at hstep
        exact hstep
      have h2 : G.Adj (cyc'.getVert (cyc'.length - 1)).1 v := by
        have hstep := cyc'.adj_getVert_succ (i := cyc'.length - 1) (by omega)
        have heq : cyc'.length - 1 + 1 = cyc'.length := by omega
        rw [heq, Walk.getVert_length] at hstep
        exact hstep
      have ha_eq : (cyc'.getVert 1).1 = c := by
        have hmem : (cyc'.getVert 1).1 = v ∨ (cyc'.getVert 1).1 ∈ s := by simpa using (cyc'.getVert 1).2
        rcases hmem with heq | hmem
        · rw [heq] at h1; exact absurd h1 (G.loopless.irrefl v)
        · exact huniq _ hmem h1
      have hb_eq : (cyc'.getVert (cyc'.length - 1)).1 = c := by
        have hmem : (cyc'.getVert (cyc'.length - 1)).1 = v ∨ (cyc'.getVert (cyc'.length - 1)).1 ∈ s := by
          simpa using (cyc'.getVert (cyc'.length - 1)).2
        rcases hmem with heq | hmem
        · rw [heq] at h2; exact absurd h2 (G.loopless.irrefl v)
        · exact huniq _ hmem h2.symm
      have hab : cyc'.getVert 1 = cyc'.getVert (cyc'.length - 1) := Subtype.ext (ha_eq.trans hb_eq.symm)
      have hnd := hcyc'.support_nodup
      have hget1 : cyc'.support.tail[0]'(by simp [Walk.length_support]; omega) = cyc'.getVert 1 := by
        rw [List.getElem_tail, Walk.getVert_eq_support_getElem cyc' (by omega)]
      have hget2 : cyc'.support.tail[cyc'.length - 2]'(by simp [Walk.length_support]; omega) = cyc'.getVert (cyc'.length - 1) := by
        rw [List.getElem_tail]
        have heq : cyc'.length - 2 + 1 = cyc'.length - 1 := by omega
        simp only [heq]
        exact (Walk.getVert_eq_support_getElem cyc' (by omega)).symm
      have heq_idx : 0 = cyc'.length - 2 :=
        (List.Nodup.getElem_inj_iff hnd).mp (hget1.trans (hab.trans hget2.symm))
      omega
    · have hmem_s : ∀ z ∈ cyc.support, z.1 ∈ s := by
        intro z hz
        have h1 : z.1 = v ∨ z.1 ∈ s := by simpa using z.2
        rcases h1 with hzv | hzs
        · exfalso; exact hv_in (by convert hz; exact Subtype.ext hzv.symm)
        · exact hzs
      have pullback : ∀ {a b : ((insert v s : Finset α) : Set α)}
          (w : (G.induce ((insert v s : Finset α) : Set α)).Walk a b)
          (hw : ∀ z ∈ w.support, z.1 ∈ s),
          ∃ w' : (G.induce (s : Set α)).Walk ⟨a.1, hw a (Walk.start_mem_support w)⟩ ⟨b.1, hw b (Walk.end_mem_support w)⟩,
            w'.map incHom = w := by
        intro a b w
        induction w with
        | nil =>
          intro hw
          exact ⟨.nil, rfl⟩
        | cons hadj w ih =>
          intro hw
          have hw' : ∀ z ∈ w.support, z.1 ∈ s := fun z hz => hw z (List.mem_cons_of_mem _ hz)
          obtain ⟨w', hw'_eq⟩ := ih hw'
          have hadj' : (G.induce (s : Set α)).Adj
              ⟨_, hw _ (Walk.start_mem_support _)⟩ ⟨_, hw' _ (Walk.start_mem_support w)⟩ := hadj
          refine ⟨.cons hadj' w', ?_⟩
          simp [hw'_eq]
      obtain ⟨cyc_s, hcyc_s⟩ := pullback cyc hmem_s
      have hcyc_s_isCycle : cyc_s.IsCycle := by
        have hmap_cyc : (cyc_s.map incHom).IsCycle := by rwa [hcyc_s]
        exact hmap_cyc.of_map
      exact hs'.2 cyc_s hcyc_s_isCycle

end Section1

section Section2

variable {α : Type*}

/-- Case `δ(G) ≥ 2` of WOWII Conjecture 84. -/
lemma minDegree_ge_two_case [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (hG : G.Connected) (hd : 2 ≤ G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  obtain ⟨u⟩ := ‹Nontrivial α›.to_nonempty
  obtain ⟨v, hv⟩ := exists_dist_ge_radius G hG u
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have htree : G.radius.toNat + 1 ≤ largestInducedTreeSize G := by
    have := shortest_walk_le_tree G hG p hp
    omega
  have hd_pos : (0 : ℝ) < (G.minDegree : ℝ) := by exact_mod_cast (show 0 < G.minDegree by omega)
  have hd_ge2 : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hd
  have htree_r : (G.radius.toNat : ℝ) + 1 ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast htree
  rw [div_le_iff₀ hd_pos]
  nlinarith

lemma walk_support_cons_tail {G : SimpleGraph α} {u v : α} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by
  cases w <;> rfl

/-- In a tree, `2 * rad(G) ≤ |V(G)|`. -/
lemma isTree_two_rad_le_card [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α)
    (htree : G.IsTree) : 2 * G.radius.toNat ≤ Fintype.card α := by
  have hG := (SimpleGraph.isTree_iff _).mp htree |>.1
  let pairs : Finset (α × α) := Finset.univ
  obtain ⟨⟨a, b⟩, _, hmax⟩ := Finset.exists_max_image pairs (fun p => G.dist p.1 p.2) Finset.univ_nonempty
  let d := G.dist a b
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have hp_card : d + 1 ≤ Fintype.card α := by
    have htree_le := shortest_walk_le_tree G hG p hp
    have hle_card : largestInducedTreeSize G ≤ Fintype.card α := by
      obtain ⟨s, hs, _⟩ := exists_max_induced_tree G
      rw [← hs]; exact Finset.card_le_univ s
    omega
  -- In a tree, every path `w : G.Walk u v` has `w.length = G.dist u v`.
  have hpath_eq_dist : ∀ {u v : α} (w : G.Walk u v), w.IsPath → w.length = G.dist u v := by
    intro u v w hw
    obtain ⟨w0, hw0⟩ := hG.exists_walk_length_eq_dist u v
    have hbp_path : w0.bypass.IsPath := w0.bypass_isPath
    have hbp_le : w0.bypass.length ≤ G.dist u v := le_trans w0.length_bypass_le_length (le_of_eq hw0)
    have hbp_ge : G.dist u v ≤ w0.bypass.length := G.dist_le w0.bypass
    have heq := ((SimpleGraph.isTree_iff_existsUnique_path.mp htree).2 u v).unique hw hbp_path
    rw [heq]; omega
  let m := p.getVert (d / 2)
  have hrad : G.radius.toNat ≤ (d + 1) / 2 := by
    rw [radius_toNat_le_iff G hG]
    refine ⟨m, fun x => ?_⟩
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x m
    have hex : ∃ k ≤ q.length, q.getVert k ∈ p.support := ⟨q.length, le_rfl, by
      rw [Walk.getVert_length]; exact Walk.getVert_mem_support p (d / 2)⟩
    let k := Nat.find hex
    have hk_spec : k ≤ q.length ∧ q.getVert k ∈ p.support := Nat.find_spec hex
    have hk_min : ∀ j < k, q.getVert j ∉ p.support := fun j hj hmem =>
      Nat.find_min hex hj ⟨by omega, hmem⟩
    obtain ⟨i, hi_le, hi_eq⟩ : ∃ i ≤ p.length, p.getVert i = q.getVert k := by
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hk_spec.2
      refine ⟨idx, by rw [Walk.length_support] at hidx_lt; omega, ?_⟩
      rw [Walk.getVert_eq_support_getElem p (by rw [Walk.length_support] at hidx_lt; omega)]
      exact hidx_eq
    let w_xy : G.Walk x (p.getVert i) := hi_eq ▸ walkTake q k hk_spec.1
    have hw_xy_len : w_xy.length = k := by
      have : ∀ {z : α} (h : z = q.getVert k), (h ▸ walkTake q k hk_spec.1 : G.Walk x z).length = k := by
        rintro _ rfl; exact walkTake_length q k hk_spec.1
      exact this hi_eq
    have hw_xy_getVert : ∀ j, j ≤ k → w_xy.getVert j = q.getVert j := by
      have : ∀ {z : α} (h : z = q.getVert k) (j : ℕ), j ≤ k →
          (h ▸ walkTake q k hk_spec.1 : G.Walk x z).getVert j = q.getVert j := by
        rintro _ rfl j hj; exact walkTake_getVert q k hk_spec.1 j hj
      exact this hi_eq
    have hw_xy_nodup : w_xy.support.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro r s hrs
      dsimp only at hrs
      have hlen_sup : w_xy.support.length = k + 1 := by rw [Walk.length_support, hw_xy_len]
      have hr_lt : r.1 < k + 1 := hlen_sup ▸ r.2
      have hs_lt : s.1 < k + 1 := hlen_sup ▸ s.2
      have hr : r.1 ≤ w_xy.length := by omega
      have hs : s.1 ≤ w_xy.length := by omega
      rw [← Walk.getVert_eq_support_getElem w_xy hr, ← Walk.getVert_eq_support_getElem w_xy hs,
          hw_xy_getVert r.1 (by omega), hw_xy_getVert s.1 (by omega)] at hrs
      have hdr := shortest_walk_dist_left G hG q hq (i := r.1) (by omega)
      have hds := shortest_walk_dist_left G hG q hq (i := s.1) (by omega)
      rw [hrs] at hdr
      exact Fin.ext (by omega)
    have hdisj_xy : ∀ z ∈ w_xy.support, z ∈ p.support → z = p.getVert i := by
      intro z hz hzp
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
      rw [Walk.length_support, hw_xy_len] at hidx_lt
      have hget : z = q.getVert idx := by
        rw [← hidx_eq, ← Walk.getVert_eq_support_getElem w_xy (by omega), hw_xy_getVert idx (by omega)]
      by_cases hlt : idx < k
      · exact absurd (hget ▸ hzp) (hk_min idx hlt)
      · have heq : idx = k := by omega
        rw [hget, heq, ← hi_eq]
    -- Path 1: `w_xy ++ (walkTake p i hi_le).reverse`
    let w_ya : G.Walk (p.getVert i) a := (walkTake p i hi_le).reverse
    have hw_ya_len : w_ya.length = i := by
      rw [Walk.length_reverse, walkTake_length]
    have hw_ya_sub : ∀ z ∈ w_ya.support, z ∈ p.support := by
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
      rw [Walk.length_support, walkTake_length] at hidx_lt
      rw [← hidx_eq, ← Walk.getVert_eq_support_getElem (walkTake p i hi_le) (by rw [walkTake_length]; omega),
          walkTake_getVert p i hi_le idx (by omega)]
      exact Walk.getVert_mem_support p idx
    have hw_ya_nodup : w_ya.support.Nodup := by
      rw [Walk.support_reverse, List.nodup_reverse, List.nodup_iff_injective_getElem]
      intro r s hrs
      dsimp only at hrs
      have hlen_sup : (walkTake p i hi_le).support.length = i + 1 := by rw [Walk.length_support, walkTake_length]
      have hr_lt : r.1 < i + 1 := hlen_sup ▸ r.2
      have hs_lt : s.1 < i + 1 := hlen_sup ▸ s.2
      rw [← Walk.getVert_eq_support_getElem (walkTake p i hi_le) (by rw [walkTake_length]; omega),
          ← Walk.getVert_eq_support_getElem (walkTake p i hi_le) (by rw [walkTake_length]; omega),
          walkTake_getVert p i hi_le r.1 (by omega), walkTake_getVert p i hi_le s.1 (by omega)] at hrs
      have hdr := shortest_walk_dist_left G hG p hp (i := r.1) (by omega)
      have hds := shortest_walk_dist_left G hG p hp (i := s.1) (by omega)
      rw [hrs] at hdr
      exact Fin.ext (by omega)
    have hpath1 : (w_xy.append w_ya).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hw_xy_nodup, hw_ya_nodup.sublist (List.tail_sublist _), ?_⟩
      intro z hz1 z' hz2 hzz
      subst hzz
      have hzeq := hdisj_xy z hz1 (hw_ya_sub z (List.mem_of_mem_tail hz2))
      have hhead : w_ya.support = p.getVert i :: w_ya.support.tail := walk_support_cons_tail w_ya
      rw [hhead, List.nodup_cons] at hw_ya_nodup
      exact hw_ya_nodup.1 (hzeq ▸ hz2)
    have hki_le : k + i ≤ d := by
      have h1 := hpath_eq_dist (w_xy.append w_ya) hpath1
      rw [Walk.length_append, hw_xy_len, hw_ya_len] at h1
      have h2 := hmax (x, a) (Finset.mem_univ (x, a))
      dsimp only at h2
      omega
    -- Path 2: `w_xy ++ walkDrop p i hi_le`
    let w_yb : G.Walk (p.getVert i) b := walkDrop p i hi_le
    have hw_yb_len : w_yb.length = p.length - i := walkDrop_length p i hi_le
    have hw_yb_sub : ∀ z ∈ w_yb.support, z ∈ p.support := by
      intro z hz
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
      rw [Walk.length_support] at hidx_lt
      rw [← hidx_eq, ← Walk.getVert_eq_support_getElem w_yb (by omega), walkDrop_getVert p i hi_le idx]
      exact Walk.getVert_mem_support p (i + idx)
    have hw_yb_nodup : w_yb.support.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro r s hrs
      dsimp only at hrs
      have hlen_sup : w_yb.support.length = p.length - i + 1 := by rw [Walk.length_support, hw_yb_len]
      have hr_lt : r.1 < p.length - i + 1 := hlen_sup ▸ r.2
      have hs_lt : s.1 < p.length - i + 1 := hlen_sup ▸ s.2
      rw [← Walk.getVert_eq_support_getElem w_yb (by omega),
          ← Walk.getVert_eq_support_getElem w_yb (by omega),
          walkDrop_getVert p i hi_le r.1, walkDrop_getVert p i hi_le s.1] at hrs
      have hdr := shortest_walk_dist_left G hG p hp (i := i + r.1) (by omega)
      have hds := shortest_walk_dist_left G hG p hp (i := i + s.1) (by omega)
      rw [hrs] at hdr
      exact Fin.ext (by omega)
    have hpath2 : (w_xy.append w_yb).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hw_xy_nodup, hw_yb_nodup.sublist (List.tail_sublist _), ?_⟩
      intro z hz1 z' hz2 hzz
      subst hzz
      have hzeq := hdisj_xy z hz1 (hw_yb_sub z (List.mem_of_mem_tail hz2))
      have hhead : w_yb.support = p.getVert i :: w_yb.support.tail := walk_support_cons_tail w_yb
      rw [hhead, List.nodup_cons] at hw_yb_nodup
      exact hw_yb_nodup.1 (hzeq ▸ hz2)
    have hkdi_le : k + (d - i) ≤ d := by
      have h1 := hpath_eq_dist (w_xy.append w_yb) hpath2
      rw [Walk.length_append, hw_xy_len, hw_yb_len, hp] at h1
      have h2 := hmax (x, b) (Finset.mem_univ (x, b))
      dsimp only at h2
      omega
    have hxy : G.dist x (p.getVert i) = k := by
      rw [hi_eq]; exact shortest_walk_dist_left G hG q hq hk_spec.1
    rw [SimpleGraph.dist_comm]
    have htri := dist_triangle_conn G hG x (p.getVert i) m
    by_cases hid : i ≤ d / 2
    · have hym : G.dist (p.getVert i) m = d / 2 - i :=
        shortest_walk_dist_between G hG p hp hid (by omega)
      omega
    · have hmy : G.dist m (p.getVert i) = i - d / 2 :=
        shortest_walk_dist_between G hG p hp (by omega) (by omega)
      rw [SimpleGraph.dist_comm] at hmy
      omega
  omega

/-- Fan Chung's Theorem (Erdős–Saks–Sós 1986, Theorem 2.2): `2 * rad(G) - 1 ≤ tree(G)`. -/
lemma chung_tree_bound :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α),
      Fintype.card α = n → G.Connected → 2 * G.radius.toNat - 1 ≤ largestInducedTreeSize G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ G hn hG
    set r := G.radius.toNat with hr_def
    by_cases hr : r ≤ 1
    · obtain ⟨v⟩ := ‹Nonempty α›
      have h1 : 1 ≤ largestInducedTreeSize G := by
        exact induced_path_le_tree G (by omega) (fun _ : Fin 1 => v)
          (fun i j _ => Subsingleton.elim i j)
          (fun i j => ⟨fun h => absurd h (G.loopless.irrefl v), fun h => by omega⟩)
      omega
    push Not at hr
    by_cases hsub : ∃ (S : Finset α), S.Nonempty ∧ S ≠ Finset.univ ∧
        (G.induce (S : Set α)).Connected ∧ r ≤ (G.induce (S : Set α)).radius.toNat
    · obtain ⟨S, hSne, hSprop, hSconn, hSrad⟩ := hsub
      have hScard_lt : Fintype.card (S : Set α) < n := by
        have hcoe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
        rw [hcoe, ← hn]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSprop)
      have : Nonempty (S : Set α) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hih := ih (Fintype.card (S : Set α)) hScard_lt (G.induce (S : Set α)) rfl hSconn
      have hmono := largestInducedTreeSize_induce_le G (S : Set α)
      omega
    push Not at hsub
    obtain ⟨x0⟩ := ‹Nonempty α›
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset α) (fun y => G.dist x0 y) Finset.univ_nonempty
    let S : Finset α := Finset.univ.erase v
    have hSprop : S ≠ Finset.univ := by
      intro heq
      have : v ∈ S := heq ▸ Finset.mem_univ v
      exact (Finset.mem_erase.mp this).1 rfl
    have hv_ne_x0 : v ≠ x0 := by
      intro heq
      subst heq
      obtain ⟨w, hw⟩ := exists_dist_ge_radius G hG v
      have hle := hv_max w (Finset.mem_univ w)
      have h0 : G.dist v v = 0 := SimpleGraph.dist_self
      omega
    have hx0_S : x0 ∈ S := Finset.mem_erase.mpr ⟨hv_ne_x0.symm, Finset.mem_univ x0⟩
    have hSne : S.Nonempty := ⟨x0, hx0_S⟩
    have hSconn : (G.induce (S : Set α)).Connected := by
      have hreach : ∀ y : (S : Set α), (G.induce (S : Set α)).Reachable ⟨x0, hx0_S⟩ y := by
        intro y
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x0 y.1
        have hp_avoids : ∀ z ∈ p.support, z ≠ v := by
          intro z hz hzv
          subst hzv
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
          have hidx_le : idx ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
          have hget : p.getVert idx = z := by
            rw [Walk.getVert_eq_support_getElem p hidx_le]; exact hidx_eq
          have hd_z : G.dist x0 z = idx := by rw [← hget]; exact shortest_walk_dist_left G hG p hp hidx_le
          have hle_max : G.dist x0 y.1 ≤ G.dist x0 z := hv_max y.1 (Finset.mem_univ y.1)
          have hidx_eq_len : idx = p.length := by omega
          have hy_eq : y.1 = z := by
            have := Walk.getVert_length p
            rw [← hidx_eq_len, hget] at this
            exact this.symm
          exact (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 hy_eq
        have lift : ∀ {a b : α} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ≠ v),
            (G.induce (S : Set α)).Reachable
              ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw a (Walk.start_mem_support w), Finset.mem_univ a⟩)⟩
              ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw b (Walk.end_mem_support w), Finset.mem_univ b⟩)⟩ := by
          intro a b w
          induction w with
          | nil => intro _; exact Reachable.refl _
          | cons hadj w ih =>
            intro hw
            have hw' : ∀ z ∈ w.support, z ≠ v := fun z hz => hw z (List.mem_cons_of_mem _ hz)
            have hstep : (G.induce (S : Set α)).Adj
                ⟨_, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw _ (Walk.start_mem_support _), Finset.mem_univ _⟩)⟩
                ⟨_, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw' _ (Walk.start_mem_support w), Finset.mem_univ _⟩)⟩ := hadj
            exact hstep.reachable.trans (ih hw')
        exact lift p hp_avoids
      have : Nonempty (S : Set α) := ⟨⟨x0, hx0_S⟩⟩
      exact Connected.mk (fun a b => (hreach a).symm.trans (hreach b))
    have : Nonempty (S : Set α) := ⟨⟨x0, hx0_S⟩⟩
    have hSrad_lt : (G.induce (S : Set α)).radius.toNat < r := hsub S hSne hSprop hSconn
    obtain ⟨v0_sub, hv0_dist⟩ := (radius_toNat_le_iff (G.induce (S : Set α)) hSconn (r - 1)).mp (by omega)
    let v0 : α := v0_sub.1
    have hv0_le : ∀ x : α, x ≠ v → G.dist v0 x ≤ r - 1 := by
      intro x hx
      have hxS : x ∈ (S : Set α) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      exact le_trans (induce_dist_ge G (S : Set α) v0_sub ⟨x, hxS⟩ (hSconn v0_sub ⟨x, hxS⟩)) (hv0_dist ⟨x, hxS⟩)
    have hv0_v_ge : r ≤ G.dist v0 v := by
      obtain ⟨y, hy⟩ := exists_dist_ge_radius G hG v0
      by_cases hyv : y = v
      · rwa [hyv] at hy
      · have := hv0_le y hyv; omega
    obtain ⟨q, hq_len⟩ := hG.exists_walk_length_eq_dist v0 v
    have hv0_v_le : G.dist v0 v ≤ r := by
      have hprev_ne : q.getVert (q.length - 1) ≠ v := by
        intro heq
        have hlast : q.getVert q.length = v := Walk.getVert_length q
        have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
        have hlen1 : q.length - 1 + 1 = q.length := by omega
        rw [hlen1, hlast, heq] at hadj
        exact G.loopless.irrefl v hadj
      have h1 := hv0_le (q.getVert (q.length - 1)) hprev_ne
      have h2 := shortest_walk_dist_left G hG q hq_len (i := q.length - 1) (by omega)
      omega
    have hv0_v : G.dist v0 v = r := by omega
    have hq_r : q.length = r := by omega
    set v2 := q.getVert 2 with hv2_def
    obtain ⟨w, hw_ge⟩ := exists_dist_ge_radius G hG v2
    rw [← hr_def] at hw_ge
    have hw_ne_v : w ≠ v := by
      intro heq; subst heq
      have := shortest_walk_dist_right G hG q hq_len (i := 2) (by omega)
      rw [← hv2_def] at this
      omega
    have hw_le : G.dist v0 w ≤ r - 1 := hv0_le w hw_ne_v
    have hv0_v2 : G.dist v0 v2 = 2 := shortest_walk_dist_left G hG q hq_len (i := 2) (by omega)
    have htri_w := dist_triangle_conn G hG v2 v0 w
    rw [SimpleGraph.dist_comm] at hv0_v2
    set k := G.dist v0 w with hk_def
    have hk_bounds : r - 2 ≤ k ∧ k ≤ r - 1 := by omega
    obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist v0 w
    have hp_k : p.length = k := by rw [hp_len]
    have hno_eq_ge2 : ∀ j i, 2 ≤ j → j ≤ r → i ≤ k → q.getVert j ≠ p.getVert i := by
      intro j i hj2 hjr hik heq
      have hdj := shortest_walk_dist_left G hG q hq_len (i := j) (by omega)
      have hdi := shortest_walk_dist_left G hG p hp_len (i := i) (by omega)
      have hij : j = i := by rw [heq] at hdj; omega
      have h2j := shortest_walk_dist_between G hG q hq_len hj2 (by omega)
      rw [← hv2_def] at h2j
      have hiw := shortest_walk_dist_right G hG p hp_len (i := i) (by omega)
      have htri := dist_triangle_conn G hG v2 (q.getVert j) w
      rw [heq] at htri h2j
      omega
    have hno_adj_ge2 : ∀ j i, 2 ≤ j → j ≤ r → i ≤ k → ¬ G.Adj (q.getVert j) (p.getVert i) := by
      intro j i hj2 hjr hik hadj
      have hdj := shortest_walk_dist_left G hG q hq_len (i := j) (by omega)
      have hdi := shortest_walk_dist_left G hG p hp_len (i := i) (by omega)
      have htri1 := dist_triangle_conn G hG v0 (p.getVert i) (q.getVert j)
      have hd1 := dist_eq_one_of_adj G hadj.symm
      have h2j := shortest_walk_dist_between G hG q hq_len hj2 (by omega)
      rw [← hv2_def] at h2j
      have hiw := shortest_walk_dist_right G hG p hp_len (i := i) (by omega)
      have htri2 := dist_triangle_conn G hG v2 (q.getVert j) (p.getVert i)
      have htri3 := dist_triangle_conn G hG v2 (p.getVert i) w
      have hd2 := dist_eq_one_of_adj G hadj
      omega
    have hno_eq_1 : ∀ i, i ≤ k → q.getVert 1 ≠ p.getVert i := by
      intro i hik heq
      have hd1 := shortest_walk_dist_left G hG q hq_len (i := 1) (by omega)
      have hdi := shortest_walk_dist_left G hG p hp_len (i := i) (by omega)
      have hi1 : i = 1 := by rw [heq] at hd1; omega
      have h21 : G.dist v2 (q.getVert 1) = 1 := by
        rw [SimpleGraph.dist_comm]
        rw [hv2_def]; exact shortest_walk_dist_between G hG q hq_len (i := 1) (j := 2) (by omega) (by omega)
      have hiw := shortest_walk_dist_right G hG p hp_len (i := i) (by omega)
      have htri := dist_triangle_conn G hG v2 (q.getVert 1) w
      rw [heq] at htri h21
      omega
    have hno_adj_1 : ∀ i, 1 ≤ i → i ≤ k → (k = r - 2 ∨ 2 ≤ i) → ¬ G.Adj (q.getVert 1) (p.getVert i) := by
      intro i hi1 hik hcond hadj
      have h21 : G.dist v2 (q.getVert 1) = 1 := by
        rw [SimpleGraph.dist_comm]
        rw [hv2_def]; exact shortest_walk_dist_between G hG q hq_len (i := 1) (j := 2) (by omega) (by omega)
      have hiw := shortest_walk_dist_right G hG p hp_len (i := i) (by omega)
      have htri1 := dist_triangle_conn G hG v2 (q.getVert 1) (p.getVert i)
      have htri2 := dist_triangle_conn G hG v2 (p.getVert i) w
      have hd1 := dist_eq_one_of_adj G hadj
      rcases hcond with hk_eq | hi2 <;> omega
    by_cases hcase : k = r - 1 ∧ G.Adj (q.getVert 1) (p.getVert 1)
    · let f : Fin (2 * r - 1) → α := fun t =>
        if h : t.1 < r then q.getVert (r - t.1) else p.getVert (t.1 - r + 1)
      apply induced_path_le_tree G (by omega) f
      · intro a b hab
        simp only [f] at hab
        split_ifs at hab with ha hb hb
        · have hda := shortest_walk_dist_left G hG q hq_len (i := r - a.1) (by omega)
          have hdb := shortest_walk_dist_left G hG q hq_len (i := r - b.1) (by omega)
          rw [hab] at hda; exact Fin.ext (by omega)
        · exfalso
          by_cases h1 : r - a.1 = 1
          · rw [h1] at hab; exact hno_eq_1 (b.1 - r + 1) (by omega) hab
          · exact hno_eq_ge2 (r - a.1) (b.1 - r + 1) (by omega) (by omega) (by omega) hab
        · exfalso
          by_cases h1 : r - b.1 = 1
          · rw [h1] at hab; exact hno_eq_1 (a.1 - r + 1) (by omega) hab.symm
          · exact hno_eq_ge2 (r - b.1) (a.1 - r + 1) (by omega) (by omega) (by omega) hab.symm
        · have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r + 1) (by omega)
          have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r + 1) (by omega)
          rw [hab] at hda; exact Fin.ext (by omega)
      · intro a b
        simp only [f]
        split_ifs with ha hb hb
        · constructor
          · intro hadj
            have hda := shortest_walk_dist_left G hG q hq_len (i := r - a.1) (by omega)
            have hdb := shortest_walk_dist_left G hG q hq_len (i := r - b.1) (by omega)
            have h1 := dist_triangle_conn G hG v0 (q.getVert (r - a.1)) (q.getVert (r - b.1))
            have h2 := dist_triangle_conn G hG v0 (q.getVert (r - b.1)) (q.getVert (r - a.1))
            have hd := dist_eq_one_of_adj G hadj
            have hds := dist_eq_one_of_adj G hadj.symm
            have hne : r - a.1 ≠ r - b.1 := by
              intro h; exact G.loopless.irrefl _ (by rw [h] at hadj; exact hadj)
            omega
          · rintro (h | h)
            · have heq : r - a.1 = (r - b.1) + 1 := by omega
              rw [heq]; exact (q.adj_getVert_succ (by omega)).symm
            · have heq : r - b.1 = (r - a.1) + 1 := by omega
              rw [heq]; exact q.adj_getVert_succ (by omega)
        · constructor
          · intro hadj
            by_cases h1 : r - a.1 = 1
            · rw [h1] at hadj
              by_cases hb1 : b.1 - r + 1 = 1
              · omega
              · exact absurd hadj (hno_adj_1 (b.1 - r + 1) (by omega) (by omega) (Or.inr (by omega)))
            · exact absurd hadj (hno_adj_ge2 (r - a.1) (b.1 - r + 1) (by omega) (by omega) (by omega))
          · rintro (h | h)
            · have ha1 : r - a.1 = 1 := by omega
              have hb1 : b.1 - r + 1 = 1 := by omega
              rw [ha1, hb1]; exact hcase.2
            · omega
        · constructor
          · intro hadj
            by_cases h1 : r - b.1 = 1
            · rw [h1] at hadj
              by_cases ha1 : a.1 - r + 1 = 1
              · omega
              · exact absurd hadj.symm (hno_adj_1 (a.1 - r + 1) (by omega) (by omega) (Or.inr (by omega)))
            · exact absurd hadj.symm (hno_adj_ge2 (r - b.1) (a.1 - r + 1) (by omega) (by omega) (by omega))
          · rintro (h | h)
            · omega
            · have hb1 : r - b.1 = 1 := by omega
              have ha1 : a.1 - r + 1 = 1 := by omega
              rw [ha1, hb1]; exact hcase.2.symm
        · constructor
          · intro hadj
            have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r + 1) (by omega)
            have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r + 1) (by omega)
            have h1 := dist_triangle_conn G hG v0 (p.getVert (a.1 - r + 1)) (p.getVert (b.1 - r + 1))
            have h2 := dist_triangle_conn G hG v0 (p.getVert (b.1 - r + 1)) (p.getVert (a.1 - r + 1))
            have hd := dist_eq_one_of_adj G hadj
            have hds := dist_eq_one_of_adj G hadj.symm
            have hne : a.1 - r + 1 ≠ b.1 - r + 1 := by
              intro h; exact G.loopless.irrefl _ (by rw [h] at hadj; exact hadj)
            omega
          · rintro (h | h)
            · have heq : b.1 - r + 1 = (a.1 - r + 1) + 1 := by omega
              rw [heq]; exact p.adj_getVert_succ (by omega)
            · have heq : a.1 - r + 1 = (b.1 - r + 1) + 1 := by omega
              rw [heq]; exact (p.adj_getVert_succ (by omega)).symm
    · have hno_adj_1_all : ∀ i, 1 ≤ i → i ≤ k → ¬ G.Adj (q.getVert 1) (p.getVert i) := by
        intro i hi1 hik hadj
        by_cases hi2 : 2 ≤ i
        · exact hno_adj_1 i hi1 hik (Or.inr hi2) hadj
        · have hi_eq : i = 1 := by omega
          rw [hi_eq] at hadj
          by_cases hk1 : k = r - 1
          · exact hcase ⟨hk1, hadj⟩
          · exact hno_adj_1 1 (by omega) (by omega) (Or.inl (by omega)) hadj
      have hlen_ge : 2 * r - 1 ≤ r + k + 1 := by omega
      apply le_trans hlen_ge
      let f : Fin (r + k + 1) → α := fun t =>
        if h : t.1 ≤ r then q.getVert (r - t.1) else p.getVert (t.1 - r)
      apply induced_path_le_tree G (by omega) f
      · intro a b hab
        simp only [f] at hab
        split_ifs at hab with ha hb hb
        · have hda := shortest_walk_dist_left G hG q hq_len (i := r - a.1) (by omega)
          have hdb := shortest_walk_dist_left G hG q hq_len (i := r - b.1) (by omega)
          rw [hab] at hda; exact Fin.ext (by omega)
        · exfalso
          by_cases h0 : r - a.1 = 0
          · have hda := shortest_walk_dist_left G hG q hq_len (i := 0) (by omega)
            have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r) (by omega)
            rw [h0] at hab; rw [hab] at hda; omega
          · by_cases h1 : r - a.1 = 1
            · rw [h1] at hab; exact hno_eq_1 (b.1 - r) (by omega) hab
            · exact hno_eq_ge2 (r - a.1) (b.1 - r) (by omega) (by omega) (by omega) hab
        · exfalso
          by_cases h0 : r - b.1 = 0
          · have hdb := shortest_walk_dist_left G hG q hq_len (i := 0) (by omega)
            have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r) (by omega)
            rw [h0] at hab; rw [← hab] at hdb; omega
          · by_cases h1 : r - b.1 = 1
            · rw [h1] at hab; exact hno_eq_1 (a.1 - r) (by omega) hab.symm
            · exact hno_eq_ge2 (r - b.1) (a.1 - r) (by omega) (by omega) (by omega) hab.symm
        · have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r) (by omega)
          have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r) (by omega)
          rw [hab] at hda; exact Fin.ext (by omega)
      · intro a b
        simp only [f]
        split_ifs with ha hb hb
        · constructor
          · intro hadj
            have hda := shortest_walk_dist_left G hG q hq_len (i := r - a.1) (by omega)
            have hdb := shortest_walk_dist_left G hG q hq_len (i := r - b.1) (by omega)
            have h1 := dist_triangle_conn G hG v0 (q.getVert (r - a.1)) (q.getVert (r - b.1))
            have h2 := dist_triangle_conn G hG v0 (q.getVert (r - b.1)) (q.getVert (r - a.1))
            have hd := dist_eq_one_of_adj G hadj
            have hds := dist_eq_one_of_adj G hadj.symm
            have hne : r - a.1 ≠ r - b.1 := by
              intro h; exact G.loopless.irrefl _ (by rw [h] at hadj; exact hadj)
            omega
          · rintro (h | h)
            · have heq : r - a.1 = (r - b.1) + 1 := by omega
              rw [heq]; exact (q.adj_getVert_succ (by omega)).symm
            · have heq : r - b.1 = (r - a.1) + 1 := by omega
              rw [heq]; exact q.adj_getVert_succ (by omega)
        · constructor
          · intro hadj
            by_cases h0 : r - a.1 = 0
            · have hq0 : q.getVert (r - a.1) = v0 := by rw [h0, Walk.getVert_zero]
              rw [hq0] at hadj
              have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r) (by omega)
              have hd := dist_eq_one_of_adj G hadj
              omega
            · by_cases h1 : r - a.1 = 1
              · rw [h1] at hadj
                exact absurd hadj (hno_adj_1_all (b.1 - r) (by omega) (by omega))
              · exact absurd hadj (hno_adj_ge2 (r - a.1) (b.1 - r) (by omega) (by omega) (by omega))
          · rintro (h | h)
            · have ha0 : r - a.1 = 0 := by omega
              have hb1 : b.1 - r = 1 := by omega
              rw [ha0, hb1, Walk.getVert_zero]
              have hstep := p.adj_getVert_succ (i := 0) (by omega)
              rwa [Walk.getVert_zero] at hstep
            · omega
        · constructor
          · intro hadj
            by_cases h0 : r - b.1 = 0
            · have hq0 : q.getVert (r - b.1) = v0 := by rw [h0, Walk.getVert_zero]
              rw [hq0] at hadj
              have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r) (by omega)
              have hd := dist_eq_one_of_adj G hadj.symm
              omega
            · by_cases h1 : r - b.1 = 1
              · rw [h1] at hadj
                exact absurd hadj.symm (hno_adj_1_all (a.1 - r) (by omega) (by omega))
              · exact absurd hadj.symm (hno_adj_ge2 (r - b.1) (a.1 - r) (by omega) (by omega) (by omega))
          · rintro (h | h)
            · omega
            · have hb0 : r - b.1 = 0 := by omega
              have ha1 : a.1 - r = 1 := by omega
              rw [hb0, ha1, Walk.getVert_zero]
              have hstep := p.adj_getVert_succ (i := 0) (by omega)
              rw [Walk.getVert_zero] at hstep
              exact hstep.symm
        · constructor
          · intro hadj
            have hda := shortest_walk_dist_left G hG p hp_len (i := a.1 - r) (by omega)
            have hdb := shortest_walk_dist_left G hG p hp_len (i := b.1 - r) (by omega)
            have h1 := dist_triangle_conn G hG v0 (p.getVert (a.1 - r)) (p.getVert (b.1 - r))
            have h2 := dist_triangle_conn G hG v0 (p.getVert (b.1 - r)) (p.getVert (a.1 - r))
            have hd := dist_eq_one_of_adj G hadj
            have hds := dist_eq_one_of_adj G hadj.symm
            have hne : a.1 - r ≠ b.1 - r := by
              intro h; exact G.loopless.irrefl _ (by rw [h] at hadj; exact hadj)
            omega
          · rintro (h | h)
            · have heq : b.1 - r = (a.1 - r) + 1 := by omega
              rw [heq]; exact p.adj_getVert_succ (by omega)
            · have heq : a.1 - r = (b.1 - r) + 1 := by omega
              rw [heq]; exact (p.adj_getVert_succ (by omega)).symm

end Section2

section Section3

variable {α : Type*}

/-- A cut separation of `G` at `c` into disjoint sets `A` and `B` with no edges between `A` and `B`. -/
structure CutSep (G : SimpleGraph α) (c : α) (A B : Set α) : Prop where
  c_not_A : c ∉ A
  c_not_B : c ∉ B
  disj : Disjoint A B
  cover : ∀ x : α, x = c ∨ x ∈ A ∨ x ∈ B
  no_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

lemma CutSep.symm {G : SimpleGraph α} {c : α} {A B : Set α} (h : CutSep G c A B) :
    CutSep G c B A where
  c_not_A := h.c_not_B
  c_not_B := h.c_not_A
  disj := h.disj.symm
  cover x := by rcases h.cover x with rfl | ha | hb; exact Or.inl rfl; exact Or.inr (Or.inr ha); exact Or.inr (Or.inl hb)
  no_adj b hb a ha hadj := h.no_adj a ha b hb hadj.symm

lemma CutSep.mem_support_of_cross {G : SimpleGraph α} {c : α} {A B : Set α} (h : CutSep G c A B)
    {x y : α} (w : G.Walk x y) (hx : x = c ∨ x ∈ A) (hy : y = c ∨ y ∈ B) :
    c ∈ w.support := by
  induction w with
  | nil =>
    rcases hx with rfl | hxa
    · exact Walk.start_mem_support _
    · rcases hy with rfl | hyb
      · exact Walk.start_mem_support _
      · exact absurd hyb (Set.disjoint_left.mp h.disj hxa)
  | @cons u v z hadj w ih =>
    rcases hx with rfl | hua
    · exact Walk.start_mem_support _
    · rcases h.cover v with rfl | hva | hvb
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support w)
      · exact List.mem_cons_of_mem _ (ih (Or.inr hva) hy)
      · exact absurd hadj (h.no_adj u hua v hvb)

lemma CutSep.dist_across {G : SimpleGraph α} (hG : G.Connected) {c : α} {A B : Set α}
    (h : CutSep G c A B) {x y : α} (hx : x = c ∨ x ∈ A) (hy : y = c ∨ y ∈ B) :
    G.dist x y = G.dist x c + G.dist c y := by
  have hle := dist_triangle_conn G hG x c y
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  have hc : c ∈ p.support := h.mem_support_of_cross p hx hy
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hc
  have hidx_le : idx ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
  have hget : p.getVert idx = c := by rw [Walk.getVert_eq_support_getElem p hidx_le]; exact hidx_eq
  have h1 : G.dist x c = idx := by rw [← hget]; exact shortest_walk_dist_left G hG p hp hidx_le
  have h2 : G.dist c y = p.length - idx := by rw [← hget]; exact shortest_walk_dist_right G hG p hp hidx_le
  omega

/-- Any shortest walk between two vertices in `A ∪ {c}` stays inside `A ∪ {c}`. -/
lemma CutSep.shortest_walk_stays_left {G : SimpleGraph α} (hG : G.Connected) {c : α} {A B : Set α}
    (h : CutSep G c A B) {x y : α} (hx : x ∈ insert c A) (hy : y ∈ insert c A)
    (p : G.Walk x y) (hp : p.length = G.dist x y) :
    ∀ z ∈ p.support, z ∈ insert c A := by
  intro z hz
  by_contra hznot
  have hzb : z ∈ B := by
    rcases h.cover z with hzc | hza | hzb
    · exact absurd (hzc ▸ Set.mem_insert c A) hznot
    · exact absurd (Set.mem_insert_of_mem c hza) hznot
    · exact hzb
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
  have hidx_le : idx ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
  have hget : p.getVert idx = z := by rw [Walk.getVert_eq_support_getElem p hidx_le]; exact hidx_eq
  have hdxz : G.dist x z = idx := by rw [← hget]; exact shortest_walk_dist_left G hG p hp hidx_le
  have hdzy : G.dist z y = p.length - idx := by rw [← hget]; exact shortest_walk_dist_right G hG p hp hidx_le
  have hxz_eq : G.dist x z = G.dist x c + G.dist c z :=
    h.dist_across hG (by simpa using hx) (Or.inr hzb)
  have hzy_eq : G.dist z y = G.dist z c + G.dist c y :=
    h.symm.dist_across hG (Or.inr hzb) (by simpa using hy)
  have hcz_pos : 0 < G.dist c z := by
    have hne : c ≠ z := fun heq => h.c_not_B (heq ▸ hzb)
    have : G.dist c z ≠ 0 := fun h0 => hne ((dist_eq_zero_iff_conn G hG c z).mp h0)
    omega
  have hzc_comm : G.dist z c = G.dist c z := SimpleGraph.dist_comm
  rw [hzc_comm] at hzy_eq
  have htri := dist_triangle_conn G hG x c y
  omega

lemma lift_walk_to_induce {G : SimpleGraph α} {S : Set α} {a b : α} (w : G.Walk a b)
    (hw : ∀ z ∈ w.support, z ∈ S) :
    ∃ w' : (G.induce S).Walk ⟨a, hw a (Walk.start_mem_support w)⟩ ⟨b, hw b (Walk.end_mem_support w)⟩,
      w'.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | cons hadj w ih =>
    have hw' : ∀ z ∈ w.support, z ∈ S := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    obtain ⟨w', hw'_len⟩ := ih hw'
    have hadj' : (G.induce S).Adj
        ⟨_, hw _ (Walk.start_mem_support _)⟩ ⟨_, hw' _ (Walk.start_mem_support w)⟩ := hadj
    exact ⟨.cons hadj' w', by simp [hw'_len]⟩

lemma CutSep.induce_left_connected {G : SimpleGraph α} (hG : G.Connected) {c : α} {A B : Set α}
    (h : CutSep G c A B) : (G.induce (insert c A)).Connected := by
  have : Nonempty (insert c A : Set α) := ⟨⟨c, Set.mem_insert c A⟩⟩
  refine Connected.mk (fun x y => ?_)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x.1 y.1
  have hstay := h.shortest_walk_stays_left hG x.2 y.2 p hp
  obtain ⟨w', _⟩ := lift_walk_to_induce p hstay
  exact ⟨w'⟩

lemma CutSep.induce_left_dist {G : SimpleGraph α} (hG : G.Connected) {c : α} {A B : Set α}
    (h : CutSep G c A B) (x y : (insert c A : Set α)) :
    (G.induce (insert c A)).dist x y = G.dist x.1 y.1 := by
  have hconn := h.induce_left_connected hG
  have hge := induce_dist_ge G (insert c A) x y (hconn x y)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x.1 y.1
  have hstay := h.shortest_walk_stays_left hG x.2 y.2 p hp
  obtain ⟨w', hw'_len⟩ := lift_walk_to_induce p hstay
  have hle : (G.induce (insert c A)).dist x y ≤ w'.length := by
    simpa only [Subtype.eta] using (G.induce (insert c A)).dist_le w'
  omega

/-- Gluing shortest paths from `c` into `A` and into `B` produces an induced path of size `d_A + d_B + 1`. -/
lemma CutSep.glued_paths_le_tree [Fintype α] [DecidableEq α] {G : SimpleGraph α} (hG : G.Connected)
    {c : α} {A B : Set α} (h : CutSep G c A B) {u w : α} (hu : u ∈ A) (hw : w ∈ B) :
    G.dist c u + G.dist c w + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c u
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist c w
  have hp_stay := h.shortest_walk_stays_left hG (Set.mem_insert c A) (Set.mem_insert_of_mem c hu) p hp
  have hq_stay := h.symm.shortest_walk_stays_left hG (Set.mem_insert c B) (Set.mem_insert_of_mem c hw) q hq
  set a := G.dist c u with ha_def
  set b := G.dist c w with hb_def
  have hp_in_A : ∀ i, 1 ≤ i → i ≤ a → p.getVert i ∈ A := by
    intro i hi1 hia
    have hmem := hp_stay (p.getVert i) (Walk.getVert_mem_support p i)
    rcases Set.mem_insert_iff.mp hmem with heq | hA
    · have hd := shortest_walk_dist_left G hG p hp (i := i) (by omega)
      rw [heq, SimpleGraph.dist_self] at hd; omega
    · exact hA
  have hq_in_B : ∀ j, 1 ≤ j → j ≤ b → q.getVert j ∈ B := by
    intro j hj1 hjb
    have hmem := hq_stay (q.getVert j) (Walk.getVert_mem_support q j)
    rcases Set.mem_insert_iff.mp hmem with heq | hB
    · have hd := shortest_walk_dist_left G hG q hq (i := j) (by omega)
      rw [heq, SimpleGraph.dist_self] at hd; omega
    · exact hB
  let f : Fin (a + b + 1) → α := fun t =>
    if ht : t.1 ≤ a then p.getVert (a - t.1) else q.getVert (t.1 - a)
  apply induced_path_le_tree G (by omega) f
  · intro x y hxy
    simp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · have hdx := shortest_walk_dist_left G hG p hp (i := a - x.1) (by omega)
      have hdy := shortest_walk_dist_left G hG p hp (i := a - y.1) (by omega)
      rw [hxy] at hdx; exact Fin.ext (by omega)
    · exfalso
      by_cases hx0 : a - x.1 = 0
      · have hdx := shortest_walk_dist_left G hG p hp (i := 0) (by omega)
        have hdy := shortest_walk_dist_left G hG q hq (i := y.1 - a) (by omega)
        rw [hx0] at hxy; rw [hxy] at hdx; omega
      · exact Set.disjoint_left.mp h.disj (hp_in_A (a - x.1) (by omega) (by omega))
          (hxy ▸ hq_in_B (y.1 - a) (by omega) (by omega))
    · exfalso
      by_cases hy0 : a - y.1 = 0
      · have hdy := shortest_walk_dist_left G hG p hp (i := 0) (by omega)
        have hdx := shortest_walk_dist_left G hG q hq (i := x.1 - a) (by omega)
        rw [hy0] at hxy; rw [← hxy] at hdy; omega
      · exact Set.disjoint_left.mp h.disj (hp_in_A (a - y.1) (by omega) (by omega))
          (hxy.symm ▸ hq_in_B (x.1 - a) (by omega) (by omega))
    · have hdx := shortest_walk_dist_left G hG q hq (i := x.1 - a) (by omega)
      have hdy := shortest_walk_dist_left G hG q hq (i := y.1 - a) (by omega)
      rw [hxy] at hdx; exact Fin.ext (by omega)
  · intro x y
    simp only [f]
    split_ifs with hx hy hy
    · constructor
      · intro hadj
        have hdx := shortest_walk_dist_left G hG p hp (i := a - x.1) (by omega)
        have hdy := shortest_walk_dist_left G hG p hp (i := a - y.1) (by omega)
        have h1 := dist_triangle_conn G hG c (p.getVert (a - x.1)) (p.getVert (a - y.1))
        have h2 := dist_triangle_conn G hG c (p.getVert (a - y.1)) (p.getVert (a - x.1))
        have hd := dist_eq_one_of_adj G hadj
        have hds := dist_eq_one_of_adj G hadj.symm
        have hne : a - x.1 ≠ a - y.1 := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
        omega
      · rintro (heq | heq)
        · have : a - x.1 = (a - y.1) + 1 := by omega
          rw [this]; exact (p.adj_getVert_succ (by omega)).symm
        · have : a - y.1 = (a - x.1) + 1 := by omega
          rw [this]; exact p.adj_getVert_succ (by omega)
    · constructor
      · intro hadj
        by_cases hx0 : a - x.1 = 0
        · rw [hx0, Walk.getVert_zero] at hadj
          have hdy := shortest_walk_dist_left G hG q hq (i := y.1 - a) (by omega)
          have hd := dist_eq_one_of_adj G hadj
          omega
        · exact absurd hadj (h.no_adj _ (hp_in_A (a - x.1) (by omega) (by omega))
            _ (hq_in_B (y.1 - a) (by omega) (by omega)))
      · rintro (heq | heq)
        · have hx0 : a - x.1 = 0 := by omega
          have hy1 : y.1 - a = 1 := by omega
          rw [hx0, hy1, Walk.getVert_zero]
          have hstep := q.adj_getVert_succ (i := 0) (by omega)
          rwa [Walk.getVert_zero] at hstep
        · omega
    · constructor
      · intro hadj
        by_cases hy0 : a - y.1 = 0
        · rw [hy0, Walk.getVert_zero] at hadj
          have hdx := shortest_walk_dist_left G hG q hq (i := x.1 - a) (by omega)
          have hd := dist_eq_one_of_adj G hadj.symm
          omega
        · exact absurd hadj.symm (h.no_adj _ (hp_in_A (a - y.1) (by omega) (by omega))
            _ (hq_in_B (x.1 - a) (by omega) (by omega)))
      · rintro (heq | heq)
        · omega
        · have hy0 : a - y.1 = 0 := by omega
          have hx1 : x.1 - a = 1 := by omega
          rw [hy0, hx1, Walk.getVert_zero]
          have hstep := q.adj_getVert_succ (i := 0) (by omega)
          rw [Walk.getVert_zero] at hstep
          exact hstep.symm
    · constructor
      · intro hadj
        have hdx := shortest_walk_dist_left G hG q hq (i := x.1 - a) (by omega)
        have hdy := shortest_walk_dist_left G hG q hq (i := y.1 - a) (by omega)
        have h1 := dist_triangle_conn G hG c (q.getVert (x.1 - a)) (q.getVert (y.1 - a))
        have h2 := dist_triangle_conn G hG c (q.getVert (y.1 - a)) (q.getVert (x.1 - a))
        have hd := dist_eq_one_of_adj G hadj
        have hds := dist_eq_one_of_adj G hadj.symm
        have hne : x.1 - a ≠ y.1 - a := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
        omega
      · rintro (heq | heq)
        · have : y.1 - a = (x.1 - a) + 1 := by omega
          rw [this]; exact q.adj_getVert_succ (by omega)
        · have : x.1 - a = (y.1 - a) + 1 := by omega
          rw [this]; exact (q.adj_getVert_succ (by omega)).symm

/-- `c` is a cut vertex of `G` if `G - c` is not connected. -/
def IsCutVertex (G : SimpleGraph α) (c : α) : Prop :=
  ¬ (G.induce ({c}ᶜ : Set α)).Connected

/-- Deleting a vertex `v` whose neighbors all lie in a connected set, or deleting a leaf:
if `v` has a unique neighbor `c`, then `G - v` is connected and distances in `G - v` equal distances in `G`. -/
lemma delete_leaf_connected {G : SimpleGraph α} (hG : G.Connected) {v c : α} (hvc : v ≠ c)
    (hleaf : ∀ x : α, G.Adj v x → x = c) :
    (G.induce ({v}ᶜ : Set α)).Connected ∧
    ∀ x y : ({v}ᶜ : Set α), (G.induce ({v}ᶜ : Set α)).dist x y = G.dist x.1 y.1 := by
  have hsep : CutSep G c ({v}ᶜ \ {c}) {v} :=
    { c_not_A := fun h => h.2 rfl
      c_not_B := fun h => hvc h.symm
      disj := Set.disjoint_left.mpr (fun x hx hxv => hx.1 hxv)
      cover := fun x => by
        by_cases hxc : x = c
        · exact Or.inl hxc
        · by_cases hxv : x = v
          · exact Or.inr (Or.inr hxv)
          · exact Or.inr (Or.inl ⟨hxv, hxc⟩)
      no_adj := fun a ha b hb hadj => by
        have hbv : b = v := hb
        subst hbv
        exact ha.2 (hleaf a hadj.symm) }
  have hset : insert c ({v}ᶜ \ {c} : Set α) = {v}ᶜ := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hxv, _⟩)
      · exact hvc.symm
      · exact hxv
    · intro hxv
      by_cases hxc : x = c
      · exact Or.inl hxc
      · exact Or.inr ⟨hxv, hxc⟩
  have hconn := hsep.induce_left_connected hG
  have hdist := hsep.induce_left_dist hG
  rw [hset] at hconn hdist
  exact ⟨hconn, hdist⟩

/-- Attaching a pendant path of `ℓ` vertices to an induced tree preserves `IsTree`. -/
lemma attach_pendant_path_isTree [DecidableEq α] (G : SimpleGraph α) {s : Finset α} {c : α}
    (hs : (G.induce (s : Set α)).IsTree) (hc : c ∈ s) {ℓ : ℕ} (f : Fin (ℓ + 1) → α)
    (hf0 : f ⟨0, Nat.succ_pos ℓ⟩ = c)
    (hf_disj : ∀ i : Fin (ℓ + 1), 0 < i.1 → f i ∉ s)
    (hf_inj : Function.Injective f)
    (hf_adj_step : ∀ i : Fin ℓ, G.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩))
    (hf_only : ∀ i : Fin (ℓ + 1), 0 < i.1 → ∀ x ∈ s, G.Adj (f i) x → i.1 = 1 ∧ x = c)
    (hf_no_chord : ∀ i j : Fin (ℓ + 1), i.1 + 1 < j.1 → ¬ G.Adj (f i) (f j)) :
    let P : Finset α := Finset.univ.image f
    (G.induce ((s ∪ P : Finset α) : Set α)).IsTree ∧ (s ∪ P).card = s.card + ℓ := by
  -- Induction on `k ≤ ℓ` attaching `f 1, f 2, ..., f k` one by one!
  have aux : ∀ k (hk : k ≤ ℓ),
      let Pk : Finset α := (Finset.range (k + 1)).attach.image (fun j => f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)
      (G.induce ((s ∪ Pk : Finset α) : Set α)).IsTree ∧ (s ∪ Pk).card = s.card + k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hP0 : (Finset.range 1).attach.image (fun j => f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) = {c} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have : j = 0 := by omega
          subst this; exact hf0
        · rintro rfl
          exact ⟨0, by omega, hf0⟩
      have hunion : s ∪ {c} = s := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hc)
      dsimp only
      rw [hP0, hunion]
      exact ⟨hs, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨htree_k, hcard_k⟩ := ih (by omega)
      set Pk : Finset α := (Finset.range (k + 1)).attach.image
        (fun j => f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)
      set Pk1 : Finset α := (Finset.range (k + 2)).attach.image
        (fun j => f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩)
      let v : α := f ⟨k + 1, by omega⟩
      let prev : α := f ⟨k, by omega⟩
      have hPk1_eq : s ∪ Pk1 = insert v (s ∪ Pk) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Pk1, Pk, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, v]
        constructor
        · rintro (hxs | ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl hxs)
          · by_cases hjk : j = k + 1
            · subst hjk; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
        · rintro (rfl | hxs | ⟨j, hj, rfl⟩)
          · exact Or.inr ⟨k + 1, by omega, rfl⟩
          · exact Or.inl hxs
          · exact Or.inr ⟨j, by omega, rfl⟩
      have hv_not_mem : v ∉ s ∪ Pk := by
        rw [Finset.mem_union]
        rintro (hvs | hvPk)
        · exact hf_disj ⟨k + 1, by omega⟩ (Nat.succ_pos k) hvs
        · simp only [Pk, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range] at hvPk
          obtain ⟨j, hj, hjeq⟩ := hvPk
          have := hf_inj hjeq
          have : j = k + 1 := congrArg Fin.val this
          omega
      have hprev_mem : prev ∈ s ∪ Pk := by
        apply Finset.mem_union_right
        simp only [Pk, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_range]
        exact ⟨k, by omega, rfl⟩
      have hadj_vp : G.Adj v prev := (hf_adj_step ⟨k, by omega⟩).symm
      have huniq : ∀ x ∈ s ∪ Pk, G.Adj v x → x = prev := by
        intro x hx hadj
        rcases Finset.mem_union.mp hx with hxs | hxPk
        · obtain ⟨hk1, hxc⟩ := hf_only ⟨k + 1, by omega⟩ (Nat.succ_pos k) x hxs hadj
          dsimp only at hk1
          have hk0 : k = 0 := by omega
          subst hk0
          exact hxc.trans hf0.symm
        · simp only [Pk, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range] at hxPk
          obtain ⟨j, hj, rfl⟩ := hxPk
          by_cases hjk : j = k
          · subst hjk; rfl
          · exact absurd hadj.symm (hf_no_chord ⟨j, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp; omega))
      dsimp only
      rw [hPk1_eq]
      refine ⟨attach_leaf_isTree G htree_k hprev_mem hadj_vp huniq, ?_⟩
      rw [Finset.card_insert_of_notMem hv_not_mem, hcard_k]
      omega
  obtain ⟨htree, hcard⟩ := aux ℓ le_rfl
  have hP_eq : Finset.univ.image f =
      (Finset.range (ℓ + 1)).attach.image (fun j => f ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  dsimp only
  rw [hP_eq]
  exact ⟨htree, hcard⟩

/-- Gebendorfer's Cut-Vertex Theorem (2026): Every connected finite graph with a cut vertex
satisfies `2 * rad(G) ≤ tree(G)`. -/
lemma cut_vertex_tree_ge_two_rad :
    ∀ n : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α),
      Fintype.card α = n → G.Connected → (∃ c : α, IsCutVertex G c) →
      2 * G.radius.toNat ≤ largestInducedTreeSize G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ G hn hG hcut
    classical
    set r := G.radius.toNat with hr_def
    by_contra hlt
    push Not at hlt
    -- Base cases `r = 0` and `r = 1`
    have hr2 : 2 ≤ r := by
      by_contra hr_lt
      push Not at hr_lt
      interval_cases r
      · omega
      · -- `r = 1`, need `2 ≤ largestInducedTreeSize G` (any edge gives a tree of size 2!)
        obtain ⟨c, hc⟩ := hcut
        -- Since `r = 1`, `∃ v, 1 ≤ G.dist c v`, so `c` has a neighbor `w`
        obtain ⟨v, hv⟩ := exists_dist_ge_radius G hG c
        rw [← hr_def] at hv
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c v
        have hlen : 1 ≤ p.length := by omega
        have h2 := shortest_walk_le_tree G hG p hp
        omega
    -- Step 1: `G` cannot be a tree
    have hnot_tree : ¬ G.IsTree := by
      intro htree
      have h1 := isTree_two_rad_le_card G htree
      have h2 : Fintype.card α ≤ largestInducedTreeSize G := by
        have huniv : (G.induce ((Finset.univ : Finset α) : Set α)).IsTree := by
          let iso : G ≃g G.induce ((Finset.univ : Finset α) : Set α) :=
            { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => Subtype.ext rfl
              map_rel_iff' := Iff.rfl }
          rw [SimpleGraph.isTree_iff] at htree ⊢
          exact ⟨iso.connected_iff.mp htree.1, iso.isAcyclic_iff.mp htree.2⟩
        have := card_le_largestInducedTreeSize G huniv
        simpa using this
      omega
    -- Step 2: Minimality bounds on proper connected induced subgraphs
    have hsub_rad_le : ∀ S : Finset α, S.Nonempty → S ≠ Finset.univ →
        (G.induce (S : Set α)).Connected → (G.induce (S : Set α)).radius.toNat ≤ r := by
      intro S hSne _ hSconn
      have : Nonempty (S : Set α) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hch := chung_tree_bound (Fintype.card (S : Set α)) (G.induce (S : Set α)) rfl hSconn
      have hmono := largestInducedTreeSize_induce_le G (S : Set α)
      omega
    have hsub_cut_rad_lt : ∀ S : Finset α, S.Nonempty → S ≠ Finset.univ →
        (G.induce (S : Set α)).Connected → (∃ c : (S : Set α), IsCutVertex (G.induce (S : Set α)) c) →
        (G.induce (S : Set α)).radius.toNat ≤ r - 1 := by
      intro S hSne hSprop hSconn hScut
      have hScard_lt : Fintype.card (S : Set α) < n := by
        have hcoe : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
        rw [hcoe, ← hn]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSprop)
      have : Nonempty (S : Set α) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hih := ih (Fintype.card (S : Set α)) hScard_lt (G.induce (S : Set α)) rfl hSconn hScut
      have hmono := largestInducedTreeSize_induce_le G (S : Set α)
      omega
    -- Step 3: For every cut vertex `c`, define `C_big c` and `C_small c` and prove `C_small c` is a pendant path!
    -- Helper: for any `c`, pick `u_far c` with `r ≤ G.dist c (u_far c)`.
    let u_far : α → α := fun c => (exists_dist_ge_radius G hG c).choose
    have hu_far_dist : ∀ c : α, r ≤ G.dist c (u_far c) := fun c =>
      hr_def ▸ (exists_dist_ge_radius G hG c).choose_spec
    have hu_far_ne : ∀ c : α, u_far c ≠ c := by
      intro c heq
      have := hu_far_dist c
      rw [heq, SimpleGraph.dist_self] at this
      omega
    let C_big : α → Set α := fun c =>
      { x : α | ∃ hx : x ≠ c, (G.induce ({c}ᶜ : Set α)).Reachable ⟨x, hx⟩ ⟨u_far c, hu_far_ne c⟩ }
    let C_small : α → Set α := fun c => { x : α | x ≠ c ∧ x ∉ C_big c }
    have hcut_sep : ∀ c : α, CutSep G c (C_big c) (C_small c) := by
      intro c
      refine ⟨fun h => h.1 rfl, fun h => h.1 rfl, Set.disjoint_left.mpr (fun x hx hs => hs.2 hx), ?_, ?_⟩
      · intro x
        by_cases hxc : x = c
        · exact Or.inl hxc
        · by_cases hxb : x ∈ C_big c
          · exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr ⟨hxc, hxb⟩)
      · intro a ha b hb hadj
        obtain ⟨hac, hreach_a⟩ := ha
        have hadj' : (G.induce ({c}ᶜ : Set α)).Adj ⟨b, hb.1⟩ ⟨a, hac⟩ := hadj.symm
        exact hb.2 ⟨hb.1, hadj'.reachable.trans hreach_a⟩
    have hC_big_ne : ∀ c : α, (C_big c).Nonempty := fun c => ⟨u_far c, hu_far_ne c, Reachable.refl _⟩
    have hC_small_ne : ∀ c : α, IsCutVertex G c → (C_small c).Nonempty := by
      intro c hc
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hc
      have : Nonempty ({c}ᶜ : Set α) := ⟨⟨u_far c, hu_far_ne c⟩⟩
      refine Connected.mk (fun a b => ?_)
      have ha_big : a.1 ∈ C_big c := by
        by_contra hna
        have : a.1 ∈ C_small c := ⟨a.2, hna⟩
        rw [hemp] at this; exact this
      have hb_big : b.1 ∈ C_big c := by
        by_contra hnb
        have : b.1 ∈ C_small c := ⟨b.2, hnb⟩
        rw [hemp] at this; exact this
      exact ha_big.2.trans hb_big.2.symm
    have hC_small_dist_le : ∀ c : α, ∀ w ∈ C_small c, G.dist c w ≤ r - 2 := by
      intro c w hw
      have hglued := (hcut_sep c).glued_paths_le_tree hG ⟨hu_far_ne c, Reachable.refl _⟩ hw
      have hfar := hu_far_dist c
      omega
    -- Step 3b: Every `C_small c` (for cut vertex `c`) is a single pendant path of length `ℓ c ∈ [1, r - 2]`!
    have hpendant : ∀ c (hc : IsCutVertex G c),
        ∃ (ℓ : ℕ) (p : G.Walk c (Finset.exists_max_image (Set.toFinset (C_small c)) (fun w => G.dist c w)
          (by simpa [Set.toFinset_nonempty] using hC_small_ne c hc)).choose),
          1 ≤ ℓ ∧ ℓ ≤ r - 2 ∧ p.length = ℓ ∧
          p.length = G.dist c (p.getVert ℓ) ∧
          (∀ x : α, x ∈ C_small c ↔ ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ x = p.getVert k) ∧
          (∀ i j, i ≤ ℓ → j ≤ ℓ → (G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i)) ∧
          (∀ k, 1 ≤ k → k ≤ ℓ → G.dist c (p.getVert k) = k) := by
      intro c hc
      have hne_fin : (Set.toFinset (C_small c)).Nonempty := by
        simpa [Set.toFinset_nonempty] using hC_small_ne c hc
      let hex_max := Finset.exists_max_image (Set.toFinset (C_small c)) (fun w => G.dist c w) hne_fin
      let w_max : α := hex_max.choose
      have hw_max_mem : w_max ∈ C_small c := Set.mem_toFinset.mp hex_max.choose_spec.1
      have hw_max_ge : ∀ w ∈ C_small c, G.dist c w ≤ G.dist c w_max := fun w hw =>
        hex_max.choose_spec.2 w (Set.mem_toFinset.mpr hw)
      let ℓ : ℕ := G.dist c w_max
      have hℓ_pos : 1 ≤ ℓ := by
        have hne : c ≠ w_max := hw_max_mem.1.symm
        have : G.dist c w_max ≠ 0 := fun h0 => hne ((dist_eq_zero_iff_conn G hG c w_max).mp h0)
        omega
      have hℓ_le : ℓ ≤ r - 2 := hC_small_dist_le c w_max hw_max_mem
      obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist c w_max
      have hp_stay : ∀ z ∈ p.support, z ∈ insert c (C_small c) :=
        (hcut_sep c).symm.shortest_walk_stays_left hG (Set.mem_insert c _) (Set.mem_insert_of_mem c hw_max_mem) p hp_len
      -- Consider `S_H = (insert c (C_big c)) ∪ p.support.toFinset`!
      let S_H : Finset α := (Set.toFinset (C_big c)) ∪ p.support.toFinset
      have hc_SH : c ∈ S_H := Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.start_mem_support p))
      have hufar_SH : u_far c ∈ S_H := Finset.mem_union_left _ (Set.mem_toFinset.mpr ⟨hu_far_ne c, Reachable.refl _⟩)
      have hwmax_SH : w_max ∈ S_H := Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.end_mem_support p))
      have hSH_ne : S_H.Nonempty := ⟨c, hc_SH⟩
      -- Show `S_H` induces a connected graph with cut vertex `c` and radius ≥ r!
      have hSH_conn : (G.induce (S_H : Set α)).Connected := by
        have : Nonempty (S_H : Set α) := ⟨⟨c, hc_SH⟩⟩
        have hreach_c : ∀ x : (S_H : Set α), (G.induce (S_H : Set α)).Reachable ⟨c, hc_SH⟩ x := by
          intro x
          have hx : x.1 ∈ C_big c ∨ x.1 ∈ p.support := by
            simpa [S_H] using x.2
          rcases hx with hxb | hxp
          · obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist c x.1
            have hq_stay := (hcut_sep c).shortest_walk_stays_left hG (Set.mem_insert c _) (Set.mem_insert_of_mem c hxb) q hq
            have hq_SH : ∀ z ∈ q.support, z ∈ (S_H : Set α) := by
              intro z hz
              rcases Set.mem_insert_iff.mp (hq_stay z hz) with rfl | hzb
              · exact hc_SH
              · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Set.mem_toFinset.mpr hzb))
            obtain ⟨w', _⟩ := lift_walk_to_induce q hq_SH
            exact ⟨w'⟩
          · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hxp
            have hidx_le : idx ≤ p.length := by rw [Walk.length_support] at hidx_lt; omega
            have hget : p.getVert idx = x.1 := by rw [Walk.getVert_eq_support_getElem p hidx_le]; exact hidx_eq
            let q := walkTake p idx hidx_le
            have hq_SH : ∀ z ∈ q.support, z ∈ (S_H : Set α) := by
              intro z hz
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              have hj_le : j ≤ q.length := by rw [Walk.length_support] at hj_lt; omega
              rw [← hj_eq, ← Walk.getVert_eq_support_getElem q hj_le, walkTake_getVert p idx hidx_le j (by rw [walkTake_length] at hj_le; omega)]
              exact Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr (Walk.getVert_mem_support p j)))
            obtain ⟨w', _⟩ := lift_walk_to_induce q hq_SH
            have hx_eq : (⟨p.getVert idx, hq_SH _ (Walk.end_mem_support q)⟩ : (S_H : Set α)) = x := Subtype.ext hget
            rw [← hx_eq]; exact ⟨w'⟩
        exact Connected.mk (fun a b => (hreach_c a).symm.trans (hreach_c b))
      -- `c` is a cut vertex of `G.induce S_H` (separating `u_far c` from `w_max`)
      have hSH_cut : IsCutVertex (G.induce (S_H : Set α)) ⟨c, hc_SH⟩ := by
        intro hconn_del
        have hu_ne : (⟨u_far c, hufar_SH⟩ : (S_H : Set α)) ≠ ⟨c, hc_SH⟩ := fun h => hu_far_ne c (congrArg Subtype.val h)
        have hw_ne : (⟨w_max, hwmax_SH⟩ : (S_H : Set α)) ≠ ⟨c, hc_SH⟩ := fun h => hw_max_mem.1 (congrArg Subtype.val h)
        obtain ⟨w_del⟩ := hconn_del ⟨⟨u_far c, hufar_SH⟩, hu_ne⟩ ⟨⟨w_max, hwmax_SH⟩, hw_ne⟩
        let w_G : G.Walk (u_far c) w_max :=
          w_del.map ⟨fun z => z.1.1, fun h => h⟩
        have hc_in : c ∈ w_G.support :=
          (hcut_sep c).mem_support_of_cross w_G (Or.inr ⟨hu_far_ne c, Reachable.refl _⟩) (Or.inr hw_max_mem)
        rw [Walk.support_map, List.mem_map] at hc_in
        obtain ⟨z, _, hzc⟩ := hc_in
        exact z.2 (Subtype.ext hzc)
      -- Every vertex of `S_H` has eccentricity ≥ r in `G.induce S_H`!
      have hSH_rad : r ≤ (G.induce (S_H : Set α)).radius.toNat := by
        by_contra hrad_lt
        push Not at hrad_lt
        have : Nonempty (S_H : Set α) := ⟨⟨c, hc_SH⟩⟩
        obtain ⟨z, hz_dist⟩ := (radius_toNat_le_iff (G.induce (S_H : Set α)) hSH_conn (r - 1)).mp (by omega)
        -- Case 1: `z.1 ∈ C_small c` -> `dist_SH(z, u_far) ≥ dist_G(z, u_far) = dist_G(z, c) + dist_G(c, u_far) ≥ 1 + r > r - 1`!
        by_cases hz_small : z.1 ∈ C_small c
        · have h1 := induce_dist_ge G (S_H : Set α) z ⟨u_far c, hufar_SH⟩ (hSH_conn z ⟨u_far c, hufar_SH⟩)
          dsimp only at h1
          have h2 := (hcut_sep c).symm.dist_across hG (Or.inr hz_small) (Or.inr ⟨hu_far_ne c, Reachable.refl _⟩)
          have h3 := hu_far_dist c
          have h4 := hz_dist ⟨u_far c, hufar_SH⟩
          omega
        · -- Case 2: `z.1 = c ∨ z.1 ∈ C_big c` -> show `∀ y : α, G.dist z.1 y ≤ r - 1`, contradicting `rad(G) = r`!
          have hz_left : z.1 = c ∨ z.1 ∈ C_big c := by
            rcases (hcut_sep c).cover z.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h hz_small
          have hall : ∀ y : α, G.dist z.1 y ≤ r - 1 := by
            intro y
            rcases (hcut_sep c).cover y with hyc | hyb | hys
            · rw [hyc]; exact le_trans (induce_dist_ge G (S_H : Set α) z ⟨c, hc_SH⟩ (hSH_conn z ⟨c, hc_SH⟩)) (hz_dist ⟨c, hc_SH⟩)
            · have hy_SH : y ∈ (S_H : Set α) := Finset.mem_coe.mpr (Finset.mem_union_left _ (Set.mem_toFinset.mpr hyb))
              exact le_trans (induce_dist_ge G (S_H : Set α) z ⟨y, hy_SH⟩ (hSH_conn z ⟨y, hy_SH⟩)) (hz_dist ⟨y, hy_SH⟩)
            · have hd_y := (hcut_sep c).dist_across hG hz_left (Or.inr hys)
              have hd_wmax := (hcut_sep c).dist_across hG hz_left (Or.inr hw_max_mem)
              have hle_wmax := hw_max_ge y hys
              have hle_SH := le_trans (induce_dist_ge G (S_H : Set α) z ⟨w_max, hwmax_SH⟩ (hSH_conn z ⟨w_max, hwmax_SH⟩))
                (hz_dist ⟨w_max, hwmax_SH⟩)
              dsimp only at hle_SH
              omega
          have := (radius_toNat_le_iff G hG (r - 1)).mpr ⟨z.1, hall⟩
          omega
      -- Therefore `S_H = Finset.univ` (by `hsub_cut_rad_lt`)!
      have hSH_univ : S_H = Finset.univ := by
        by_contra hne
        have := hsub_cut_rad_lt S_H hSH_ne hne hSH_conn ⟨⟨c, hc_SH⟩, hSH_cut⟩
        omega
      refine ⟨ℓ, p, hℓ_pos, hℓ_le, hp_len, ?_, ?_, ?_, ?_⟩
      · change p.length = G.dist c (p.getVert (G.dist c w_max))
        rw [← hp_len, Walk.getVert_length]
        exact hp_len
      · intro x
        constructor
        · intro hxs
          have hx_SH : x ∈ S_H := hSH_univ ▸ Finset.mem_univ x
          have hxp : x ∈ p.support := by
            rcases Finset.mem_union.mp hx_SH with hxb | hxp
            · exact absurd (Set.mem_toFinset.mp hxb) (Set.disjoint_right.mp (hcut_sep c).disj hxs)
            · exact List.mem_toFinset.mp hxp
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hxp
          have hidx_le : idx ≤ ℓ := by rw [Walk.length_support, hp_len] at hidx_lt; omega
          have hget : p.getVert idx = x := by rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hidx_eq
          have hidx_pos : 1 ≤ idx := by
            by_contra h0
            have : idx = 0 := by omega
            subst this
            rw [Walk.getVert_zero] at hget
            exact hxs.1 hget.symm
          exact ⟨idx, hidx_pos, hidx_le, hget.symm⟩
        · rintro ⟨k, hk1, hkℓ, rfl⟩
          have hmem := hp_stay (p.getVert k) (Walk.getVert_mem_support p k)
          rcases Set.mem_insert_iff.mp hmem with heq | hxs
          · have hd := shortest_walk_dist_left G hG p hp_len (i := k) (by omega)
            rw [heq, SimpleGraph.dist_self] at hd; omega
          · exact hxs
      · intro i j hi hj
        constructor
        · intro hadj
          have hdi := shortest_walk_dist_left G hG p hp_len (i := i) (by omega)
          have hdj := shortest_walk_dist_left G hG p hp_len (i := j) (by omega)
          have h1 := dist_triangle_conn G hG c (p.getVert i) (p.getVert j)
          have h2 := dist_triangle_conn G hG c (p.getVert j) (p.getVert i)
          have hd := dist_eq_one_of_adj G hadj
          have hds := dist_eq_one_of_adj G hadj.symm
          have hne : i ≠ j := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
          omega
        · rintro (heq | heq)
          · rw [← heq]; exact p.adj_getVert_succ (by omega)
          · rw [← heq]; exact (p.adj_getVert_succ (by omega)).symm
      · intro k hk1 hkℓ
        exact shortest_walk_dist_left G hG p hp_len (i := k) (by omega)
    -- Step 4: Define the 2-connected core `K`!
    let K : Finset α := Finset.univ.filter (fun x => ∀ c : α, IsCutVertex G c → x ∉ C_small c)
    have hK_mem : ∀ x : α, x ∈ K ↔ ∀ c : α, IsCutVertex G c → x ∉ C_small c := by
      intro x; simp [K]
    -- Show `3 ≤ K.card` using a cycle of `G` (since `¬ G.IsTree` and `G.Connected`)!
    have hK_card_ge3 : 3 ≤ K.card := by
      have hnot_acyc : ¬ G.IsAcyclic := fun hacyc => hnot_tree ((SimpleGraph.isTree_iff G).mpr ⟨hG, hacyc⟩)
      unfold SimpleGraph.IsAcyclic at hnot_acyc
      push Not at hnot_acyc
      obtain ⟨v0, cyc, hcyc⟩ := hnot_acyc
      -- Every vertex in `cyc.support` belongs to `K`!
      have hcyc_in_K : ∀ x ∈ cyc.support, x ∈ K := by
        intro x hx
        rw [hK_mem]
        intro c hc hxs
        -- Rotate `cyc` to start at `x`
        let cyc' := cyc.rotate x hx
        have hcyc' : cyc'.IsCycle := hcyc.rotate hx
        have hlen : 3 ≤ cyc'.length := hcyc'.three_le_length
        -- Obtain pendant path `p` for `C_small c`
        obtain ⟨ℓ, p, hℓ1, _, hp_len, _, hp_iff, hp_adj, hp_distk⟩ := hpendant c hc
        -- Can `cyc'` stay inside `insert c (C_small c)`? No, because `insert c (C_small c)` is an induced path (acyclic)!
        by_cases hstay : ∀ z ∈ cyc'.support, z ∈ insert c (C_small c)
        · -- Every vertex in `cyc'.support` is `p.getVert k` for a unique `k ≤ ℓ`, contradicting `pathGraph_isAcyclic`!
          have hex_idx : ∀ z ∈ cyc'.support, ∃ k : Fin (ℓ + 1), z = p.getVert k.1 := by
            intro z hz
            rcases Set.mem_insert_iff.mp (hstay z hz) with rfl | hzs
            · exact ⟨⟨0, Nat.succ_pos ℓ⟩, (Walk.getVert_zero p).symm⟩
            · obtain ⟨k, _, hkℓ, rfl⟩ := (hp_iff z).mp hzs
              exact ⟨⟨k, by omega⟩, rfl⟩
          -- Pick vertex in `cyc'.support` with maximum `k` (via `G.dist c z`)!
          have hne_sup : cyc'.support.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr (Walk.start_mem_support cyc')⟩
          obtain ⟨mx, hmx_mem, hmx_max⟩ := Finset.exists_max_image cyc'.support.toFinset (fun z => G.dist c z) hne_sup
          have hmx_sup : mx ∈ cyc'.support := List.mem_toFinset.mp hmx_mem
          let cyc'' := cyc'.rotate mx hmx_sup
          have hcyc'' : cyc''.IsCycle := hcyc'.rotate hmx_sup
          have hlen'' : 3 ≤ cyc''.length := hcyc''.three_le_length
          obtain ⟨kmx, hkmx⟩ := hex_idx mx hmx_sup
          have ha_sup : cyc''.getVert 1 ∈ cyc'.support :=
            (Walk.mem_support_rotate_iff cyc' mx hmx_sup).mp (Walk.getVert_mem_support cyc'' 1)
          have hb_sup : cyc''.getVert (cyc''.length - 1) ∈ cyc'.support :=
            (Walk.mem_support_rotate_iff cyc' mx hmx_sup).mp (Walk.getVert_mem_support cyc'' (cyc''.length - 1))
          obtain ⟨ka, hka⟩ := hex_idx _ ha_sup
          obtain ⟨kb, hkb⟩ := hex_idx _ hb_sup
          have hadj_a : G.Adj (p.getVert kmx.1) (p.getVert ka.1) := by
            rw [← hkmx, ← hka]
            have hstep := cyc''.adj_getVert_succ (i := 0) (by omega)
            rwa [Walk.getVert_zero] at hstep
          have hadj_b : G.Adj (p.getVert kb.1) (p.getVert kmx.1) := by
            rw [← hkmx, ← hkb]
            have hstep := cyc''.adj_getVert_succ (i := cyc''.length - 1) (by omega)
            have heq : cyc''.length - 1 + 1 = cyc''.length := by omega
            rw [heq, Walk.getVert_length] at hstep; exact hstep
          have hd_p : ∀ k ≤ ℓ, G.dist c (p.getVert k) = k := by
            intro k hk
            by_cases hk0 : k = 0
            · subst hk0; simp [Walk.getVert_zero]
            · exact hp_distk k (by omega) hk
          have hd_mx : G.dist c (p.getVert kmx.1) = kmx.1 := hd_p kmx.1 (by omega)
          have hd_a : G.dist c (p.getVert ka.1) = ka.1 := hd_p ka.1 (by omega)
          have hd_b : G.dist c (p.getVert kb.1) = kb.1 := hd_p kb.1 (by omega)
          have hka_le : ka.1 ≤ kmx.1 := by
            have := hmx_max (cyc''.getVert 1) (List.mem_toFinset.mpr ha_sup)
            rw [hka, hkmx, hd_a, hd_mx] at this; exact this
          have hkb_le : kb.1 ≤ kmx.1 := by
            have := hmx_max (cyc''.getVert (cyc''.length - 1)) (List.mem_toFinset.mpr hb_sup)
            rw [hkb, hkmx, hd_b, hd_mx] at this; exact this
          have hka_eq : ka.1 + 1 = kmx.1 := by
            rcases (hp_adj kmx.1 ka.1 (by omega) (by omega)).mp hadj_a with h1 | h2 <;> omega
          have hkb_eq : kb.1 + 1 = kmx.1 := by
            rcases (hp_adj kb.1 kmx.1 (by omega) (by omega)).mp hadj_b with h1 | h2 <;> omega
          have hab : cyc''.getVert 1 = cyc''.getVert (cyc''.length - 1) := by
            rw [hka, hkb, show ka.1 = kb.1 by omega]
          have hnd := hcyc''.support_nodup
          have hget1 : cyc''.support.tail[0]'(by simp [Walk.length_support]; omega) = cyc''.getVert 1 := by
            rw [List.getElem_tail, Walk.getVert_eq_support_getElem cyc'' (by omega)]
          have hget2 : cyc''.support.tail[cyc''.length - 2]'(by simp [Walk.length_support]; omega) =
              cyc''.getVert (cyc''.length - 1) := by
            rw [List.getElem_tail]
            have heq : cyc''.length - 2 + 1 = cyc''.length - 1 := by omega
            simp only [heq]
            exact (Walk.getVert_eq_support_getElem cyc'' (by omega)).symm
          have heq_idx : 0 = cyc''.length - 2 :=
            (List.Nodup.getElem_inj_iff hnd).mp (hget1.trans (hab.trans hget2.symm))
          omega
        · -- Otherwise `cyc'` visits some `y ∈ C_big c`! Then `cyc'` goes `x → y` and `y → x`, hitting `c` TWICE!
          push Not at hstay
          obtain ⟨y, hy_sup, hy_not⟩ := hstay
          have hy_big : y ∈ C_big c := by
            rcases (hcut_sep c).cover y with hyc | hyb | hys
            · exact absurd (Set.mem_insert_iff.mpr (Or.inl hyc)) hy_not
            · exact hyb
            · exact absurd (Set.mem_insert_of_mem c hys) hy_not
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hy_sup
          have hidx_le : idx ≤ cyc'.length := by rw [Walk.length_support] at hidx_lt; omega
          have hget : cyc'.getVert idx = y := by rw [Walk.getVert_eq_support_getElem cyc' hidx_le]; exact hidx_eq
          have hc1 : c ∈ (walkTake cyc' idx hidx_le).support :=
            (hcut_sep c).symm.mem_support_of_cross (walkTake cyc' idx hidx_le) (Or.inr hxs) (Or.inr (hget.symm ▸ hy_big))
          have hc2 : c ∈ (walkDrop cyc' idx hidx_le).support :=
            (hcut_sep c).mem_support_of_cross (walkDrop cyc' idx hidx_le) (Or.inr (hget.symm ▸ hy_big)) (Or.inr hxs)
          obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hc1
          obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hc2
          have hi1_le : i1 ≤ idx := by rw [Walk.length_support, walkTake_length] at hi1_lt; omega
          have hi2_le : i2 ≤ cyc'.length - idx := by rw [Walk.length_support, walkDrop_length] at hi2_lt; omega
          have hget1 : cyc'.getVert i1 = c := by
            rw [← walkTake_getVert cyc' idx hidx_le i1 hi1_le,
                Walk.getVert_eq_support_getElem (walkTake cyc' idx hidx_le) (by rw [walkTake_length]; omega)]
            exact hi1_eq
          have hget2 : cyc'.getVert (idx + i2) = c := by
            rw [← walkDrop_getVert cyc' idx hidx_le i2,
                Walk.getVert_eq_support_getElem (walkDrop cyc' idx hidx_le) (by rw [walkDrop_length]; omega)]
            exact hi2_eq
          have hi1_pos : 1 ≤ i1 := by
            by_contra h0; have h10 : i1 = 0 := by omega
            rw [h10, Walk.getVert_zero] at hget1; exact hxs.1 hget1
          have hi1_lt_idx : i1 < idx := by
            by_contra hge; have h1idx : i1 = idx := by omega
            rw [h1idx, hget] at hget1; exact (hcut_sep c).c_not_A (hget1 ▸ hy_big)
          have hi2_pos : 1 ≤ i2 := by
            by_contra h0; have h20 : i2 = 0 := by omega
            rw [h20, Nat.add_zero, hget] at hget2
            exact (hcut_sep c).c_not_A (hget2 ▸ hy_big)
          have hi2_lt_end : idx + i2 < cyc'.length := by
            by_contra hge; have heq : idx + i2 = cyc'.length := by omega
            rw [heq, Walk.getVert_length] at hget2; exact hxs.1 hget2
          -- Now `i1 - 1` and `idx + i2 - 1` are two distinct indices in `cyc'.support.tail` both equal to `c`!
          have hnd := hcyc'.support_nodup
          have hg1 : cyc'.support.tail[i1 - 1]'(by simp [Walk.length_support]; omega) = c := by
            rw [List.getElem_tail]
            have : i1 - 1 + 1 = i1 := by omega
            simp only [this]; rw [← Walk.getVert_eq_support_getElem cyc' (by omega)]; exact hget1
          have hg2 : cyc'.support.tail[idx + i2 - 1]'(by simp [Walk.length_support]; omega) = c := by
            rw [List.getElem_tail]
            have : idx + i2 - 1 + 1 = idx + i2 := by omega
            simp only [this]; rw [← Walk.getVert_eq_support_getElem cyc' (by omega)]; exact hget2
          have heq_idx : i1 - 1 = idx + i2 - 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (hg1.trans hg2.symm)
          omega
      -- `cyc.support.tail` has length `cyc.length ≥ 3`, is `Nodup`, and all its elements are in `K`!
      have hlen_cyc : 3 ≤ cyc.length := hcyc.three_le_length
      have hsub : cyc.support.tail.toFinset ⊆ K := by
        intro x hx
        exact hcyc_in_K x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
      have hcard_tail : cyc.support.tail.toFinset.card = cyc.length := by
        rw [List.toFinset_card_of_nodup hcyc.support_nodup, List.length_tail, Walk.length_support]
        omega
      have := Finset.card_le_card hsub
      omega
    -- Step 4b: `G.induce K` is connected, preserves `G.dist`, and has NO cut vertex (2-connected)!
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hK_shortest_stays : ∀ x ∈ K, ∀ y ∈ K, ∀ (p : G.Walk x y), p.length = G.dist x y →
        ∀ z ∈ p.support, z ∈ K := by
      intro x hx y hy p hp z hz
      rw [hK_mem]
      intro c hc hzs
      have hx_left : x ∈ insert c (C_big c) := by
        rcases (hcut_sep c).cover x with hxc | hxb | hxs
        · exact Set.mem_insert_iff.mpr (Or.inl hxc)
        · exact Set.mem_insert_of_mem c hxb
        · exact absurd hxs ((hK_mem x).mp hx c hc)
      have hy_left : y ∈ insert c (C_big c) := by
        rcases (hcut_sep c).cover y with hyc | hyb | hys
        · exact Set.mem_insert_iff.mpr (Or.inl hyc)
        · exact Set.mem_insert_of_mem c hyb
        · exact absurd hys ((hK_mem y).mp hy c hc)
      have hz_left := (hcut_sep c).shortest_walk_stays_left hG hx_left hy_left p hp z hz
      rcases Set.mem_insert_iff.mp hz_left with rfl | hzb
      · exact hzs.1 rfl
      · exact Set.disjoint_left.mp (hcut_sep c).disj hzb hzs
    have hK_conn : (G.induce (K : Set α)).Connected := by
      have : Nonempty (K : Set α) := ⟨⟨hK_ne.choose, hK_ne.choose_spec⟩⟩
      refine Connected.mk (fun x y => ?_)
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x.1 y.1
      have hstay : ∀ z ∈ p.support, z ∈ (K : Set α) := hK_shortest_stays x.1 x.2 y.1 y.2 p hp
      obtain ⟨w', _⟩ := lift_walk_to_induce p hstay
      exact ⟨w'⟩
    have hK_dist : ∀ x y : (K : Set α), (G.induce (K : Set α)).dist x y = G.dist x.1 y.1 := by
      intro x y
      have hge := induce_dist_ge G (K : Set α) x y (hK_conn x y)
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x.1 y.1
      have hstay : ∀ z ∈ p.support, z ∈ (K : Set α) := hK_shortest_stays x.1 x.2 y.1 y.2 p hp
      obtain ⟨w', hw'_len⟩ := lift_walk_to_induce p hstay
      have hle : (G.induce (K : Set α)).dist x y ≤ w'.length := by
        simpa only [Subtype.eta] using (G.induce (K : Set α)).dist_le w'
      omega
    have hK_no_cut : ∀ c : (K : Set α), ¬ IsCutVertex (G.induce (K : Set α)) c := by
      intro c hc_cut
      -- If `c` is a cut vertex of `G.induce K`, then `c.1` is a cut vertex of `G`!
      have hc_G_cut : IsCutVertex G c.1 := by
        intro hG_del_conn
        apply hc_cut
        -- Show `(G.induce K) - c` is connected: take any `a, b ∈ K \ {c}`; since `G - c` is connected,
        -- take a shortest walk in `G - c` from `a` to `b` -> it stays in `K \ {c}`!
        have hex_ne : ∃ x ∈ K, x ≠ c.1 := by
          have : (K.erase c.1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem c.2]; omega)
          obtain ⟨x, hx⟩ := this
          exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
        have : Nonempty ({c}ᶜ : Set (K : Set α)) :=
          ⟨⟨⟨hex_ne.choose, hex_ne.choose_spec.1⟩, fun h => hex_ne.choose_spec.2 (congrArg Subtype.val h)⟩⟩
        refine Connected.mk (fun a b => ?_)
        have ha_ne : a.1.1 ≠ c.1 := fun h => a.2 (Subtype.ext h)
        have hb_ne : b.1.1 ≠ c.1 := fun h => b.2 (Subtype.ext h)
        obtain ⟨q, hq⟩ := hG_del_conn.exists_walk_length_eq_dist ⟨a.1.1, ha_ne⟩ ⟨b.1.1, hb_ne⟩
        -- Every vertex of `q` is in `K`! (If `z ∈ C_small c'` for some cut vertex `c'`, `q` enters and leaves `C_small c'` through `c'`!)
        have hq_in_K : ∀ z ∈ q.support, z.1 ∈ K := by
          intro z hz
          rw [hK_mem]
          intro c' hc' hzs
          -- `a.1.1, b.1.1 ∉ C_small c'`, so `q` (as a walk in `G`) hits `c'` before and after `z` -> contradiction with `q` shortest in `G - c`!
          have hqG : G.Walk a.1.1 b.1.1 := q.map (Embedding.induce ({c.1}ᶜ : Set α)).toHom
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
          have hidx_le : idx ≤ q.length := by rw [Walk.length_support] at hidx_lt; omega
          have hget : q.getVert idx = z := by rw [Walk.getVert_eq_support_getElem q hidx_le]; exact hidx_eq
          have ha_left : a.1.1 = c' ∨ a.1.1 ∈ C_big c' := by
            rcases (hcut_sep c').cover a.1.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h ((hK_mem a.1.1).mp a.1.2 c' hc')
          have hb_left : b.1.1 = c' ∨ b.1.1 ∈ C_big c' := by
            rcases (hcut_sep c').cover b.1.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h ((hK_mem b.1.1).mp b.1.2 c' hc')
          have hc'1 : c' ∈ ((walkTake q idx hidx_le).map (Embedding.induce ({c.1}ᶜ : Set α)).toHom).support :=
            (hcut_sep c').mem_support_of_cross _ ha_left (Or.inr (hget.symm ▸ hzs))
          have hc'2 : c' ∈ ((walkDrop q idx hidx_le).map (Embedding.induce ({c.1}ᶜ : Set α)).toHom).support :=
            (hcut_sep c').symm.mem_support_of_cross _ (Or.inr (hget.symm ▸ hzs)) hb_left
          rw [Walk.support_map, List.mem_map] at hc'1 hc'2
          obtain ⟨z1, hz1_sup, hz1_eq⟩ := hc'1
          obtain ⟨z2, hz2_sup, hz2_eq⟩ := hc'2
          have hz12 : z1 = z2 := Subtype.ext (hz1_eq.trans hz2_eq.symm)
          obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hz1_sup
          obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hz2_sup
          have hi1_le : i1 ≤ idx := by rw [Walk.length_support, walkTake_length] at hi1_lt; omega
          have hi2_le : i2 ≤ q.length - idx := by rw [Walk.length_support, walkDrop_length] at hi2_lt; omega
          have hq_i1 : q.getVert i1 = z1 := by
            rw [← walkTake_getVert q idx hidx_le i1 hi1_le,
                Walk.getVert_eq_support_getElem (walkTake q idx hidx_le) (by rw [walkTake_length]; omega)]
            exact hi1_eq
          have hq_i2 : q.getVert (idx + i2) = z2 := by
            rw [← walkDrop_getVert q idx hidx_le i2,
                Walk.getVert_eq_support_getElem (walkDrop q idx hidx_le) (by rw [walkDrop_length]; omega)]
            exact hi2_eq
          have hd1 := shortest_walk_dist_left (G.induce ({c.1}ᶜ : Set α)) hG_del_conn q hq (i := i1) (by omega)
          have hd2 := shortest_walk_dist_left (G.induce ({c.1}ᶜ : Set α)) hG_del_conn q hq (i := idx + i2) (by omega)
          rw [hq_i1, hz12] at hd1
          rw [hq_i2] at hd2
          have hidx_eq_i1 : idx = i1 := by omega
          rw [← hidx_eq_i1, hget] at hq_i1
          have : z.1 = c' := (congrArg Subtype.val hq_i1).trans hz1_eq
          exact hzs.1 this
        -- Lift `q` into `(G.induce K) - c`!
        have lift_K : ∀ {x y : ({c.1}ᶜ : Set α)} (w : (G.induce ({c.1}ᶜ : Set α)).Walk x y)
            (hw : ∀ z ∈ w.support, z.1 ∈ K),
            ((G.induce (K : Set α)).induce ({c}ᶜ : Set (K : Set α))).Reachable
              ⟨⟨x.1, hw x (Walk.start_mem_support w)⟩, fun h => x.2 (congrArg Subtype.val h)⟩
              ⟨⟨y.1, hw y (Walk.end_mem_support w)⟩, fun h => y.2 (congrArg Subtype.val h)⟩ := by
          intro x y w
          induction w with
          | nil => intro _; exact Reachable.refl _
          | @cons u v _ hadj w ih =>
            intro hw
            have hw' : ∀ z ∈ w.support, z.1 ∈ K := fun z hz => hw z (List.mem_cons_of_mem _ hz)
            have hstep : ((G.induce (K : Set α)).induce ({c}ᶜ : Set (K : Set α))).Adj
                ⟨⟨u.1, hw u (Walk.start_mem_support _)⟩, fun h => u.2 (congrArg Subtype.val h)⟩
                ⟨⟨v.1, hw' v (Walk.start_mem_support w)⟩, fun h => v.2 (congrArg Subtype.val h)⟩ := hadj
            exact hstep.reachable.trans (ih hw')
        exact lift_K q hq_in_K
      -- Now `c.1` is a cut vertex of `G`, so EVERY vertex of `K \ {c.1}` lies in `C_big c.1` (since `K` avoids `C_small c.1`)!
      -- Wait: if all of `K \ {c.1}` lies in `C_big c.1`, then `G.induce K - c` IS connected (by shortest paths in `G - c` staying in `K`)!
      -- Actually, take any `a, b ∈ K \ {c.1}`: both are in `C_big c.1`, so `a` and `b` are reachable in `G - c.1`!
      apply hc_cut
      have hex_ne : ∃ x ∈ K, x ≠ c.1 := by
        have : (K.erase c.1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem c.2]; omega)
        obtain ⟨x, hx⟩ := this
        exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
      have : Nonempty ({c}ᶜ : Set (K : Set α)) :=
        ⟨⟨⟨hex_ne.choose, hex_ne.choose_spec.1⟩, fun h => hex_ne.choose_spec.2 (congrArg Subtype.val h)⟩⟩
      refine Connected.mk (fun a b => ?_)
      have ha_ne : a.1.1 ≠ c.1 := fun h => a.2 (Subtype.ext h)
      have hb_ne : b.1.1 ≠ c.1 := fun h => b.2 (Subtype.ext h)
      have ha_big : a.1.1 ∈ C_big c.1 := by
        rcases (hcut_sep c.1).cover a.1.1 with h | h | h
        · exact absurd h ha_ne
        · exact h
        · exact absurd h ((hK_mem a.1.1).mp a.1.2 c.1 hc_G_cut)
      have hb_big : b.1.1 ∈ C_big c.1 := by
        rcases (hcut_sep c.1).cover b.1.1 with h | h | h
        · exact absurd h hb_ne
        · exact h
        · exact absurd h ((hK_mem b.1.1).mp b.1.2 c.1 hc_G_cut)
      have hreach_del : (G.induce ({c.1}ᶜ : Set α)).Reachable ⟨a.1.1, ha_ne⟩ ⟨b.1.1, hb_ne⟩ :=
        ha_big.2.trans hb_big.2.symm
      obtain ⟨q, hq⟩ := hreach_del.exists_walk_length_eq_dist
      -- Every vertex of `q` is in `K` (same shortest-in-`G - c` argument)!
      have hq_in_K : ∀ z ∈ q.support, z.1 ∈ K := by
        intro z hz
        rw [hK_mem]
        intro c' hc' hzs
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz
        have hidx_le : idx ≤ q.length := by rw [Walk.length_support] at hidx_lt; omega
        have hget : q.getVert idx = z := by rw [Walk.getVert_eq_support_getElem q hidx_le]; exact hidx_eq
        have ha_left : a.1.1 = c' ∨ a.1.1 ∈ C_big c' := by
          rcases (hcut_sep c').cover a.1.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h ((hK_mem a.1.1).mp a.1.2 c' hc')
        have hb_left : b.1.1 = c' ∨ b.1.1 ∈ C_big c' := by
          rcases (hcut_sep c').cover b.1.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h ((hK_mem b.1.1).mp b.1.2 c' hc')
        have hc'1 : c' ∈ ((walkTake q idx hidx_le).map (Embedding.induce ({c.1}ᶜ : Set α)).toHom).support :=
          (hcut_sep c').mem_support_of_cross _ ha_left (Or.inr (hget.symm ▸ hzs))
        have hc'2 : c' ∈ ((walkDrop q idx hidx_le).map (Embedding.induce ({c.1}ᶜ : Set α)).toHom).support :=
          (hcut_sep c').symm.mem_support_of_cross _ (Or.inr (hget.symm ▸ hzs)) hb_left
        rw [Walk.support_map, List.mem_map] at hc'1 hc'2
        obtain ⟨z1, hz1_sup, hz1_eq⟩ := hc'1
        obtain ⟨z2, hz2_sup, hz2_eq⟩ := hc'2
        have hz12 : z1 = z2 := Subtype.ext (hz1_eq.trans hz2_eq.symm)
        obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hz1_sup
        obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hz2_sup
        have hi1_le : i1 ≤ idx := by rw [Walk.length_support, walkTake_length] at hi1_lt; omega
        have hi2_le : i2 ≤ q.length - idx := by rw [Walk.length_support, walkDrop_length] at hi2_lt; omega
        have hq_i1 : q.getVert i1 = z1 := by
          rw [← walkTake_getVert q idx hidx_le i1 hi1_le,
              Walk.getVert_eq_support_getElem (walkTake q idx hidx_le) (by rw [walkTake_length]; omega)]
          exact hi1_eq
        have hq_i2 : q.getVert (idx + i2) = z2 := by
          rw [← walkDrop_getVert q idx hidx_le i2,
              Walk.getVert_eq_support_getElem (walkDrop q idx hidx_le) (by rw [walkDrop_length]; omega)]
          exact hi2_eq
        -- Shortcutting `q` from `z1` to `z2` (`z1 = z2`) gives a strictly shorter walk if `i1 < idx + i2`!
        have hshort : (G.induce ({c.1}ᶜ : Set α)).dist ⟨a.1.1, ha_ne⟩ ⟨b.1.1, hb_ne⟩ ≤ i1 + (q.length - (idx + i2)) := by
          let w1 := walkTake q i1 (by omega)
          let w2 := walkDrop q (idx + i2) (by omega)
          have heq12 : q.getVert i1 = q.getVert (idx + i2) := hq_i1.trans (hz12.trans hq_i2.symm)
          let w12 : (G.induce ({c.1}ᶜ : Set α)).Walk ⟨a.1.1, ha_ne⟩ ⟨b.1.1, hb_ne⟩ :=
            (heq12 ▸ w1).append w2
          have hlen12 : w12.length = i1 + (q.length - (idx + i2)) := by
            rw [Walk.length_append, walkDrop_length]
            have : ∀ {u : ({c.1}ᶜ : Set α)} (heq : q.getVert i1 = u),
                (heq ▸ w1 : (G.induce ({c.1}ᶜ : Set α)).Walk ⟨a.1.1, ha_ne⟩ u).length = i1 := by
              rintro _ rfl; exact walkTake_length q i1 (by omega)
            rw [this heq12]
          have := (G.induce ({c.1}ᶜ : Set α)).dist_le w12
          omega
        have hidx_eq_i1 : idx = i1 := by omega
        rw [← hidx_eq_i1, hget] at hq_i1
        exact hzs.1 ((congrArg Subtype.val hq_i1).trans hz1_eq)
      -- Lift `q` into `(G.induce K) - c`!
      have lift_K : ∀ {x y : ({c.1}ᶜ : Set α)} (w : (G.induce ({c.1}ᶜ : Set α)).Walk x y)
          (hw : ∀ z ∈ w.support, z.1 ∈ K),
          ((G.induce (K : Set α)).induce ({c}ᶜ : Set (K : Set α))).Reachable
            ⟨⟨x.1, hw x (Walk.start_mem_support w)⟩, fun h => x.2 (congrArg Subtype.val h)⟩
            ⟨⟨y.1, hw y (Walk.end_mem_support w)⟩, fun h => y.2 (congrArg Subtype.val h)⟩ := by
        intro x y w
        induction w with
        | nil => intro _; exact Reachable.refl _
        | @cons u v _ hadj w ih =>
          intro hw
          have hw' : ∀ z ∈ w.support, z.1 ∈ K := fun z hz => hw z (List.mem_cons_of_mem _ hz)
          have hstep : ((G.induce (K : Set α)).induce ({c}ᶜ : Set (K : Set α))).Adj
              ⟨⟨u.1, hw u (Walk.start_mem_support _)⟩, fun h => u.2 (congrArg Subtype.val h)⟩
              ⟨⟨v.1, hw' v (Walk.start_mem_support w)⟩, fun h => v.2 (congrArg Subtype.val h)⟩ := hadj
          exact hstep.reachable.trans (ih hw')
      exact lift_K q hq_in_K
    -- Step 5: Every `x ∉ K` belongs to `C_small c` for a UNIQUE `c ∈ K` (with `IsCutVertex G c`)!
    have hsmall_nested : ∀ c1 c2 : α, IsCutVertex G c1 → IsCutVertex G c2 →
        c1 ∈ C_small c2 → C_small c1 ⊂ C_small c2 := by
      intro c1 c2 hc1 hc2 hc1_in
      -- Since `K ⊆ C_big c2 ∪ {c2}` and `|K| ≥ 3`, some `y ∈ K` has `y ≠ c1, y ≠ c2`, and `y ∈ C_big c1 ∩ C_big c2`!
      -- Actually even simpler: `u_far c2 ∈ C_big c2`. Since `c1 ∈ C_small c2`, `G.dist c1 (u_far c2) = G.dist c1 c2 + G.dist c2 (u_far c2) ≥ 1 + r > r - 2`,
      -- so `u_far c2 ∈ C_big c1`!
      have hufar2_big1 : u_far c2 ∈ C_big c1 := by
        rcases (hcut_sep c1).cover (u_far c2) with heq | hbig | hsm
        · exact absurd (heq ▸ hc1_in) (Set.disjoint_left.mp (hcut_sep c2).disj ⟨hu_far_ne c2, Reachable.refl _⟩)
        · exact hbig
        · have hd1 := hC_small_dist_le c1 (u_far c2) hsm
          have hd2 := (hcut_sep c2).symm.dist_across hG (Or.inr hc1_in) (Or.inr ⟨hu_far_ne c2, Reachable.refl _⟩)
          have hd3 := hu_far_dist c2
          omega
      -- Also `c2 ∈ C_big c1` (since `c2` is reachable from `u_far c2` in `G - c1`, as `c1 ∈ C_small c2`!).
      have hc2_big1 : c2 ∈ C_big c1 := by
        have hc2_ne1 : c2 ≠ c1 := hc1_in.1.symm
        obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist c2 (u_far c2)
        have hq_stay := (hcut_sep c2).shortest_walk_stays_left hG (Set.mem_insert c2 _)
          (Set.mem_insert_of_mem c2 ⟨hu_far_ne c2, Reachable.refl _⟩) q hq
        have hq_avoids : ∀ z ∈ q.support, z ≠ c1 := by
          intro z hz hzc1
          subst hzc1
          rcases Set.mem_insert_iff.mp (hq_stay z hz) with rfl | hzb
          · exact hc1_in.1 rfl
          · exact Set.disjoint_left.mp (hcut_sep c2).disj hzb hc1_in
        have hq_S : ∀ z ∈ q.support, z ∈ ({c1}ᶜ : Set α) := hq_avoids
        obtain ⟨w', _⟩ := lift_walk_to_induce q hq_S
        exact ⟨hc2_ne1, Reachable.trans ⟨w'⟩ hufar2_big1.2⟩
      -- Now for any `x ∈ C_small c1`, if `x ∉ C_small c2` then `x ∈ insert c2 (C_big c2)`, so `x` reaches `c2` in `G - c1` -> `x ∈ C_big c1`, contradiction!
      have hsub : C_small c1 ⊆ C_small c2 := by
        intro x hx
        by_contra hxnot
        have hx_left : x ∈ insert c2 (C_big c2) := by
          rcases (hcut_sep c2).cover x with hxc2 | hxb | hxs
          · exact Set.mem_insert_iff.mpr (Or.inl hxc2)
          · exact Set.mem_insert_of_mem c2 hxb
          · exact absurd hxs hxnot
        obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x c2
        have hq_stay := (hcut_sep c2).shortest_walk_stays_left hG hx_left (Set.mem_insert c2 _) q hq
        have hq_avoids : ∀ z ∈ q.support, z ∈ ({c1}ᶜ : Set α) := by
          intro z hz hzc1
          subst hzc1
          rcases Set.mem_insert_iff.mp (hq_stay z hz) with rfl | hzb
          · exact hc1_in.1 rfl
          · exact Set.disjoint_left.mp (hcut_sep c2).disj hzb hc1_in
        obtain ⟨w', _⟩ := lift_walk_to_induce q hq_avoids
        have hx_big1 : x ∈ C_big c1 := ⟨hx.1, Reachable.trans ⟨w'⟩ hc2_big1.2⟩
        exact hx.2 hx_big1
      refine ⟨hsub, ?_⟩
      intro hsup
      exact (hcut_sep c1).c_not_B (hsup hc1_in)
    have hnotK_attach : ∀ x : α, x ∉ K → ∃ c ∈ K, IsCutVertex G c ∧ x ∈ C_small c := by
      intro x hx
      have hex : ∃ c : α, IsCutVertex G c ∧ x ∈ C_small c := by
        by_contra hno
        push Not at hno
        exact hx ((hK_mem x).mpr hno)
      let cands : Finset α := Finset.univ.filter (fun c => IsCutVertex G c ∧ x ∈ C_small c)
      have hcands_ne : cands.Nonempty := by
        obtain ⟨c, hc1, hc2⟩ := hex
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1, hc2⟩⟩
      obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image cands (fun c => (Set.toFinset (C_small c)).card) hcands_ne
      obtain ⟨_, hc_cut, hx_in⟩ := Finset.mem_filter.mp hc_mem
      refine ⟨c, ?_, hc_cut, hx_in⟩
      rw [hK_mem]
      intro c' hc' hc_in'
      have hss := hsmall_nested c c' hc_cut hc' hc_in'
      have hx_in' : x ∈ C_small c' := hss.1 hx_in
      have hc'_cand : c' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc', hx_in'⟩
      have hle := hc_max c' hc'_cand
      have hlt_card : (Set.toFinset (C_small c)).card < (Set.toFinset (C_small c')).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => Set.mem_toFinset.mpr (hss.1 (Set.mem_toFinset.mp hz)), ?_⟩
        intro heq
        have : C_small c = C_small c' := by ext z; simpa using Finset.ext_iff.mp heq z
        exact hss.2 (le_of_eq this.symm)
      omega
    have hsmall_disj_K : ∀ c1 ∈ K, ∀ c2 ∈ K, IsCutVertex G c1 → IsCutVertex G c2 → c1 ≠ c2 →
        Disjoint (C_small c1) (C_small c2) := by
      intro c1 hc1K c2 hc2K hc1 hc2 hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      -- `c2 ∈ C_big c1` (since `c2 ∈ K` and `c2 ≠ c1`), and `x ∈ C_small c1`, so shortest walk `x → c2` hits `c1`!
      -- Wait: `x ∈ C_small c2`, so shortest walk `x → c2` stays in `insert c2 (C_small c2)`, hence `c1 ∈ C_small c2`, contradicting `c1 ∈ K`!
      have hc2_big1 : c2 ∈ C_big c1 := by
        rcases (hcut_sep c1).cover c2 with h | h | h
        · exact absurd h.symm hne
        · exact h
        · exact absurd h ((hK_mem c2).mp hc2K c1 hc1)
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x c2
      have hq_stay := (hcut_sep c2).symm.shortest_walk_stays_left hG (Set.mem_insert_of_mem c2 hx2)
        (Set.mem_insert c2 _) q hq
      have hc1_in_q : c1 ∈ q.support := (hcut_sep c1).symm.mem_support_of_cross q (Or.inr hx1) (Or.inr hc2_big1)
      rcases Set.mem_insert_iff.mp (hq_stay c1 hc1_in_q) with heq | hc1_sm
      · exact hne heq
      · exact (hK_mem c1).mp hc1K c2 hc2 hc1_sm
    -- Step 6: Every `c ∈ K` is a cut vertex of `G`!
    have hex_K_cut : ∃ c ∈ K, IsCutVertex G c := by
      obtain ⟨c0, hc0⟩ := hcut
      by_cases hc0K : c0 ∈ K
      · exact ⟨c0, hc0K, hc0⟩
      · obtain ⟨c, hcK, hc_cut, _⟩ := hnotK_attach c0 hc0K
        exact ⟨c, hcK, hc_cut⟩
    have hK_cut_adj : ∀ c ∈ K, ∀ u ∈ K, IsCutVertex G c → G.Adj c u → IsCutVertex G u := by
      intro c hcK u huK hc_cut hadj_cu
      by_contra hu_not_cut
      -- Since `u ∈ K` is NOT a cut vertex of `G`, `G - u` is connected!
      have hGu_conn : (G.induce ({u}ᶜ : Set α)).Connected := not_not.mp hu_not_cut
      -- Let `S = Finset.univ.erase u`. `G.induce S` is connected and STILL has cut vertex `c`!
      let S : Finset α := Finset.univ.erase u
      have hu_ne_c : u ≠ c := fun h => G.loopless.irrefl c (h ▸ hadj_cu)
      have hcS : c ∈ S := Finset.mem_erase.mpr ⟨hu_ne_c.symm, Finset.mem_univ c⟩
      have hS_ne : S.Nonempty := ⟨c, hcS⟩
      have hS_prop : S ≠ Finset.univ := fun h => (Finset.mem_erase.mp (h ▸ Finset.mem_univ u)).1 rfl
      have hS_eq : (S : Set α) = {u}ᶜ := by ext x; simp [S]
      have hS_conn : (G.induce (S : Set α)).Connected := by rw [hS_eq]; exact hGu_conn
      -- `c` is a cut vertex of `G.induce S`: separates `C_small c` from `K \ {u, c}` (nonempty since `|K| ≥ 3`)!
      have hS_cut : IsCutVertex (G.induce (S : Set α)) ⟨c, hcS⟩ := by
        intro hdel_conn
        obtain ⟨v_sm, hv_sm⟩ := hC_small_ne c hc_cut
        have hv_ne_u : v_sm ≠ u := fun h => (hK_mem u).mp huK c hc_cut (h ▸ hv_sm)
        have hv_S : v_sm ∈ S := Finset.mem_erase.mpr ⟨hv_ne_u, Finset.mem_univ v_sm⟩
        have hex_w : ∃ w ∈ K, w ≠ c ∧ w ≠ u := by
          have : ((K.erase c).erase u).Nonempty := Finset.card_pos.mp (by
            have h1 : (K.erase c).card = K.card - 1 := Finset.card_erase_of_mem hcK
            have h2 : u ∈ K.erase c := Finset.mem_erase.mpr ⟨hu_ne_c, huK⟩
            rw [Finset.card_erase_of_mem h2, h1]; omega)
          obtain ⟨w, hw⟩ := this
          exact ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1⟩
        obtain ⟨w, hwK, hwc, hwu⟩ := hex_w
        have hw_S : w ∈ S := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        have hw_big : w ∈ C_big c := by
          rcases (hcut_sep c).cover w with h | h | h
          · exact absurd h hwc
          · exact h
          · exact absurd h ((hK_mem w).mp hwK c hc_cut)
        obtain ⟨walk_del⟩ := hdel_conn
          ⟨⟨w, hw_S⟩, fun h => hwc (congrArg Subtype.val h)⟩
          ⟨⟨v_sm, hv_S⟩, fun h => hv_sm.1 (congrArg Subtype.val h)⟩
        let wG : G.Walk w v_sm := walk_del.map ⟨fun z => z.1.1, fun h => h⟩
        have hc_in := (hcut_sep c).mem_support_of_cross wG (Or.inr hw_big) (Or.inr hv_sm)
        rw [Walk.support_map, List.mem_map] at hc_in
        obtain ⟨z, _, hzc⟩ := hc_in
        exact z.2 (Subtype.ext hzc)
      -- By minimality, `rad(G.induce S) ≤ r - 1`, giving `z ∈ S` with `e_S(z) ≤ r - 1` and `d_G(z, u) = r`!
      have hS_rad := hsub_cut_rad_lt S hS_ne hS_prop hS_conn ⟨⟨c, hcS⟩, hS_cut⟩
      have : Nonempty (S : Set α) := ⟨⟨c, hcS⟩⟩
      obtain ⟨z, hz_dist⟩ := (radius_toNat_le_iff (G.induce (S : Set α)) hS_conn (r - 1)).mp hS_rad
      have hz_G_le : ∀ x : α, x ≠ u → G.dist z.1 x ≤ r - 1 := by
        intro x hxu
        have hxS : x ∈ (S : Set α) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩)
        exact le_trans (induce_dist_ge G (S : Set α) z ⟨x, hxS⟩ (hS_conn z ⟨x, hxS⟩)) (hz_dist ⟨x, hxS⟩)
      have hzu_ge : r ≤ G.dist z.1 u := by
        obtain ⟨y, hy⟩ := exists_dist_ge_radius G hG z.1
        rw [← hr_def] at hy
        by_cases hyu : y = u
        · rwa [hyu] at hy
        · have := hz_G_le y hyu; omega
      have hzc_ge : r - 1 ≤ G.dist z.1 c := by
        have htri := dist_triangle_conn G hG z.1 c u
        have hd := dist_eq_one_of_adj G hadj_cu
        omega
      -- `z.1 ∉ C_small c` (otherwise `G.dist z.1 c ≤ r - 2`, contradicting `r - 1 ≤ G.dist z.1 c`!)
      have hz_not_sm : z.1 ∉ C_small c := fun hzs => by
        have := hC_small_dist_le c z.1 hzs
        rw [SimpleGraph.dist_comm] at this
        omega
      have hz_left : z.1 = c ∨ z.1 ∈ C_big c := by
        rcases (hcut_sep c).cover z.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hz_not_sm
      obtain ⟨v_sm, hv_sm⟩ := hC_small_ne c hc_cut
      have hv_ne_u : v_sm ≠ u := fun h => (hK_mem u).mp huK c hc_cut (h ▸ hv_sm)
      have hd_z_v : G.dist z.1 v_sm = G.dist z.1 c + G.dist c v_sm :=
        (hcut_sep c).dist_across hG hz_left (Or.inr hv_sm)
      have hcv_pos : 1 ≤ G.dist c v_sm := by
        have : G.dist c v_sm ≠ 0 := fun h0 => hv_sm.1.symm ((dist_eq_zero_iff_conn G hG c v_sm).mp h0)
        omega
      have hle_z_v := hz_G_le v_sm hv_ne_u
      omega
    have hK_all_cut : ∀ c ∈ K, IsCutVertex G c := by
      obtain ⟨c0, hc0K, hc0_cut⟩ := hex_K_cut
      intro c hcK
      obtain ⟨w⟩ := hK_conn ⟨c0, hc0K⟩ ⟨c, hcK⟩
      have aux : ∀ {a b : (K : Set α)} (p : (G.induce (K : Set α)).Walk a b),
          IsCutVertex G a.1 → IsCutVertex G b.1 := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons u v _ hadj p ih => intro ha; exact ih (hK_cut_adj u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) ha hadj)
      exact aux w hc0_cut
    -- Step 7: All pendant paths attached to `c ∈ K` have the SAME positive length `ℓ ≥ 1`!
    let plen : α → ℕ := fun c => (Set.toFinset (C_small c)).card
    have hplen_eq : ∀ c (hc : IsCutVertex G c),
        ∃ (p : G.Walk c (Finset.exists_max_image (Set.toFinset (C_small c)) (fun w => G.dist c w)
          (by simpa [Set.toFinset_nonempty] using hC_small_ne c hc)).choose),
          1 ≤ plen c ∧ plen c ≤ r - 2 ∧ p.length = plen c ∧
          p.length = G.dist c (p.getVert (plen c)) ∧
          (∀ x : α, x ∈ C_small c ↔ ∃ k, 1 ≤ k ∧ k ≤ plen c ∧ x = p.getVert k) ∧
          (∀ i j, i ≤ plen c → j ≤ plen c → (G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i)) ∧
          (∀ k, 1 ≤ k → k ≤ plen c → G.dist c (p.getVert k) = k) := by
      intro c hc
      obtain ⟨ℓ, p, hℓ1, hℓ2, hplen, hpdist, hpiff, hpadj, hpdistk⟩ := hpendant c hc
      -- Show `plen c = ℓ` (bijection between `Fin ℓ` and `C_small c` via `k ↦ p.getVert (k + 1)`)!
      have hcard_eq : plen c = ℓ := by
        let g : Fin ℓ → α := fun k => p.getVert (k.1 + 1)
        have hginj : Function.Injective g := by
          intro i j hij
          have hi := hpdistk (i.1 + 1) (by omega) (by omega)
          have hj := hpdistk (j.1 + 1) (by omega) (by omega)
          dsimp only [g] at hij
          rw [hij] at hi
          exact Fin.ext (by omega)
        have himg : Finset.univ.image g = Set.toFinset (C_small c) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset, hpiff, g]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k.1 + 1, by omega, by omega, rfl⟩
          · rintro ⟨k, hk1, hkℓ, rfl⟩; exact ⟨⟨k - 1, by omega⟩, by simp [show k - 1 + 1 = k by omega]⟩
        simp only [plen, ← himg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq]
      exact ⟨p, hℓ1, hℓ2, hplen, hpdist, hpiff, hpadj, hpdistk⟩
    have hplen_adj : ∀ c ∈ K, ∀ u ∈ K, G.Adj c u → plen c = plen u := by
      -- Prove `plen u ≤ plen c` by contradiction when `plen u < plen c`, then apply symmetrically!
      have hle_adj : ∀ c ∈ K, ∀ u ∈ K, G.Adj c u → plen c ≤ plen u := by
        intro c hcK u huK hadj_cu
        by_contra hgt
        push Not at hgt
        have hc_cut := hK_all_cut c hcK
        have hu_cut := hK_all_cut u huK
        have hcu_ne : c ≠ u := fun h => G.loopless.irrefl c (h ▸ hadj_cu)
        obtain ⟨pu, hpu1, hpu2, hpulen, hpudist, hpuiff, hpuadj, hpudistk⟩ := hplen_eq u hu_cut
        obtain ⟨pc, hpc1, hpc2, hpclen, hpcdist, hpciff, hpcadj, hpcdistk⟩ := hplen_eq c hc_cut
        let vu : α := pu.getVert (plen u)
        let vc : α := pc.getVert (plen c)
        have hvu_sm : vu ∈ C_small u := (hpuiff vu).mpr ⟨plen u, hpu1, le_rfl, rfl⟩
        have hvc_sm : vc ∈ C_small c := (hpciff vc).mpr ⟨plen c, hpc1, le_rfl, rfl⟩
        -- `vu` is a leaf of `G` with unique neighbor `pu.getVert (plen u - 1)`!
        let prev_u : α := pu.getVert (plen u - 1)
        have hvu_ne_prev : vu ≠ prev_u := by
          intro h
          have h1 : G.dist u vu = plen u := hpudistk (plen u) hpu1 le_rfl
          have h2 : G.dist u prev_u = plen u - 1 := by
            by_cases h1u : plen u = 1
            · simp [prev_u, h1u, Walk.getVert_zero]
            · exact hpudistk (plen u - 1) (by omega) (by omega)
          rw [h] at h1; omega
        have hvu_leaf : ∀ x : α, G.Adj vu x → x = prev_u := by
          intro x hadj
          -- `x` must be in `insert u (C_small u)` (since `vu ∈ C_small u` has no edges to `C_big u`)
          have hx_in : x ∈ insert u (C_small u) := by
            rcases (hcut_sep u).cover x with hxu | hxb | hxs
            · exact Set.mem_insert_iff.mpr (Or.inl hxu)
            · exact absurd hadj.symm ((hcut_sep u).no_adj x hxb vu hvu_sm)
            · exact Set.mem_insert_of_mem u hxs
          rcases Set.mem_insert_iff.mp hx_in with hxu | hxs
          · rw [hxu] at hadj ⊢
            have h0 : pu.getVert 0 = u := Walk.getVert_zero pu
            rw [← h0] at hadj
            rcases (hpuadj (plen u) 0 le_rfl (Nat.zero_le _)).mp hadj with h1 | h2 <;> [omega; skip]
            have : plen u = 1 := by omega
            simp only [prev_u, this, Nat.sub_self, Walk.getVert_zero]
          · obtain ⟨k, hk1, hkℓ, rfl⟩ := (hpuiff x).mp hxs
            rcases (hpuadj (plen u) k le_rfl hkℓ).mp hadj with h1 | h2 <;> [omega; skip]
            have : k = plen u - 1 := by omega
            simp only [prev_u, this]
        -- Delete `vu`: `S = univ.erase vu` is connected and STILL has cut vertex `c`!
        let S : Finset α := Finset.univ.erase vu
        have hS_eq : (S : Set α) = {vu}ᶜ := by ext x; simp [S]
        have hvu_ne_c : vu ≠ c := fun h => (hK_mem c).mp hcK u hu_cut (h ▸ hvu_sm)
        have hvu_ne_vc : vu ≠ vc := fun h =>
          Set.disjoint_left.mp (hsmall_disj_K u huK c hcK hu_cut hc_cut hcu_ne.symm) hvu_sm (h ▸ hvc_sm)
        have hcS : c ∈ S := Finset.mem_erase.mpr ⟨hvu_ne_c.symm, Finset.mem_univ c⟩
        have hvcS : vc ∈ S := Finset.mem_erase.mpr ⟨hvu_ne_vc.symm, Finset.mem_univ vc⟩
        have hS_ne : S.Nonempty := ⟨c, hcS⟩
        have hS_prop : S ≠ Finset.univ := fun h => (Finset.mem_erase.mp (h ▸ Finset.mem_univ vu)).1 rfl
        have ⟨hS_conn', hS_dist'⟩ := delete_leaf_connected hG hvu_ne_prev hvu_leaf
        have hS_conn : (G.induce (S : Set α)).Connected := by rw [hS_eq]; exact hS_conn'
        -- `c` is a cut vertex of `G.induce S` (separates `u` from `vc`)!
        have huS : u ∈ S := Finset.mem_erase.mpr ⟨hvu_sm.1.symm, Finset.mem_univ u⟩
        have hS_cut : IsCutVertex (G.induce (S : Set α)) ⟨c, hcS⟩ := by
          intro hdel_conn
          have hu_big_c : u ∈ C_big c := by
            rcases (hcut_sep c).cover u with h | h | h
            · exact absurd h.symm hcu_ne
            · exact h
            · exact absurd h ((hK_mem u).mp huK c hc_cut)
          obtain ⟨walk_del⟩ := hdel_conn
            ⟨⟨u, huS⟩, fun h => hcu_ne.symm (congrArg Subtype.val h)⟩
            ⟨⟨vc, hvcS⟩, fun h => hvc_sm.1 (congrArg Subtype.val h)⟩
          let wG : G.Walk u vc := walk_del.map ⟨fun z => z.1.1, fun h => h⟩
          have hc_in := (hcut_sep c).mem_support_of_cross wG (Or.inr hu_big_c) (Or.inr hvc_sm)
          rw [Walk.support_map, List.mem_map] at hc_in
          obtain ⟨z, _, hzc⟩ := hc_in
          exact z.2 (Subtype.ext hzc)
        -- By minimality, `rad(G.induce S) ≤ r - 1`, giving `z ∈ S` with `∀ x ≠ vu, G.dist z.1 x ≤ r - 1` and `G.dist z.1 vu = r`!
        have hS_rad := hsub_cut_rad_lt S hS_ne hS_prop hS_conn ⟨⟨c, hcS⟩, hS_cut⟩
        have : Nonempty (S : Set α) := ⟨⟨c, hcS⟩⟩
        obtain ⟨z, hz_dist⟩ := (radius_toNat_le_iff (G.induce (S : Set α)) hS_conn (r - 1)).mp hS_rad
        have hz_G_le : ∀ x : α, x ≠ vu → G.dist z.1 x ≤ r - 1 := by
          intro x hxv
          have hxS : x ∈ (S : Set α) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩)
          exact le_trans (induce_dist_ge G (S : Set α) z ⟨x, hxS⟩ (hS_conn z ⟨x, hxS⟩)) (hz_dist ⟨x, hxS⟩)
        have hz_vu_ge : r ≤ G.dist z.1 vu := by
          obtain ⟨y, hy⟩ := exists_dist_ge_radius G hG z.1
          rw [← hr_def] at hy
          by_cases hyv : y = vu
          · rwa [hyv] at hy
          · have := hz_G_le y hyv; omega
        -- Show `z.1 ∈ K`! (If `z.1 ∈ C_small c'` for some `c' ∈ K`, then `c'` has eccentricity ≤ r - 1 in `G`, contradicting `rad(G) = r`!)
        have hz_in_K : z.1 ∈ K := by
          by_contra hznot
          obtain ⟨c', hc'K, hc'_cut, hzc'⟩ := hnotK_attach z.1 hznot
          have hc'_ecc : ∀ y : α, G.dist c' y ≤ r - 1 := by
            intro y
            by_cases hy_sm : y ∈ C_small c'
            · have := hC_small_dist_le c' y hy_sm; omega
            · have hy_left : y = c' ∨ y ∈ C_big c' := by
                rcases (hcut_sep c').cover y with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd h hy_sm
              have hd_zy := (hcut_sep c').symm.dist_across hG (Or.inr hzc') hy_left
              have hzc'_pos : 1 ≤ G.dist z.1 c' := by
                have : G.dist z.1 c' ≠ 0 := fun h0 => hzc'.1 ((dist_eq_zero_iff_conn G hG z.1 c').mp h0)
                omega
              by_cases hyv : y = vu
              · subst hyv
                have hzu_le : G.dist z.1 vu ≤ r := by
                  have htri := dist_triangle_conn G hG z.1 prev_u vu
                  have hprev_ne : prev_u ≠ vu := hvu_ne_prev.symm
                  have h1 := hz_G_le prev_u hprev_ne
                  have h2 : G.dist prev_u vu = 1 := dist_eq_one_of_adj G ((hpuadj (plen u - 1) (plen u) (by omega) le_rfl).mpr (Or.inl (by omega)))
                  omega
                omega
              · have := hz_G_le y hyv; omega
          have := (radius_toNat_le_iff G hG (r - 1)).mpr ⟨c', hc'_ecc⟩
          omega
        -- Since `z.1 ∈ K`: `G.dist z.1 vu = G.dist z.1 u + plen u` and `G.dist z.1 vc = G.dist z.1 c + plen c`!
        have hz_left_u : z.1 = u ∨ z.1 ∈ C_big u := by
          rcases (hcut_sep u).cover z.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h ((hK_mem z.1).mp hz_in_K u hu_cut)
        have hz_left_c : z.1 = c ∨ z.1 ∈ C_big c := by
          rcases (hcut_sep c).cover z.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h ((hK_mem z.1).mp hz_in_K c hc_cut)
        have hd_z_vu := (hcut_sep u).dist_across hG hz_left_u (Or.inr hvu_sm)
        have hd_z_vc := (hcut_sep c).dist_across hG hz_left_c (Or.inr hvc_sm)
        have hd_u_vu : G.dist u vu = plen u := hpudistk (plen u) hpu1 le_rfl
        have hd_c_vc : G.dist c vc = plen c := hpcdistk (plen c) hpc1 le_rfl
        have htri_cu := dist_triangle_conn G hG z.1 c u
        have hd_cu := dist_eq_one_of_adj G hadj_cu
        have hle_z_vc := hz_G_le vc hvu_ne_vc.symm
        omega
      intro c hcK u huK hadj_cu
      exact le_antisymm (hle_adj c hcK u huK hadj_cu) (hle_adj u huK c hcK hadj_cu.symm)
    -- Therefore all `c ∈ K` have the exact same `plen c = ℓ ≥ 1`!
    obtain ⟨c0, hc0K⟩ := hK_ne
    set ℓ : ℕ := plen c0 with hℓ_def
    have hplen_const : ∀ c ∈ K, plen c = ℓ := by
      intro c hcK
      obtain ⟨w⟩ := hK_conn ⟨c0, hc0K⟩ ⟨c, hcK⟩
      have aux : ∀ {a b : (K : Set α)} (p : (G.induce (K : Set α)).Walk a b),
          plen a.1 = plen b.1 := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons u v _ hadj p ih => exact (hplen_adj u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) hadj).trans ih
      exact (aux w).symm
    have hℓ_pos : 1 ≤ ℓ := by
      obtain ⟨_, h1, _⟩ := hplen_eq c0 (hK_all_cut c0 hc0K)
      exact h1
    -- Step 8: Finale! `r ≤ rad(K) + ℓ`, and attaching pendant paths to a large induced tree `T_K` of `K` gives `≥ 2 * r`!
    have : Nonempty (K : Set α) := ⟨⟨c0, hc0K⟩⟩
    set rK : ℕ := (G.induce (K : Set α)).radius.toNat with hrK_def
    have hr_le_rK_add : r ≤ rK + ℓ := by
      obtain ⟨zK, hzK⟩ := (radius_toNat_le_iff (G.induce (K : Set α)) hK_conn rK).mp le_rfl
      have hall : ∀ y : α, G.dist zK.1 y ≤ rK + ℓ := by
        intro y
        by_cases hyK : y ∈ K
        · have := hzK ⟨y, hyK⟩
          rw [hK_dist] at this
          dsimp only at this
          omega
        · obtain ⟨c, hcK, hc_cut, hy_sm⟩ := hnotK_attach y hyK
          obtain ⟨pc, _, _, _, _, hpciff, _, hpcdistk⟩ := hplen_eq c hc_cut
          obtain ⟨k, hk1, hkℓ, rfl⟩ := (hpciff y).mp hy_sm
          have hd_cy : G.dist c (pc.getVert k) = k := hpcdistk k hk1 hkℓ
          have htri := dist_triangle_conn G hG zK.1 c (pc.getVert k)
          have hzc := hzK ⟨c, hcK⟩
          rw [hK_dist] at hzc
          dsimp only at hzc
          have hpc_eq := hplen_const c hcK
          omega
      exact (radius_toNat_le_iff G hG (rK + ℓ)).mpr ⟨zK.1, hall⟩
    -- Pick a maximum induced tree `T_K` of `G.induce K`!
    obtain ⟨tK, htK_card, htK_tree⟩ := exists_max_induced_tree (G.induce (K : Set α))
    have htK_ge_chung : 2 * rK - 1 ≤ tK.card := by
      rw [htK_card]
      exact chung_tree_bound (Fintype.card (K : Set α)) (G.induce (K : Set α)) rfl hK_conn
    have htK_ge_two : 2 ≤ tK.card := by
      rw [htK_card]
      -- Since `|K| ≥ 3` and `K` is connected, `K` has an edge, giving an induced tree of size 2!
      have hex_ne : ∃ c1 ∈ K, c1 ≠ c0 := by
        have : (K.erase c0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc0K]; omega)
        obtain ⟨c1, hc1⟩ := this
        exact ⟨c1, (Finset.mem_erase.mp hc1).2, (Finset.mem_erase.mp hc1).1⟩
      obtain ⟨c1, hc1K, hc1_ne⟩ := hex_ne
      obtain ⟨p, hp⟩ := hK_conn.exists_walk_length_eq_dist ⟨c0, hc0K⟩ ⟨c1, hc1K⟩
      have hpos : 1 ≤ p.length := by
        have hne : (G.induce (K : Set α)).dist ⟨c0, hc0K⟩ ⟨c1, hc1K⟩ ≠ 0 :=
          fun h0 => hc1_ne (congrArg Subtype.val ((dist_eq_zero_iff_conn _ hK_conn ⟨c0, hc0K⟩ ⟨c1, hc1K⟩).mp h0)).symm
        omega
      have := shortest_walk_le_tree (G.induce (K : Set α)) hK_conn p hp
      omega
    -- Map `tK` to `TK : Finset α` with `TK ⊆ K` and `(G.induce TK).IsTree`
    let TK : Finset α := tK.map (Function.Embedding.subtype _)
    have hTK_card : TK.card = tK.card := Finset.card_map _
    have hTK_sub : TK ⊆ K := by
      intro x hx
      simp only [TK, Finset.mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have hTK_tree : (G.induce (TK : Set α)).IsTree := by
      let e : (tK : Set (K : Set α)) ≃ (TK : Set α) :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
          invFun := fun y =>
            have hy : ∃ z ∈ tK, z.1 = y.1 := by
              obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
              exact ⟨z, hz, hzeq⟩
            ⟨⟨y.1, by obtain ⟨z, _, hz⟩ := hy; rw [← hz]; exact z.2⟩, by
              obtain ⟨z, hz, hzeq⟩ := hy
              have : (⟨y.1, by rw [← hzeq]; exact z.2⟩ : (K : Set α)) = z := Subtype.ext hzeq.symm
              rw [Finset.mem_coe, this]; exact hz⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      let iso : ((G.induce (K : Set α)).induce (tK : Set (K : Set α))) ≃g (G.induce (TK : Set α)) :=
        { toEquiv := e, map_rel_iff' := Iff.rfl }
      rw [SimpleGraph.isTree_iff] at htK_tree ⊢
      exact ⟨iso.connected_iff.mp htK_tree.1, iso.isAcyclic_iff.mp htK_tree.2⟩
    -- Inductively attach the pendant path `C_small c` for each `c ∈ TK`!
    have hattach_all : ∀ (U : Finset α), U ⊆ TK →
        ∃ S : Finset α, (G.induce (S : Set α)).IsTree ∧
          S.card = TK.card + U.card * ℓ ∧
          TK ⊆ S ∧
          ∀ x ∈ S, x ∈ TK ∨ ∃ c ∈ U, x ∈ C_small c := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨TK, hTK_tree, by simp, subset_rfl, fun x hx => Or.inl hx⟩
      | @insert c U hcU ih =>
        intro hsub
        have hcTK : c ∈ TK := hsub (Finset.mem_insert_self c U)
        have hcK : c ∈ K := hTK_sub hcTK
        have hc_cut : IsCutVertex G c := hK_all_cut c hcK
        have hU_sub : U ⊆ TK := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        obtain ⟨S, hS_tree, hS_card, hTK_S, hS_mem⟩ := ih hU_sub
        obtain ⟨pc, _, _, hpclen, _, hpciff, hpcadj, hpcdistk⟩ := hplen_eq c hc_cut
        have hpc_len_ℓ : pc.length = ℓ := by rw [hpclen, hplen_const c hcK]
        let f : Fin (ℓ + 1) → α := fun i => pc.getVert i.1
        have hf_disj : ∀ i : Fin (ℓ + 1), 0 < i.1 → f i ∉ S := by
          intro i hi hmem
          have hfi_sm : f i ∈ C_small c := (hpciff (f i)).mpr ⟨i.1, hi, by rw [hplen_const c hcK]; omega, rfl⟩
          rcases hS_mem (f i) hmem with hTK_m | ⟨c', hc'U, hsm'⟩
          · exact (hK_mem (f i)).mp (hTK_sub hTK_m) c hc_cut hfi_sm
          · have hne : c ≠ c' := fun h => hcU (h ▸ hc'U)
            exact Set.disjoint_left.mp (hsmall_disj_K c hcK c' (hTK_sub (hU_sub hc'U)) hc_cut (hK_all_cut c' (hTK_sub (hU_sub hc'U))) hne)
              hfi_sm hsm'
        have hf_inj : Function.Injective f := by
          intro i j hij
          -- Use `hpcdistk` for `> 0` and `Walk.getVert_zero` for `= 0`!
          by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
          · exact Fin.ext (by omega)
          · exfalso
            have hf0 : f i = c := by simp [f, hi0, Walk.getVert_zero]
            have hfj := (hpciff (f j)).mpr ⟨j.1, by omega, by rw [hplen_const c hcK]; omega, rfl⟩
            exact hfj.1 (hij.symm.trans hf0)
          · exfalso
            have hf0 : f j = c := by simp [f, hj0, Walk.getVert_zero]
            have hfi := (hpciff (f i)).mpr ⟨i.1, by omega, by rw [hplen_const c hcK]; omega, rfl⟩
            exact hfi.1 (hij.trans hf0)
          · have hdi := hpcdistk i.1 (by omega) (by rw [hplen_const c hcK]; omega)
            have hdj := hpcdistk j.1 (by omega) (by rw [hplen_const c hcK]; omega)
            dsimp only [f] at hij; rw [hij] at hdi
            exact Fin.ext (by omega)
        have hf_step : ∀ i : Fin ℓ, G.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩) := fun i =>
          (hpcadj i.1 (i.1 + 1) (by rw [hplen_const c hcK]; omega) (by rw [hplen_const c hcK]; omega)).mpr (Or.inl rfl)
        have hf_only : ∀ i : Fin (ℓ + 1), 0 < i.1 → ∀ x ∈ S, G.Adj (f i) x → i.1 = 1 ∧ x = c := by
          intro i hi x hxS hadj
          have hfi_sm : f i ∈ C_small c := (hpciff (f i)).mpr ⟨i.1, hi, by rw [hplen_const c hcK]; omega, rfl⟩
          -- `x` cannot be in `C_small c` (since `S` is disjoint from `C_small c`!) and cannot be in `C_big c` (since `f i ∈ C_small c`!)
          have hx_not_sm : x ∉ C_small c := by
            intro hxs
            rcases hS_mem x hxS with hTK_m | ⟨c', hc'U, hsm'⟩
            · exact (hK_mem x).mp (hTK_sub hTK_m) c hc_cut hxs
            · have hne : c ≠ c' := fun h => hcU (h ▸ hc'U)
              exact Set.disjoint_left.mp (hsmall_disj_K c hcK c' (hTK_sub (hU_sub hc'U)) hc_cut (hK_all_cut c' (hTK_sub (hU_sub hc'U))) hne)
                hxs hsm'
          have hxc : x = c := by
            rcases (hcut_sep c).cover x with h | hxb | hxs
            · exact h
            · exact absurd hadj.symm ((hcut_sep c).no_adj x hxb (f i) hfi_sm)
            · exact absurd hxs hx_not_sm
          subst x
          have h0 : pc.getVert 0 = c := Walk.getVert_zero pc
          rw [← h0] at hadj
          rcases (hpcadj i.1 0 (by rw [hplen_const c hcK]; omega) (Nat.zero_le _)).mp hadj with h1 | h2 <;> [omega; skip]
          exact ⟨by omega, rfl⟩
        have hf_nochord : ∀ i j : Fin (ℓ + 1), i.1 + 1 < j.1 → ¬ G.Adj (f i) (f j) := by
          intro i j hij hadj
          rcases (hpcadj i.1 j.1 (by rw [hplen_const c hcK]; omega) (by rw [hplen_const c hcK]; omega)).mp hadj with h1 | h2 <;> omega
        obtain ⟨hnew_tree, hnew_card⟩ := attach_pendant_path_isTree G hS_tree (hTK_S hcTK) f
          (Walk.getVert_zero pc) hf_disj hf_inj hf_step hf_only hf_nochord
        refine ⟨S ∪ Finset.univ.image f, hnew_tree, ?_, Finset.Subset.trans hTK_S Finset.subset_union_left, ?_⟩
        · rw [hnew_card, hS_card, Finset.card_insert_of_notMem hcU]
          ring
        · intro x hx
          rcases Finset.mem_union.mp hx with hxS | hxf
          · rcases hS_mem x hxS with h1 | ⟨c', hc'U, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨c', Finset.mem_insert_of_mem hc'U, h2⟩
          · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hxf
            obtain ⟨i, rfl⟩ := hxf
            by_cases hi0 : i.1 = 0
            · left; simp [f, hi0, Walk.getVert_zero, hcTK]
            · right; exact ⟨c, Finset.mem_insert_self c U,
                (hpciff (f i)).mpr ⟨i.1, by omega, by rw [hplen_const c hcK]; omega, rfl⟩⟩
    obtain ⟨S_final, hS_final_tree, hS_final_card, _, _⟩ := hattach_all TK subset_rfl
    have htree_ge : TK.card + TK.card * ℓ ≤ largestInducedTreeSize G := by
      rw [← hS_final_card]
      exact card_le_largestInducedTreeSize G hS_final_tree
    -- Arithmetic contradiction: `TK.card * (ℓ + 1) ≥ 2 * (rK + ℓ) ≥ 2 * r > largestInducedTreeSize G`!
    have hfinal_ineq : 2 * r ≤ TK.card + TK.card * ℓ := by
      have h1 : 2 * r ≤ 2 * (rK + ℓ) := by omega
      have h2 : 2 * (rK + ℓ) ≤ TK.card + TK.card * ℓ := by
        by_cases hrK1 : rK ≤ 1
        · nlinarith [htK_ge_two, hTK_card, hℓ_pos]
        · have hrK2 : 2 ≤ rK := by omega
          have hTK_ge : 2 * rK ≤ TK.card + 1 := by omega
          nlinarith [hrK2, hTK_ge, hℓ_pos]
      omega
    omega

end Section3

section Section4

/-- Proof of Written on the Wall II, Conjecture 84 (`CS-F-GRPH-0081`). -/
theorem wowii_conjecture_84 : Boundless.Problems.FC.WowiiConjecture84.Goal := by
  intro α _ _ _ G _ hG hpos
  by_cases hd2 : 2 ≤ G.minDegree
  · exact minDegree_ge_two_case G hG hd2
  · have hd1 : G.minDegree = 1 := by omega
    rw [hd1]
    simp only [Nat.cast_one, div_one]
    have hgoal : 2 * G.radius.toNat ≤ largestInducedTreeSize G := by
      by_cases hr : G.radius.toNat ≤ 1
      · interval_cases hr_val : G.radius.toNat
        · exact Nat.zero_le _
        · obtain ⟨u⟩ := ‹Nontrivial α›.to_nonempty
          obtain ⟨v, hv⟩ := exists_dist_ge_radius G hG u
          rw [hr_val] at hv
          obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
          have := shortest_walk_le_tree G hG p hp
          omega
      · push Not at hr
        -- Since `G.minDegree = 1` and `G.radius.toNat ≥ 2`, `G` has a leaf whose unique neighbor is a cut vertex!
        obtain ⟨v, hv_deg⟩ := G.exists_minimal_degree_vertex
        have hv_deg1 : G.degree v = 1 := by omega
        obtain ⟨c, hc_mem⟩ := Finset.card_eq_one.mp (show (G.neighborFinset v).card = 1 by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv_deg1)
        have hvc_adj : G.Adj v c := by
          have : c ∈ G.neighborFinset v := by rw [hc_mem]; exact Finset.mem_singleton_self c
          exact (SimpleGraph.mem_neighborFinset G v c).mp this
        have hvc_uniq : ∀ x : α, G.Adj v x → x = c := by
          intro x hadj
          have : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr hadj
          rw [hc_mem, Finset.mem_singleton] at this
          exact this
        -- Show `c` is a cut vertex of `G`: since `rad(G) ≥ 2`, `∃ w, 2 ≤ G.dist c w`, so `w ≠ c, w ≠ v`!
        have hc_cut : IsCutVertex G c := by
          intro hdel_conn
          obtain ⟨w, hw⟩ := exists_dist_ge_radius G hG c
          have hwc : w ≠ c := by
            intro h; rw [h, SimpleGraph.dist_self] at hw; omega
          have hwv : w ≠ v := by
            intro h; rw [h, dist_eq_one_of_adj G hvc_adj.symm] at hw; omega
          have hvc_ne : v ≠ c := fun h => G.loopless.irrefl c (h ▸ hvc_adj)
          obtain ⟨p⟩ := hdel_conn ⟨v, hvc_ne⟩ ⟨w, hwc⟩
          cases p with
          | nil => exact hwv rfl
          | @cons _ u _ hadj _ =>
            have hu_eq : u.1 = c := hvc_uniq u.1 hadj
            exact u.2 hu_eq
        exact cut_vertex_tree_ge_two_rad (Fintype.card α) G rfl hG ⟨c, hc_cut⟩
    exact_mod_cast hgoal

end Section4

end Wowii84Proof

theorem BR.solution : Boundless.Problems.FC.WowiiConjecture84.Goal :=
  Wowii84Proof.wowii_conjecture_84

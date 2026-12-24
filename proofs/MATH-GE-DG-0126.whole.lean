import Boundless.Problems.Curated.DoesTheChordalGraphPolytopeSatisfyTheRhom
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MATH-GE-DG-0126: refutation of the rhombus criterion for the chordal graph polytope

Conjecture 3.4 of arXiv:2305.05275 states that every pair of vertices of the chordal graph polytope
is an edge or has witnesses.  It fails for seven vertices.  On the vertex set `{0, ..., 6}` take

* `G` with maximal cliques `04, 15, 246, 356`,
* `H` with maximal cliques `016, 025, 134`.

Both graphs are chordal and they have no edge in common.

* **Not an edge.**  The chordal graphs `K₁`, `K₂`, `K₃` with maximal cliques `016, 246, 356`, then
  `04, 15, 246, 134`, then `04, 15, 356, 025` satisfy `c(K₁) + c(K₂) + c(K₃) = 2 c(G) + c(H)`.  A
  linear functional that is maximal exactly on the segment `[c(G), c(H)]` would be maximal at
  `c(K₁)`, but `c(K₁)` is not on the segment.
* **No witnesses.**  Suppose `c(G) + c(H) = c(X) + c(Y)` with `X`, `Y` chordal.  Each of the seven
  maximal cliques listed above lies in exactly one of `X`, `Y`, no other triangle occurs, and a
  4-cycle in `X` or `Y` has a diagonal.  If `016` lies in `X`, a short case distinction forces
  `Y = G` and `X = H`.
-/

namespace BR.DG0126

open SimpleGraph Boundless.Problems.Curated.ChordalGraphPolytopeRhombus

/-! ### Chordality from an elimination order -/

/-- A graph with a perfect elimination order is chordal. -/
lemma isChordal_of_rank {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → ℕ)
    (hr : Function.Injective r)
    (h : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → r v < r a → r v < r b → G.Adj a b) :
    IsChordal G := by
  classical
  intro v c hc hlen
  obtain ⟨m, hm, hmin⟩ := c.support.toFinset.exists_min_image r ⟨v, by simp⟩
  have hm' : m ∈ c.support := by simpa using hm
  have hmin' : ∀ x ∈ c.support, x ≠ m → r m < r x := fun x hx hne =>
    lt_of_le_of_ne (hmin x (by simpa using hx)) (fun he => hne (hr he).symm)
  have hdc : (c.rotate m hm').IsCycle := hc.rotate hm'
  have hdl : 4 ≤ (c.rotate m hm').length := by rw [Walk.length_rotate]; exact hlen
  have hsup : ∀ x ∈ (c.rotate m hm').support, x ∈ c.support := fun x hx =>
    (Walk.mem_support_rotate_iff c m hm').mp hx
  have hedge : ∀ e, e ∈ c.edges → e ∈ (c.rotate m hm').edges := fun e he =>
    (Walk.rotate_edges c m hm').mem_iff.mpr he
  generalize c.rotate m hm' = d at hdc hdl hsup hedge
  have hnil : ¬ d.Nil := hdc.not_nil
  have h1 : G.Adj m d.snd := d.adj_snd hnil
  have h2 : G.Adj d.penultimate m := d.adj_penultimate hnil
  have hs1 : d.snd ∈ d.support := d.getVert_mem_support 1
  have hs2 : d.penultimate ∈ d.support := d.getVert_mem_support _
  have hadj : G.Adj d.snd d.penultimate := h m _ _ h1 h2.symm hdc.snd_ne_penultimate
    (hmin' _ (hsup _ hs1) h1.ne') (hmin' _ (hsup _ hs2) h2.ne)
  refine ⟨s(d.snd, d.penultimate), ?_⟩
  rw [Walk.isChord_sym2Mk]
  refine ⟨hadj, fun he => ?_, hsup _ hs1, hsup _ hs2⟩
  obtain ⟨i, hi, hie⟩ := (d.mk_mem_edges_iff_exists).mp (hedge _ he)
  have inj := hdc.getVert_injOn
  have key : ∀ a b, 1 ≤ a → a ≤ d.length → 1 ≤ b → b ≤ d.length →
      d.getVert a = d.getVert b → a = b := fun a b ha ha' hb hb' hab =>
    inj ⟨ha, ha'⟩ ⟨hb, hb'⟩ hab
  have hsnd : d.snd = d.getVert 1 := rfl
  have hpen : d.penultimate = d.getVert (d.length - 1) := rfl
  rw [Sym2.eq_iff] at hie
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [Walk.getVert_zero] at hie
    rcases hie with ⟨h', -⟩ | ⟨h', -⟩
    · exact h1.ne h'
    · exact h2.ne h'.symm
  rcases hie with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [hsnd] at h3
    rw [hpen] at h4
    have := key _ _ (by omega) (by omega) (by omega) (by omega) h3
    have := key _ _ (by omega) (by omega) (by omega) (by omega) h4
    omega
  · rw [hpen] at h3
    rw [hsnd] at h4
    have := key _ _ (by omega) (by omega) (by omega) (by omega) h3
    have := key _ _ (by omega) (by omega) (by omega) (by omega) h4
    omega

/-- In a chordal graph every 4-cycle has a diagonal. -/
lemma diagonal {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsChordal G) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : G.Adj a c ∨ G.Adj b d := by
  have hcyc : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    simp [hab.ne, hab.ne', hbc.ne, hcd.ne, hda.ne, hda.ne', hac, hac.symm, hbd]
  obtain ⟨e, he⟩ := hG a _ hcyc (by simp)
  induction e with
  | _ x y =>
    rw [Walk.isChord_sym2Mk] at he
    obtain ⟨hxy, hne, hx, hy⟩ := he
    simp only [Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hne hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hxy.ne
        | exact Or.inl hxy
        | exact Or.inl hxy.symm
        | exact Or.inr hxy
        | exact Or.inr hxy.symm
        | (exfalso; exact hne (by simp [Sym2.eq_swap]))

/-! ### The five graphs -/

/-- The graph on `Fin 7` with a given list of edges. -/
def ofEdges (L : List (Fin 7 × Fin 7)) : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (L : List (Fin 7 × Fin 7)) : DecidableRel (ofEdges L).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)))

lemma ofEdges_le {L : List (Fin 7 × Fin 7)} {X : SimpleGraph (Fin 7)}
    (h : ∀ e ∈ L, X.Adj e.1 e.2) : ofEdges L ≤ X := by
  intro u v huv
  rcases huv.2 with h' | h'
  · exact h _ h'
  · exact (h _ h').symm

/-- Cliques `04, 15, 246, 356`. -/
def eG : List (Fin 7 × Fin 7) := [(0, 4), (1, 5), (2, 4), (2, 6), (4, 6), (3, 5), (3, 6), (5, 6)]

/-- Cliques `016, 025, 134`. -/
def eH : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 6), (1, 6), (0, 2), (0, 5), (2, 5), (1, 3), (1, 4), (3, 4)]

/-- Cliques `016, 246, 356`. -/
def eK₁ : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 6), (1, 6), (2, 4), (2, 6), (4, 6), (3, 5), (3, 6), (5, 6)]

/-- Cliques `04, 15, 246, 134`. -/
def eK₂ : List (Fin 7 × Fin 7) :=
  [(0, 4), (1, 5), (2, 4), (2, 6), (4, 6), (1, 3), (1, 4), (3, 4)]

/-- Cliques `04, 15, 356, 025`. -/
def eK₃ : List (Fin 7 × Fin 7) :=
  [(0, 4), (1, 5), (3, 5), (3, 6), (5, 6), (0, 2), (0, 5), (2, 5)]

lemma chordal_G : IsChordal (ofEdges eG) :=
  isChordal_of_rank _ ![0, 1, 2, 4, 3, 5, 6] (by decide) (by decide)

lemma chordal_H : IsChordal (ofEdges eH) :=
  isChordal_of_rank _ ![5, 6, 0, 2, 3, 1, 4] (by decide) (by decide)

lemma chordal_K₁ : IsChordal (ofEdges eK₁) :=
  isChordal_of_rank _ ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)

lemma chordal_K₂ : IsChordal (ofEdges eK₂) :=
  isChordal_of_rank _ ![0, 5, 2, 4, 6, 1, 3] (by decide) (by decide)

lemma chordal_K₃ : IsChordal (ofEdges eK₃) :=
  isChordal_of_rank _ ![5, 1, 4, 2, 0, 6, 3] (by decide) (by decide)

lemma G_ne_H : ofEdges eG ≠ ofEdges eH := by
  intro h
  have : (ofEdges eH).Adj 0 4 := h ▸ (by decide : (ofEdges eG).Adj 0 4)
  exact absurd this (by decide)

/-! ### Characteristic imsets -/

/-- The characteristic imset with values in `ℕ`. -/
def cnt (L : List (Fin 7 × Fin 7)) (S : Finset (Fin 7)) : ℕ :=
  if 2 ≤ S.card ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (ofEdges L).Adj a b then 1 else 0

lemma imset_ofEdges (L : List (Fin 7 × Fin 7)) (S : Finset (Fin 7)) :
    imset (ofEdges L) S = (cnt L S : ℝ) := by
  unfold imset cnt
  split_ifs <;> simp

/-- The three-term identity. -/
lemma cnt_identity : ∀ S : Finset (Fin 7),
    cnt eK₁ S + cnt eK₂ S + cnt eK₃ S = cnt eG S + cnt eG S + cnt eH S := by
  decide +kernel

lemma imset_identity : imset (ofEdges eK₁) + imset (ofEdges eK₂) + imset (ofEdges eK₃) =
    imset (ofEdges eG) + imset (ofEdges eG) + imset (ofEdges eH) := by
  funext S
  simp only [Pi.add_apply, imset_ofEdges]
  exact_mod_cast cnt_identity S

lemma imset_mem {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsChordal G) :
    imset G ∈ chordalPolytope n :=
  subset_convexHull ℝ _ ⟨G, h, rfl⟩

/-- The segment `[c(G), c(H)]` does not contain `c(K₁)`. -/
lemma K₁_notMem : imset (ofEdges eK₁) ∉
    convexHull ℝ {imset (ofEdges eG), imset (ofEdges eH)} := by
  rw [convexHull_pair]
  rintro ⟨a, b, -, -, hab, h⟩
  have h1 := congrFun h {2, 4, 6}
  have h2 := congrFun h {0, 1, 6}
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, imset_ofEdges] at h1 h2
  rw [show cnt eG {2, 4, 6} = 1 by decide, show cnt eH {2, 4, 6} = 0 by decide,
    show cnt eK₁ {2, 4, 6} = 1 by decide] at h1
  rw [show cnt eG {0, 1, 6} = 0 by decide, show cnt eH {0, 1, 6} = 1 by decide,
    show cnt eK₁ {0, 1, 6} = 1 by decide] at h2
  norm_num at h1 h2
  linarith

/-- The pair `G, H` is not an edge of the polytope. -/
theorem not_isEdge :
    ¬ IsEdge (chordalPolytope 7) (imset (ofEdges eG)) (imset (ofEdges eH)) := by
  intro h
  obtain ⟨l, hl⟩ := h ⟨imset (ofEdges eG), subset_convexHull ℝ _ (by simp)⟩
  have hG : imset (ofEdges eG) ∈ convexHull ℝ {imset (ofEdges eG), imset (ofEdges eH)} :=
    subset_convexHull ℝ _ (by simp)
  have hH : imset (ofEdges eH) ∈ convexHull ℝ {imset (ofEdges eG), imset (ofEdges eH)} :=
    subset_convexHull ℝ _ (by simp)
  rw [hl] at hG hH
  apply K₁_notMem
  rw [hl]
  refine ⟨imset_mem chordal_K₁, fun y hy => ?_⟩
  have h2 := hG.2 _ (imset_mem chordal_K₂)
  have h3 := hG.2 _ (imset_mem chordal_K₃)
  have h4 := hG.2 y hy
  have h5 := hH.2 _ hG.1
  have h6 := congrArg l imset_identity
  simp only [map_add] at h6
  linarith

/-! ### No witnesses -/

section Witness

variable {X Y : SimpleGraph (Fin 7)}

lemma imset_eq_one {S : Finset (Fin 7)} (h2 : 2 ≤ S.card)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → X.Adj a b) : imset X S = 1 := by
  unfold imset
  exact ite_eq_left ⟨h2, h⟩

lemma imset_nonneg (X : SimpleGraph (Fin 7)) (S : Finset (Fin 7)) : 0 ≤ imset X S := by
  unfold imset
  split_ifs <;> norm_num

lemma adj_of_imset_ne_zero {S : Finset (Fin 7)} (h : imset X S ≠ 0) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → X.Adj a b := by
  unfold imset at h
  by_contra hc
  exact h (ite_eq_right fun h' => hc h'.2)

/-- `X` and `Y` are candidate witnesses for the pair `G, H`. -/
def Split (X Y : SimpleGraph (Fin 7)) : Prop :=
  imset (ofEdges eG) + imset (ofEdges eH) = imset X + imset Y

lemma Split.symm (h : Split X Y) : Split Y X := by
  unfold Split at *
  rw [h, add_comm]

lemma Split.apply (h : Split X Y) (S : Finset (Fin 7)) {k : ℕ} (hk : cnt eG S + cnt eH S = k) :
    (k : ℝ) = imset X S + imset Y S := by
  have := congrFun h S
  simp only [Pi.add_apply, imset_ofEdges] at this
  rw [← this, ← hk]
  push_cast
  rfl

lemma pair_eq_one {u v : Fin 7} (h : X.Adj u v) : imset X {u, v} = 1 := by
  refine imset_eq_one (by rw [Finset.card_pair h.ne]) ?_
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact h
  · exact h.symm
  · exact absurd rfl hab

lemma triple_eq_one {u v w : Fin 7} (h1 : X.Adj u v) (h2 : X.Adj u w) (h3 : X.Adj v w) :
    imset X {u, v, w} = 1 := by
  refine imset_eq_one ?_ ?_
  · rw [Finset.card_eq_three.mpr ⟨u, v, w, h1.ne, h2.ne, h3.ne, rfl⟩]
    norm_num
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | assumption
        | (apply SimpleGraph.Adj.symm; assumption)

/-- A clique that is missing in both `G` and `H` is missing in `X`. -/
lemma Split.no_triangle (h : Split X Y) (u v w : Fin 7)
    (h0 : cnt eG {u, v, w} + cnt eH {u, v, w} = 0) (h1 : X.Adj u v) (h2 : X.Adj u w)
    (h3 : X.Adj v w) : False := by
  have := h.apply _ h0
  rw [triple_eq_one h1 h2 h3] at this
  have h4 := imset_nonneg Y {u, v, w}
  push_cast at this
  linarith

lemma Split.not_adj (h : Split X Y) (u v : Fin 7)
    (h0 : cnt eG {u, v} + cnt eH {u, v} = 0) : ¬ X.Adj u v := by
  intro h1
  have := h.apply _ h0
  rw [pair_eq_one h1] at this
  have h4 := imset_nonneg Y {u, v}
  push_cast at this
  linarith

lemma Split.other (h : Split X Y) (u v : Fin 7) (huv : u ≠ v)
    (h1 : cnt eG {u, v} + cnt eH {u, v} = 1) (hX : ¬ X.Adj u v) : Y.Adj u v := by
  have := h.apply _ h1
  have h0 : imset X {u, v} = 0 := by
    by_contra hne
    exact hX (adj_of_imset_ne_zero hne u (by simp) v (by simp) huv)
  rw [h0] at this
  refine adj_of_imset_ne_zero (S := {u, v}) ?_ u (by simp) v (by simp) huv
  intro h2
  rw [h2] at this
  norm_num at this

lemma Split.not_both (h : Split X Y) (u v : Fin 7)
    (h1 : cnt eG {u, v} + cnt eH {u, v} = 1) (hX : X.Adj u v) : ¬ Y.Adj u v := by
  intro hY
  have := h.apply _ h1
  rw [pair_eq_one hX, pair_eq_one hY] at this
  norm_num at this

/-- The edges of a clique of `G` or `H` stay together. -/
lemma Split.tied (h : Split X Y) (u v w : Fin 7) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : cnt eG {u, v} + cnt eH {u, v} = 1)
    (h2 : cnt eG {u, v, w} + cnt eH {u, v, w} = 1) (hX : X.Adj u v) :
    X.Adj u w ∧ X.Adj v w := by
  have := h.apply _ h2
  have h0 : imset Y {u, v, w} = 0 := by
    by_contra hne
    exact h.not_both u v h1 hX (adj_of_imset_ne_zero hne u (by simp) v (by simp) huv)
  rw [h0] at this
  have hne : imset X {u, v, w} ≠ 0 := by
    intro h3
    rw [h3] at this
    norm_num at this
  exact ⟨adj_of_imset_ne_zero hne u (by simp) w (by simp) huw,
    adj_of_imset_ne_zero hne v (by simp) w (by simp) hvw⟩

/-- If `X` contains the clique `016`, then `X = H`. -/
lemma Split.eq_H (h : Split X Y) (hYc : IsChordal Y) (x01 : X.Adj 0 1) : X = ofEdges eH := by
  have g := h.symm
  obtain ⟨x06, x16⟩ := h.tied 0 1 6 (by decide) (by decide) (by decide) (by decide) (by decide) x01
  -- the clique `246` belongs to `Y`
  have y24 : Y.Adj 2 4 := by
    refine h.other 2 4 (by decide) (by decide) fun x24 => ?_
    obtain ⟨x26, x46⟩ :=
      h.tied 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) x24
    have y04 : Y.Adj 0 4 := h.other 0 4 (by decide) (by decide) fun x =>
      h.no_triangle 0 4 6 (by decide) x x06 x46
    have y02 : Y.Adj 0 2 := h.other 0 2 (by decide) (by decide) fun x =>
      h.no_triangle 0 2 6 (by decide) x x06 x26
    have y14 : Y.Adj 1 4 := h.other 1 4 (by decide) (by decide) fun x =>
      h.no_triangle 1 4 6 (by decide) x x16 x46
    obtain ⟨y05, -⟩ :=
      g.tied 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) y02
    obtain ⟨-, y43⟩ :=
      g.tied 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) y14
    -- the cycles `0 4 1 5` and `0 4 3 5` force `15` and `356` into `X`
    have x15 : X.Adj 1 5 := g.other 1 5 (by decide) (by decide) fun y => by
      rcases diagonal hYc y04 y14.symm y y05.symm (by decide) (by decide) with hd | hd
      · exact h.not_both 0 1 (by decide) x01 hd
      · exact g.not_adj 4 5 (by decide) hd
    have x35 : X.Adj 3 5 := g.other 3 5 (by decide) (by decide) fun y => by
      rcases diagonal hYc y04 y43 y y05.symm (by decide) (by decide) with hd | hd
      · exact g.not_adj 0 3 (by decide) hd
      · exact g.not_adj 4 5 (by decide) hd
    obtain ⟨-, x56⟩ :=
      h.tied 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) x35
    exact h.no_triangle 1 5 6 (by decide) x15 x16 x56
  obtain ⟨y26, y46⟩ :=
    g.tied 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) y24
  -- the clique `356` belongs to `Y`
  have y35 : Y.Adj 3 5 := by
    refine h.other 3 5 (by decide) (by decide) fun x35 => ?_
    obtain ⟨x36, x56⟩ :=
      h.tied 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) x35
    have y05 : Y.Adj 0 5 := h.other 0 5 (by decide) (by decide) fun x =>
      h.no_triangle 0 5 6 (by decide) x x06 x56
    have y13 : Y.Adj 1 3 := h.other 1 3 (by decide) (by decide) fun x =>
      h.no_triangle 1 3 6 (by decide) x x16 x36
    have y15 : Y.Adj 1 5 := h.other 1 5 (by decide) (by decide) fun x =>
      h.no_triangle 1 5 6 (by decide) x x16 x56
    obtain ⟨-, y52⟩ :=
      g.tied 0 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) y05
    obtain ⟨y14, -⟩ :=
      g.tied 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) y13
    -- the cycle `2 4 1 5` has no diagonal
    rcases diagonal hYc y24 y14.symm y15 y52 (by decide) (by decide) with hd | hd
    · exact g.not_adj 2 1 (by decide) hd
    · exact g.not_adj 4 5 (by decide) hd
  obtain ⟨y36, y56⟩ :=
    g.tied 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) y35
  -- the remaining cliques are now forced
  have x25 : X.Adj 2 5 := g.other 2 5 (by decide) (by decide) fun y =>
    g.no_triangle 2 5 6 (by decide) y y26 y56
  have x34 : X.Adj 3 4 := g.other 3 4 (by decide) (by decide) fun y =>
    g.no_triangle 3 4 6 (by decide) y y36 y46
  obtain ⟨x20, x50⟩ :=
    h.tied 2 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) x25
  obtain ⟨x31, x41⟩ :=
    h.tied 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) x34
  have y04 : Y.Adj 0 4 := h.other 0 4 (by decide) (by decide) fun x =>
    h.no_triangle 0 1 4 (by decide) x01 x x41.symm
  have y15 : Y.Adj 1 5 := h.other 1 5 (by decide) (by decide) fun x =>
    h.no_triangle 0 1 5 (by decide) x01 x50.symm x
  have hHX : ofEdges eH ≤ X := ofEdges_le (by
    simp only [eH, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨x01, x06, x16, x20.symm, x50.symm, x25, x31.symm, x41.symm, x34⟩)
  have hGY : ofEdges eG ≤ Y := ofEdges_le (by
    simp only [eG, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨y04, y15, y24, y26, y46, y35, y36, y56⟩)
  have c1 : ∀ u v, (ofEdges eG).Adj u v → cnt eG {u, v} + cnt eH {u, v} = 1 := by decide
  have c0 : ∀ u v, u ≠ v → ¬ (ofEdges eG).Adj u v → ¬ (ofEdges eH).Adj u v →
      cnt eG {u, v} + cnt eH {u, v} = 0 := by decide
  refine le_antisymm (fun u v huv => ?_) hHX
  by_contra hH
  by_cases hG : (ofEdges eG).Adj u v
  · exact h.not_both u v (c1 u v hG) huv (hGY hG)
  · exact h.not_adj u v (c0 u v huv.ne hG hH) huv

end Witness

/-- The pair `G, H` has no witnesses. -/
theorem not_hasWitnesses :
    ¬ HasWitnesses (imset (ofEdges eG)) (imset (ofEdges eH)) := by
  rintro ⟨X, Y, hX, hY, -, hXH, -, hYH, h⟩
  have h : Split X Y := h
  by_cases h01 : X.Adj 0 1
  · exact hXH (by rw [h.eq_H hY h01])
  · exact hYH (by rw [h.symm.eq_H hX (h.other 0 1 (by decide) (by decide) h01)])

end BR.DG0126

/-- The chordal graph polytope on seven vertices violates the rhombus criterion. -/
theorem BR.disproof : ¬ (Boundless.Problems.Curated.ChordalGraphPolytopeRhombus.Goal) := by
  intro h
  rcases h 7 _ _ BR.DG0126.chordal_G BR.DG0126.chordal_H BR.DG0126.G_ne_H with h | h
  · exact BR.DG0126.not_isEdge h
  · exact BR.DG0126.not_hasWitnesses h

theorem BR.solution : ¬ (Boundless.Problems.Curated.ChordalGraphPolytopeRhombus.Goal) :=
  BR.disproof

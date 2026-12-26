/-
Proof of `Boundless.Problems.Curated.LowStretchSpanningTree.Upper` (CS-B-ROUT-0017, track
`upper`): every connected graph on `n ≥ 3` vertices with positive edge lengths has a spanning tree
of average stretch at most `C log n log log n`.

This is Theorem 1 of I. Abraham and O. Neiman, "Using petal-decompositions to build a low stretch
spanning tree", STOC 2012, 395-406, and SIAM J. Comput. 48 (2019), 227-248. The file follows the
hierarchical petal decomposition of that paper: petals are balls of a directed length function
(Section 7 of the paper), the complement of a petal keeps its distances to the centre (Claim 1),
each petal is joined to the rest by one portal edge, the lengths on the path from the centre of
a cluster to its target are halved (Claim 12), and the tree has radius at most four times the
radius of the cluster (Lemma 13 with its inequality (10)). It differs from the paper in these
points.

* The paper treats unit lengths and sketches arbitrary lengths in Section 6, with imaginary
  points on the edges. This file works with arbitrary positive real lengths from the start and
  never subdivides an edge.
* The paper assumes that shortest paths are unique. This file does not.
* The radius of each petal is chosen so that the stretch of the cut edges is paid for by the
  decrease of a potential `65536 · L · k · (log k + u)` in the number `k` of edges of a cluster,
  with `L` about `log₂ log m` (Section 3 of this file). The paper sums the stretch level by level
  (Claim 14 and Section 5).
* Only the existence of the tree is proved, not the running time.

The constants are not optimised: the bound is proved with `C = 41615360`.

Another Lean 4 proof of the theorem of Abraham and Neiman exists. M. JafariRaviz's formalization
of the almost-linear time minimum-cost flow algorithm
(github.com/mahdi-jfri/MinCostFlowAlmostLinear) proves it for connected multigraphs with integer
lengths, together with the running time on a word RAM
(`MinCostFlow.LowStretch.lowStretchSpanningTree_lsst`). This file does not use that project.

The question `Goal` (average stretch `O(log n)`) is not proved here.
-/
import Boundless.Problems.Curated.LowStretchSpanningTree
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LowStretchPetalProof

open Boundless.Problems.Curated.LowStretchSpanningTree
open Finset BigOperators Classical

/-! ## Section 1: Finite Weighted Graph Distances and Shortest Paths -/

/-- Directed walk length with respect to a weight function `d : Fin n → Fin n → ℝ`. -/
private def dwalkLen {n : ℕ} {G : SimpleGraph (Fin n)} (d : Fin n → Fin n → ℝ) :
    ∀ {u v : Fin n}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ p => d u v + dwalkLen d p

private lemma dwalkLen_append {n : ℕ} {G : SimpleGraph (Fin n)} (d : Fin n → Fin n → ℝ)
    {u v w : Fin n} (p : G.Walk u v) (q : G.Walk v w) :
    dwalkLen d (p.append q) = dwalkLen d p + dwalkLen d q := by
  induction p with
  | nil => simp [dwalkLen]
  | cons h p ih => simp [dwalkLen, ih, add_assoc]

private lemma dwalkLen_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {u v : Fin n} (p : G.Walk u v) :
    0 ≤ dwalkLen d p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg (hd _ _ h) ih

private lemma dwalkLen_reverse {n : ℕ} {G : SimpleGraph (Fin n)} (d : Fin n → Fin n → ℝ)
    (hsym : ∀ u v, d u v = d v u) {u v : Fin n} (p : G.Walk u v) :
    dwalkLen d p.reverse = dwalkLen d p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp [SimpleGraph.Walk.reverse_cons, dwalkLen_append, dwalkLen, ih, hsym, add_comm]

private lemma dwalkLen_eq_walkLength {n : ℕ} {G : SimpleGraph (Fin n)} (w : Sym2 (Fin n) → ℝ)
    {u v : Fin n} (p : G.Walk u v) :
    dwalkLen (fun a b => w s(a, b)) p = walkLength w p := by
  induction p with
  | nil => simp [dwalkLen, walkLength]
  | cons h p ih => simp [dwalkLen, walkLength, ih]

private lemma dwalkLen_mono {n : ℕ} {G : SimpleGraph (Fin n)} (d₁ d₂ : Fin n → Fin n → ℝ)
    (hle : ∀ u v, G.Adj u v → d₁ u v ≤ d₂ u v) {u v : Fin n} (p : G.Walk u v) :
    dwalkLen d₁ p ≤ dwalkLen d₂ p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_le_add (hle _ _ h) ih

private lemma dwalkLen_congr_in {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    (d₁ d₂ : Fin n → Fin n → ℝ)
    (heq : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → d₁ u v = d₂ u v)
    {u v : Fin n} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ X) :
    dwalkLen d₁ p = dwalkLen d₂ p := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    have ha : a ∈ X := hp a (by simp)
    have hb : b ∈ X := hp b (by simp)
    have hq : ∀ z ∈ q.support, z ∈ X := fun z hz => hp z (by simp [hz])
    simp only [dwalkLen, heq a ha b hb hab, ih hq]

private lemma dwalkLen_mono_in {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    (d₁ d₂ : Fin n → Fin n → ℝ)
    (hle : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → d₁ u v ≤ d₂ u v)
    {u v : Fin n} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ X) :
    dwalkLen d₁ p ≤ dwalkLen d₂ p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c hab q ih =>
    have ha : a ∈ X := hp a (by simp)
    have hb : b ∈ X := hp b (by simp)
    have hq : ∀ z ∈ q.support, z ∈ X := fun z hz => hp z (by simp [hz])
    exact add_le_add (hle a ha b hb hab) (ih hq)

private lemma dwalkLen_diff {n : ℕ} {G : SimpleGraph (Fin n)}
    (d : Fin n → Fin n → ℝ) (g : Fin n → ℝ) {u v : Fin n} (p : G.Walk u v) :
    dwalkLen (fun a b => d a b - (g b - g a)) p = dwalkLen d p - (g v - g u) := by
  induction p with
  | nil => simp [dwalkLen]
  | @cons a b c hab q ih =>
    simp only [dwalkLen, ih]
    ring

private lemma dwalkLen_scale {n : ℕ} {G : SimpleGraph (Fin n)}
    (d : Fin n → Fin n → ℝ) (c : ℝ) {u v : Fin n} (p : G.Walk u v) :
    dwalkLen (fun a b => c * d a b) p = c * dwalkLen d p := by
  induction p with
  | nil => simp [dwalkLen]
  | cons _ q ih => simp only [dwalkLen, ih, mul_add]

private lemma dwalkLen_bypass_le {n : ℕ} {G : SimpleGraph (Fin n)} (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {u v : Fin n} (p : G.Walk u v) :
    dwalkLen d p.bypass ≤ dwalkLen d p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c h p ih =>
    unfold SimpleGraph.Walk.bypass
    dsimp only
    split_ifs with hmem
    · have htake_drop : p.bypass =
          (p.bypass.takeUntil a hmem).append (p.bypass.dropUntil a hmem) :=
        (SimpleGraph.Walk.take_spec p.bypass hmem).symm
      have hlen_split : dwalkLen d p.bypass =
          dwalkLen d (p.bypass.takeUntil a hmem) +
          dwalkLen d (p.bypass.dropUntil a hmem) := by
        conv_lhs => rw [htake_drop]
        exact dwalkLen_append d _ _
      have hnon1 : 0 ≤ d a b := hd a b h
      have hnon2 : 0 ≤ dwalkLen d (p.bypass.takeUntil a hmem) := dwalkLen_nonneg d hd _
      simp only [dwalkLen]
      linarith
    · simp only [dwalkLen]
      linarith

/-- Predicate that a walk stays entirely inside vertex set `X`. -/
private def WalkIn {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    {u v : Fin n} (p : G.Walk u v) : Prop :=
  ∀ z ∈ p.support, z ∈ X

private lemma walkIn_bypass {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    {u v : Fin n} {p : G.Walk u v} (hp : WalkIn X p) : WalkIn X p.bypass :=
  fun z hz => hp z (SimpleGraph.Walk.support_bypass_subset_support p hz)

private lemma walkIn_append {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    {u v w : Fin n} {p : G.Walk u v} {q : G.Walk v w}
    (hp : WalkIn X p) (hq : WalkIn X q) : WalkIn X (p.append q) := by
  induction p with
  | nil => exact hq
  | @cons a b c hab p' ih =>
    intro z hz
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hp z (by simp)
    · exact ih (fun x hx => hp x (by simp [hx])) hq z hz'

private lemma walkIn_reverse {n : ℕ} {G : SimpleGraph (Fin n)} (X : Finset (Fin n))
    {u v : Fin n} {p : G.Walk u v} (hp : WalkIn X p) : WalkIn X p.reverse := by
  intro z hz
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  exact hp z hz

private lemma walkIn_mono {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hsub : X ⊆ Y) {u v : Fin n} {p : G.Walk u v} (hp : WalkIn X p) : WalkIn Y p :=
  fun z hz => hsub (hp z hz)

/-- Induced reachability inside `X`. -/
private def ReachIn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ p : G.Walk u v, WalkIn X p

private lemma reachIn_symm {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    {u v : Fin n} (h : ReachIn G X u v) : ReachIn G X v u := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.reverse, walkIn_reverse X hp⟩

private lemma reachIn_trans {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    {u v w : Fin n} (h1 : ReachIn G X u v) (h2 : ReachIn G X v w) : ReachIn G X u w := by
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  exact ⟨p.append q, walkIn_append X hp hq⟩

/-- Shortest directed walk distance inside `X` under edge weights `d`. -/
private noncomputable def distIn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  sInf {r : ℝ | ∃ p : G.Walk u v, WalkIn X p ∧ dwalkLen d p = r}

/-- Set of lengths of simple paths from `u` to `v` inside `X` is finite. -/
private lemma finite_path_lengths {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (u v : Fin n) :
    ({r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ WalkIn X p ∧ dwalkLen d p = r}).Finite := by
  let S : Set (List (Fin n)) := {L : List (Fin n) | L.Nodup}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ {L : List (Fin n) | L.length ≤ n} := by
      intro L hL
      have h1 := List.Nodup.length_le_card hL
      simpa using h1
    refine Set.Finite.subset ?_ hsub
    have hunion : {L : List (Fin n) | L.length ≤ n} =
        ⋃ k : Fin (n + 1), Set.range (fun f : Fin k.val → Fin n => List.ofFn f) := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
      constructor
      · intro hlen
        refine ⟨⟨L.length, Nat.lt_succ_of_le hlen⟩, fun i => L.get i, ?_⟩
        exact List.ofFn_get L
      · rintro ⟨k, f, rfl⟩
        simp; omega
    rw [hunion]
    exact Set.finite_iUnion (fun k => Set.finite_range _)
  let f : List (Fin n) → ℝ := fun L =>
    if h : ∃ p : G.Walk u v, p.support = L then dwalkLen d (Classical.choose h) else 0
  have hsub_img :
      {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ WalkIn X p ∧ dwalkLen d p = r} ⊆ f '' S := by
    rintro r ⟨p, hp, _, rfl⟩
    refine ⟨p.support, hp.support_nodup, ?_⟩
    have hex : ∃ q : G.Walk u v, q.support = p.support := ⟨p, rfl⟩
    have hq_eq : Classical.choose hex = p :=
      SimpleGraph.Walk.ext_support (Classical.choose_spec hex)
    simp only [f, hex, ↓reduceDIte, hq_eq]
  exact (hS_fin.image f).subset hsub_img

private lemma exists_shortest_path {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v : Fin n} (hreach : ReachIn G X u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ WalkIn X p ∧ dwalkLen d p = distIn G X d u v := by
  let Pset : Set ℝ := {r : ℝ | ∃ p : G.Walk u v, p.IsPath ∧ WalkIn X p ∧ dwalkLen d p = r}
  let Wset : Set ℝ := {r : ℝ | ∃ p : G.Walk u v, WalkIn X p ∧ dwalkLen d p = r}
  have hP_fin : Pset.Finite := finite_path_lengths G X d u v
  have hP_ne : Pset.Nonempty := by
    rcases hreach with ⟨p, hp⟩
    exact ⟨dwalkLen d p.bypass, p.bypass, SimpleGraph.Walk.bypass_isPath p,
      walkIn_bypass X hp, rfl⟩
  rcases hP_fin.exists_minimalFor id Pset hP_ne with ⟨r0, hr0_mem, hr0_min⟩
  rcases hr0_mem with ⟨p0, hp0_path, hp0_in, hp0_len⟩
  have hbdd : BddBelow Wset := ⟨0, by rintro r ⟨p, _, rfl⟩; exact dwalkLen_nonneg d hd p⟩
  have hr0_le : ∀ r ∈ Wset, r0 ≤ r := by
    rintro r ⟨p, hp_in, rfl⟩
    have hbp_mem : dwalkLen d p.bypass ∈ Pset :=
      ⟨p.bypass, SimpleGraph.Walk.bypass_isPath p, walkIn_bypass X hp_in, rfl⟩
    have h1 : dwalkLen d p.bypass ≤ dwalkLen d p := dwalkLen_bypass_le d hd p
    have h2 : r0 ≤ dwalkLen d p.bypass := by
      by_contra hlt
      push Not at hlt
      exact absurd (hr0_min hbp_mem (le_of_lt hlt)) (not_le_of_gt hlt)
    linarith
  have heq : distIn G X d u v = r0 := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨p0, hp0_in, hp0_len⟩
    · exact le_csInf ⟨r0, p0, hp0_in, hp0_len⟩ hr0_le
  exact ⟨p0, hp0_path, hp0_in, hp0_len.trans heq.symm⟩

private lemma distIn_le_walk {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v : Fin n} (p : G.Walk u v) (hp : WalkIn X p) :
    distIn G X d u v ≤ dwalkLen d p := by
  have hbdd : BddBelow {r : ℝ | ∃ q : G.Walk u v, WalkIn X q ∧ dwalkLen d q = r} :=
    ⟨0, by rintro r ⟨q, _, rfl⟩; exact dwalkLen_nonneg d hd q⟩
  exact csInf_le hbdd ⟨p, hp, rfl⟩

private lemma distIn_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) (u v : Fin n) :
    0 ≤ distIn G X d u v := by
  by_cases h : ReachIn G X u v
  · rcases exists_shortest_path G X d hd h with ⟨p, _, _, hp⟩
    rw [← hp]
    exact dwalkLen_nonneg d hd p
  · have hemp : {r : ℝ | ∃ q : G.Walk u v, WalkIn X q ∧ dwalkLen d q = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, hq, _⟩; exact h ⟨q, hq⟩
    simp [distIn, hemp]

private lemma distIn_self {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v) {u : Fin n} (hu : u ∈ X) :
    distIn G X d u u = 0 := by
  apply le_antisymm
  · have h1 := distIn_le_walk G X d hd (.nil : G.Walk u u) (by intro z hz; simp_all)
    simpa [dwalkLen] using h1
  · exact distIn_nonneg G X d hd u u

private lemma distIn_triangle {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v w : Fin n} (h1 : ReachIn G X u v) (h2 : ReachIn G X v w) :
    distIn G X d u w ≤ distIn G X d u v + distIn G X d v w := by
  rcases exists_shortest_path G X d hd h1 with ⟨p, _, hp_in, hp_len⟩
  rcases exists_shortest_path G X d hd h2 with ⟨q, _, hq_in, hq_len⟩
  have hle := distIn_le_walk G X d hd (p.append q) (walkIn_append X hp_in hq_in)
  rw [dwalkLen_append, hp_len, hq_len] at hle
  exact hle

private lemma distIn_le_edge {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    distIn G X d u v ≤ d u v := by
  have h1 := distIn_le_walk G X d hd (.cons hadj .nil) (by
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption)
  simpa [dwalkLen] using h1

private lemma distIn_symm {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    (hsym : ∀ u v, d u v = d v u) {u v : Fin n} (h : ReachIn G X u v) :
    distIn G X d u v = distIn G X d v u := by
  have hrev : ReachIn G X v u := reachIn_symm h
  apply le_antisymm
  · rcases exists_shortest_path G X d hd hrev with ⟨p, _, hp_in, hp_len⟩
    have hle := distIn_le_walk G X d hd p.reverse (walkIn_reverse X hp_in)
    rw [dwalkLen_reverse d hsym, hp_len] at hle; exact hle
  · rcases exists_shortest_path G X d hd h with ⟨p, _, hp_in, hp_len⟩
    have hle := distIn_le_walk G X d hd p.reverse (walkIn_reverse X hp_in)
    rw [dwalkLen_reverse d hsym, hp_len] at hle; exact hle

private lemma distIn_mono_weight {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d₁ d₂ : Fin n → Fin n → ℝ)
    (hd₁ : ∀ u v, G.Adj u v → 0 ≤ d₁ u v) (hd₂ : ∀ u v, G.Adj u v → 0 ≤ d₂ u v)
    (hle : ∀ u v, G.Adj u v → d₁ u v ≤ d₂ u v) {u v : Fin n} (h : ReachIn G X u v) :
    distIn G X d₁ u v ≤ distIn G X d₂ u v := by
  rcases exists_shortest_path G X d₂ hd₂ h with ⟨p, _, hp_in, hp_len⟩
  have h1 := distIn_le_walk G X d₁ hd₁ p hp_in
  have h2 := dwalkLen_mono d₁ d₂ hle p
  linarith

private lemma distIn_mono_set {n : ℕ} (G : SimpleGraph (Fin n)) {X Y : Finset (Fin n)}
    (hsub : X ⊆ Y) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v : Fin n} (h : ReachIn G X u v) :
    distIn G Y d u v ≤ distIn G X d u v := by
  rcases exists_shortest_path G X d hd h with ⟨p, _, hp_in, hp_len⟩
  have h1 := distIn_le_walk G Y d hd p (walkIn_mono hsub hp_in)
  linarith

private lemma distIn_pos_of_ne {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 < d u v)
    {u v : Fin n} (h : ReachIn G X u v) (hne : u ≠ v) :
    0 < distIn G X d u v := by
  rcases exists_shortest_path G X d (fun a b hab => le_of_lt (hd a b hab)) h with
    ⟨p, _, _, hp_len⟩
  rw [← hp_len]
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    simp only [dwalkLen]
    have h1 := hd _ _ hadj
    have h2 := dwalkLen_nonneg d (fun a b hab => le_of_lt (hd a b hab)) q
    linarith

/-- Connectedness of the induced subgraph `G[X]`. -/
private def ConnIn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ReachIn G X u v

/-- Subpath of a shortest path is a shortest path. -/
private lemma shortest_path_sub {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (d : Fin n → Fin n → ℝ) (hd : ∀ u v, G.Adj u v → 0 ≤ d u v)
    {u v w : Fin n} (p : G.Walk u v) (hp_in : WalkIn X p)
    (hp_short : dwalkLen d p = distIn G X d u v) (hw : w ∈ p.support) :
    dwalkLen d (p.takeUntil w hw) = distIn G X d u w ∧
    dwalkLen d (p.dropUntil w hw) = distIn G X d w v ∧
    distIn G X d u w + distIn G X d w v = distIn G X d u v := by
  have hspec := SimpleGraph.Walk.take_spec p hw
  have hsplit : dwalkLen d (p.takeUntil w hw) + dwalkLen d (p.dropUntil w hw) =
      distIn G X d u v := by
    rw [← dwalkLen_append, hspec, hp_short]
  have h1_in : WalkIn X (p.takeUntil w hw) := fun z hz =>
    hp_in z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)
  have h2_in : WalkIn X (p.dropUntil w hw) := fun z hz =>
    hp_in z (SimpleGraph.Walk.support_dropUntil_subset_support p hw hz)
  have hle1 : distIn G X d u w ≤ dwalkLen d (p.takeUntil w hw) :=
    distIn_le_walk G X d hd _ h1_in
  have hle2 : distIn G X d w v ≤ dwalkLen d (p.dropUntil w hw) :=
    distIn_le_walk G X d hd _ h2_in
  have htri : distIn G X d u v ≤ distIn G X d u w + distIn G X d w v :=
    distIn_triangle G X d hd ⟨_, h1_in⟩ ⟨_, h2_in⟩
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 2: Directed Petal Metric and Core Petal Properties -/

/-- Whether a directed edge `(u, v)` appears in walk `p`. -/
private def HasDirEdge {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {a b : Fin n}, G.Walk a b → Fin n → Fin n → Prop
  | _, _, .nil, _, _ => False
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p, u, v =>
    (a = u ∧ b = v) ∨ HasDirEdge p u v

private lemma hasDirEdge_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} {p : G.Walk a b} (h : HasDirEdge p u v) : G.Adj u v := by
  induction p with
  | nil => exact False.elim h
  | @cons x y z hxy q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact hxy
    · exact ih hq

private lemma hasDirEdge_mem_support {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} {p : G.Walk a b} (h : HasDirEdge p u v) :
    u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact False.elim h
  | @cons x y z hxy q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact ⟨by simp, by simp⟩
    · rcases ih hq with ⟨hu, hv⟩
      exact ⟨by simp [hu], by simp [hv]⟩

private lemma hasDirEdge_append_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b c u v : Fin n} (p : G.Walk a b) (q : G.Walk b c) :
    HasDirEdge (p.append q) u v ↔ HasDirEdge p u v ∨ HasDirEdge q u v := by
  induction p with
  | nil => simp [HasDirEdge]
  | cons _ p' ih =>
    simp only [SimpleGraph.Walk.cons_append, HasDirEdge, ih, or_assoc]

private lemma hasDirEdge_reverse_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} (p : G.Walk a b) :
    HasDirEdge p.reverse u v ↔ HasDirEdge p v u := by
  induction p with
  | nil => simp [HasDirEdge]
  | @cons x y z hxy q ih =>
    rw [SimpleGraph.Walk.reverse_cons, hasDirEdge_append_iff, ih]
    simp only [HasDirEdge, or_false]
    tauto

private lemma hasDirEdge_split {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} (p : G.Walk a b) (h : HasDirEdge p u v) :
    ∃ (p1 : G.Walk a u) (huv : G.Adj u v) (p2 : G.Walk v b),
      p = p1.append (.cons huv p2) := by
  induction p with
  | nil => exact False.elim h
  | @cons x y z hxy q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact ⟨.nil, hxy, q, rfl⟩
    · rcases ih hq with ⟨q1, huv, q2, hqeq⟩
      exact ⟨.cons hxy q1, huv, q2, by simp [hqeq]⟩

private lemma hasDirEdge_shortest_diff {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_nonneg : ∀ u v, G.Adj u v → 0 ≤ w u v)
    {x0 t u v : Fin n} (P : G.Walk x0 t) (hP_in : WalkIn X P)
    (hP_short : dwalkLen w P = distIn G X w x0 t) (he : HasDirEdge P u v) :
    distIn G X w x0 v = distIn G X w x0 u + w u v := by
  rcases hasDirEdge_split P he with ⟨p1, huv, p2, rfl⟩
  have h1_in : WalkIn X p1 := fun z hz => hP_in z (by
    rw [SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ hz)
  have h2_in : WalkIn X p2 := fun z hz => hP_in z (by
    rw [SimpleGraph.Walk.support_append]
    have : z ∈ (SimpleGraph.Walk.cons huv p2).support.tail := by simp [hz]
    exact List.mem_append_right _ this)
  have hu : u ∈ X := h1_in u (by simp)
  have hv : v ∈ X := h2_in v (by simp)
  have hsplit : dwalkLen w p1 + w u v + dwalkLen w p2 = distIn G X w x0 t := by
    rw [dwalkLen_append] at hP_short
    simp only [dwalkLen] at hP_short
    linarith
  have hle1 : distIn G X w x0 u ≤ dwalkLen w p1 := distIn_le_walk G X w hw_nonneg p1 h1_in
  have hle2 : distIn G X w v t ≤ dwalkLen w p2 := distIn_le_walk G X w hw_nonneg p2 h2_in
  have htri1 : distIn G X w x0 v ≤ distIn G X w x0 u + w u v := by
    have h1 := distIn_triangle G X w hw_nonneg ⟨p1, h1_in⟩ ⟨.cons huv .nil, by
      intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption⟩
    have h2 := distIn_le_edge G X w hw_nonneg hu hv huv
    linarith
  have htri2 : distIn G X w x0 t ≤ distIn G X w x0 v + distIn G X w v t :=
    distIn_triangle G X w hw_nonneg
      ⟨p1.append (.cons huv .nil), walkIn_append X h1_in (by
        intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption)⟩
      ⟨p2, h2_in⟩
  linarith

/-- Directed petal metric `wDir` for target `t`, root `x0`, and shortest path `P : x0 → t` in `X`.
Clamped to `0` outside `X` so `wDir` is globally nonnegative on edges of `G`. -/
private noncomputable def wDir {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) {x0 t : Fin n} (P : G.Walk x0 t) (u v : Fin n) : ℝ :=
  if u ∈ X ∧ v ∈ X then
    if HasDirEdge P v u then w u v / 2
    else w u v - (distIn G X w x0 v - distIn G X w x0 u)
  else 0

/-- Petal distance function `τ(v) = 2 * dist_{wDir}(t, v)` in `X`. -/
private noncomputable def petalTau {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) {x0 t : Fin n} (P : G.Walk x0 t) (v : Fin n) : ℝ :=
  2 * distIn G X (wDir G X w P) t v

/-- Petal `W_r = {v ∈ X | τ(v) ≤ r}`. -/
private noncomputable def petalSet {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) {x0 t : Fin n} (P : G.Walk x0 t) (r : ℝ) : Finset (Fin n) :=
  X.filter (fun v => petalTau G X w P v ≤ r)

private lemma wDir_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hconn : ConnIn G X) {x0 t : Fin n} (hx0 : x0 ∈ X) (P : G.Walk x0 t)
    (u v : Fin n) (hadj : G.Adj u v) : 0 ≤ wDir G X w P u v := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  unfold wDir
  split_ifs with hXY hrev
  · linarith [hw_pos u v hadj]
  · have htri : distIn G X w x0 v ≤ distIn G X w x0 u + w u v := by
      have h1 := distIn_triangle G X w hw_nn (hconn x0 hx0 u hXY.1)
        ⟨.cons hadj .nil, by
          intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact hXY.1; exact hXY.2⟩
      have h2 := distIn_le_edge G X w hw_nn hXY.1 hXY.2 hadj
      linarith
    linarith
  · exact le_rfl

private lemma wDir_le_diff {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u)
    {x0 t : Fin n} (P : G.Walk x0 t) (hP_in : WalkIn X P)
    (hP_short : dwalkLen w P = distIn G X w x0 t)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    wDir G X w P u v ≤ w u v - (distIn G X w x0 v - distIn G X w x0 u) := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  unfold wDir
  simp only [hu, hv, and_self, ↓reduceIte]
  split_ifs with hrev
  · have hdiff := hasDirEdge_shortest_diff G X w hw_nn P hP_in hP_short hrev
    rw [hw_sym v u] at hdiff
    linarith [hw_pos u v hadj]
  · exact le_rfl

private lemma wDir_le_two_w {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (P : G.Walk x0 t)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    wDir G X w P u v ≤ 2 * w u v := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  unfold wDir
  simp only [hu, hv, and_self, ↓reduceIte]
  split_ifs with hrev
  · linarith [hw_pos u v hadj]
  · have htri : distIn G X w x0 u ≤ distIn G X w x0 v + w u v := by
      have h1 := distIn_triangle G X w hw_nn (hconn x0 hx0 v hv)
        ⟨.cons hadj.symm .nil, by
          intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact hv; exact hu⟩
      have h2 := distIn_le_edge G X w hw_nn hv hu hadj.symm
      rw [hw_sym v u] at h2
      linarith
    linarith

private lemma wDir_ge_half_diff {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (P : G.Walk x0 t) (hP_in : WalkIn X P)
    (hP_short : dwalkLen w P = distIn G X w x0 t)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    (distIn G X w x0 u - distIn G X w x0 v) / 2 ≤ wDir G X w P u v := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  unfold wDir
  simp only [hu, hv, and_self, ↓reduceIte]
  split_ifs with hrev
  · have hdiff := hasDirEdge_shortest_diff G X w hw_nn P hP_in hP_short hrev
    rw [hw_sym v u] at hdiff
    linarith
  · have htri : distIn G X w x0 v ≤ distIn G X w x0 u + w u v := by
      have h1 := distIn_triangle G X w hw_nn (hconn x0 hx0 u hu)
        ⟨.cons hadj .nil, by
          intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact hu; exact hv⟩
      have h2 := distIn_le_edge G X w hw_nn hu hv hadj
      linarith
    linarith [hw_pos u v hadj]

/-- Lower bound `τ(v) ≥ d(x0, t) - d(x0, v)` for every `v ∈ X`. -/
private lemma petalTau_ge_diff {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X) (P : G.Walk x0 t)
    (hP_in : WalkIn X P) (hP_short : dwalkLen w P = distIn G X w x0 t)
    {v : Fin n} (hv : v ∈ X) :
    distIn G X w x0 t - distIn G X w x0 v ≤ petalTau G X w P v := by
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  rcases exists_shortest_path G X (wDir G X w P) hwd_nn (hconn t ht v hv) with
    ⟨q, _, hq_in, hq_len⟩
  have hmono : dwalkLen (fun a b => (distIn G X w x0 a - distIn G X w x0 b) / 2) q ≤
      dwalkLen (wDir G X w P) q :=
    dwalkLen_mono_in X _ _ (fun a ha b hb hab =>
      wDir_ge_half_diff G X w hw_pos hw_sym hconn hx0 P hP_in hP_short ha hb hab) q hq_in
  have htel : dwalkLen (fun a b => (distIn G X w x0 a - distIn G X w x0 b) / 2) q =
      (distIn G X w x0 t - distIn G X w x0 v) / 2 := by
    have h1 := dwalkLen_diff (fun _ _ => (0 : ℝ)) (fun z => distIn G X w x0 z / 2) q
    have h0 : ∀ {a b : Fin n} (r : G.Walk a b), dwalkLen (fun _ _ => (0 : ℝ)) r = 0 := by
      intro a b r
      induction r with
      | nil => rfl
      | cons _ r' ih => simp [dwalkLen, ih]
    have h2 : dwalkLen (fun a b => (distIn G X w x0 a - distIn G X w x0 b) / 2) q =
        dwalkLen (fun a b => (0 : ℝ) - (distIn G X w x0 b / 2 - distIn G X w x0 a / 2)) q := by
      congr 1; ext a b; ring
    rw [h2, h1, h0 q]
    ring
  unfold petalTau
  linarith

/-- Exact formula `τ(z) = d(x0, t) - d(x0, z)` on every vertex `z ∈ P.support`. -/
private lemma petalTau_eq_on_path {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X) (P : G.Walk x0 t)
    (hP_in : WalkIn X P) (hP_short : dwalkLen w P = distIn G X w x0 t)
    {z : Fin n} (hz : z ∈ P.support) :
    petalTau G X w P z = distIn G X w x0 t - distIn G X w x0 z := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  have hge := petalTau_ge_diff G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short (hP_in z hz)
  let q := (P.dropUntil z hz).reverse
  have hq_in : WalkIn X q := walkIn_reverse X (fun y hy =>
    hP_in y (SimpleGraph.Walk.support_dropUntil_subset_support P hz hy))
  have hq_sub : ∀ a b, HasDirEdge q a b → HasDirEdge P b a := by
    intro a b hab
    rw [hasDirEdge_reverse_iff] at hab
    have hspec := SimpleGraph.Walk.take_spec P hz
    rw [← hspec, hasDirEdge_append_iff]
    exact Or.inr hab
  have hq_wdir : dwalkLen (wDir G X w P) q = dwalkLen w q / 2 := by
    have heq : ∀ {u v : Fin n} (r : G.Walk u v), WalkIn X r →
        (∀ a b, HasDirEdge r a b → HasDirEdge P b a) →
        dwalkLen (wDir G X w P) r = dwalkLen w r / 2 := by
      intro u v r hr_in hr_sub
      induction r with
      | nil => simp [dwalkLen]
      | @cons a b c hab r' ih =>
        have ha : a ∈ X := hr_in a (by simp)
        have hb : b ∈ X := hr_in b (by simp)
        have hba : HasDirEdge P b a := hr_sub a b (Or.inl ⟨rfl, rfl⟩)
        have hr'_in : WalkIn X r' := fun y hy => hr_in y (by simp [hy])
        have hr'_sub : ∀ x y, HasDirEdge r' x y → HasDirEdge P y x :=
          fun x y hxy => hr_sub x y (Or.inr hxy)
        simp only [dwalkLen, wDir, ha, hb, and_self, hba, ↓reduceIte, ih hr'_in hr'_sub]
        ring
    exact heq q hq_in hq_sub
  have hsub := shortest_path_sub G X w hw_nn P hP_in hP_short hz
  have hq_wlen : dwalkLen w q = distIn G X w x0 t - distIn G X w x0 z := by
    have hrev : dwalkLen w q = dwalkLen w (P.dropUntil z hz) := dwalkLen_reverse w hw_sym _
    linarith [hsub.2.1, hsub.2.2]
  have hle : distIn G X (wDir G X w P) t z ≤ dwalkLen (wDir G X w P) q :=
    distIn_le_walk G X (wDir G X w P) hwd_nn q hq_in
  unfold petalTau at hge ⊢
  linarith

/-- `4`-Lipschitz property of `τ` on edges inside `X`. -/
private lemma petalTau_lipschitz {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X) (P : G.Walk x0 t)
    {u v : Fin n} (hu : u ∈ X) (hv : v ∈ X) (hadj : G.Adj u v) :
    |petalTau G X w P u - petalTau G X w P v| ≤ 4 * w u v := by
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  have h1 : distIn G X (wDir G X w P) t v ≤ distIn G X (wDir G X w P) t u + 2 * w u v := by
    have htri := distIn_triangle G X (wDir G X w P) hwd_nn (hconn t ht u hu)
      ⟨.cons hadj .nil, by
        intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption⟩
    have hedge := distIn_le_edge G X (wDir G X w P) hwd_nn hu hv hadj
    have hle := wDir_le_two_w G X w hw_pos hw_sym hconn hx0 P hu hv hadj
    linarith
  have h2 : distIn G X (wDir G X w P) t u ≤ distIn G X (wDir G X w P) t v + 2 * w u v := by
    have htri := distIn_triangle G X (wDir G X w P) hwd_nn (hconn t ht v hv)
      ⟨.cons hadj.symm .nil, by
        intro z hz; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption⟩
    have hedge := distIn_le_edge G X (wDir G X w P) hwd_nn hv hu hadj.symm
    have hle := wDir_le_two_w G X w hw_pos hw_sym hconn hx0 P hv hu hadj.symm
    rw [hw_sym v u] at hle
    linarith
  unfold petalTau
  rw [abs_le]
  constructor <;> linarith

/-- Claim 1 (without shortest-path uniqueness): every `w`-shortest path from `x0` to `u ∈ X \ W_r`
stays inside `X \ W_r`; hence `X \ W_r` is connected and preserves distances from `x0`. -/
private lemma petal_complement_props {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X) (P : G.Walk x0 t)
    (hP_in : WalkIn X P) (hP_short : dwalkLen w P = distIn G X w x0 t)
    (r : ℝ) (hr_lt : r < distIn G X w x0 t) :
    let W := petalSet G X w P r
    let Y' := X \ W
    x0 ∈ Y' ∧ ConnIn G Y' ∧
    (∀ u ∈ Y', distIn G Y' w x0 u = distIn G X w x0 u) := by
  intro W Y'
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  have hx0_tau : petalTau G X w P x0 = distIn G X w x0 t := by
    have h1 := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short
      (SimpleGraph.Walk.start_mem_support P)
    rw [distIn_self G X w hw_nn hx0, sub_zero] at h1
    exact h1
  have hx0_in : x0 ∈ Y' := by
    simp only [Y', W, petalSet, mem_sdiff, mem_filter]
    exact ⟨hx0, fun h => by linarith [h.2]⟩
  have hsp_in : ∀ u ∈ Y', ∃ Q : G.Walk x0 u, WalkIn Y' Q ∧ dwalkLen w Q = distIn G X w x0 u := by
    intro u hu
    have huX : u ∈ X := (mem_sdiff.mp hu).1
    have hu_gt : r < petalTau G X w P u := by
      have hnot : u ∉ W := (mem_sdiff.mp hu).2
      simp only [W, petalSet, mem_filter] at hnot
      push Not at hnot
      exact hnot huX
    rcases exists_shortest_path G X w hw_nn (hconn x0 hx0 u huX) with ⟨Q, _, hQ_in, hQ_len⟩
    refine ⟨Q, ?_, hQ_len⟩
    intro z hz
    have hzX : z ∈ X := hQ_in z hz
    have hsub := shortest_path_sub G X w hw_nn Q hQ_in hQ_len hz
    let Q2 := Q.dropUntil z hz
    have hQ2_in : WalkIn X Q2 := fun y hy =>
      hQ_in y (SimpleGraph.Walk.support_dropUntil_subset_support Q hz hy)
    have hle_diff : dwalkLen (wDir G X w P) Q2 ≤
        dwalkLen (fun a b => w a b - (distIn G X w x0 b - distIn G X w x0 a)) Q2 :=
      dwalkLen_mono_in X _ _ (fun a ha b hb hab =>
        wDir_le_diff G X w hw_pos hw_sym P hP_in hP_short ha hb hab) Q2 hQ2_in
    rw [dwalkLen_diff] at hle_diff
    have hQ2_wlen : dwalkLen w Q2 = distIn G X w x0 u - distIn G X w x0 z := by
      linarith [hsub.2.1, hsub.2.2]
    have hzu : distIn G X (wDir G X w P) z u ≤ 0 := by
      have h1 := distIn_le_walk G X (wDir G X w P) hwd_nn Q2 hQ2_in
      linarith
    have htri := distIn_triangle G X (wDir G X w P) hwd_nn (hconn t ht z hzX) (hconn z hzX u huX)
    have htau_le : petalTau G X w P u ≤ petalTau G X w P z := by
      unfold petalTau; linarith
    simp only [Y', W, petalSet, mem_sdiff, mem_filter]
    exact ⟨hzX, fun h => by linarith [h.2]⟩
  refine ⟨hx0_in, ?_, ?_⟩
  · intro u hu v hv
    rcases hsp_in u hu with ⟨Qu, hQu, _⟩
    rcases hsp_in v hv with ⟨Qv, hQv, _⟩
    exact reachIn_trans (reachIn_symm ⟨Qu, hQu⟩) ⟨Qv, hQv⟩
  · intro u hu
    rcases hsp_in u hu with ⟨Q, hQ_in, hQ_len⟩
    apply le_antisymm
    · have h1 := distIn_le_walk G Y' w hw_nn Q hQ_in
      linarith
    · exact distIn_mono_set G sdiff_subset w hw_nn ⟨Q, hQ_in⟩

/-- The petal `W_r` is connected (`0 ≤ r`), contains `t`, and excludes `x0` (`r < dx t`). -/
private lemma petal_connected {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hconn : ConnIn G X) {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X)
    (P : G.Walk x0 t) (r : ℝ) (hr_nn : 0 ≤ r) :
    let W := petalSet G X w P r
    t ∈ W ∧ ConnIn G W := by
  intro W
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  have ht_tau : petalTau G X w P t = 0 := by
    unfold petalTau
    rw [distIn_self G X (wDir G X w P) hwd_nn ht]
    ring
  have ht_in : t ∈ W := by
    simp only [W, petalSet, mem_filter]
    exact ⟨ht, by linarith⟩
  have hreach_t : ∀ v ∈ W, ReachIn G W t v := by
    intro v hv
    have hvX : v ∈ X := (mem_filter.mp hv).1
    have hv_le : petalTau G X w P v ≤ r := (mem_filter.mp hv).2
    rcases exists_shortest_path G X (wDir G X w P) hwd_nn (hconn t ht v hvX) with
      ⟨Q, _, hQ_in, hQ_len⟩
    refine ⟨Q, ?_⟩
    intro z hz
    have hsub := shortest_path_sub G X (wDir G X w P) hwd_nn Q hQ_in hQ_len hz
    have hnn := distIn_nonneg G X (wDir G X w P) hwd_nn z v
    simp only [W, petalSet, mem_filter]
    refine ⟨hQ_in z hz, ?_⟩
    unfold petalTau at hv_le ⊢
    linarith [hsub.2.2]
  refine ⟨ht_in, ?_⟩
  intro u hu v hv
  exact reachIn_trans (reachIn_symm (hreach_t u hu)) (hreach_t v hv)

/-- Helper: if `f` strictly decreases along every edge of `p`, then `f z ≤ f a` for all `z ∈ p`. -/
private lemma walk_support_le_of_strict_dec {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin n → ℝ) {a b : Fin n} (p : G.Walk a b)
    (hdec : ∀ u v, HasDirEdge p u v → f v < f u) :
    ∀ z ∈ p.support, f z ≤ f a := by
  induction p with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons x y z hxy q ih =>
    intro u hu
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact le_rfl
    · have h1 := ih (fun a b hab => hdec a b (Or.inr hab)) u hu'
      have h2 := hdec x y (Or.inl ⟨rfl, rfl⟩)
      linarith

/-- Decompose a path `p : a → b` along which `f` strictly decreases from `f a > r` to `f b ≤ r`
into prefix (`f > r`), portal edge `(y, x)`, and suffix (`f ≤ r`). -/
private lemma exists_portal_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : Fin n → ℝ) (r : ℝ) {a b : Fin n} (p : G.Walk a b)
    (ha : r < f a) (hb : f b ≤ r)
    (hdec : ∀ u v, HasDirEdge p u v → f v < f u) :
    ∃ (y x : Fin n) (hyx : G.Adj y x) (p1 : G.Walk a y) (p2 : G.Walk x b),
      p = p1.append (.cons hyx p2) ∧
      (∀ z ∈ p1.support, r < f z) ∧
      (∀ z ∈ p2.support, f z ≤ r) := by
  induction p with
  | nil => linarith
  | @cons u v w huv q ih =>
    by_cases hv : f v ≤ r
    · refine ⟨u, v, huv, .nil, q, rfl, ?_, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rwa [hz]
      · intro z hz
        have h1 := walk_support_le_of_strict_dec f q (fun x y hxy => hdec x y (Or.inr hxy)) z hz
        linarith
    · push Not at hv
      rcases ih hv hb (fun x y hxy => hdec x y (Or.inr hxy)) with
        ⟨y, x, hyx, q1, q2, hqeq, hq1, hq2⟩
      refine ⟨y, x, hyx, .cons huv q1, q2, by simp [hqeq], ?_, hq2⟩
      intro z hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact hq1 z hz'

/-- For a simple walk `q : u → v` hitting `S`, find the last vertex `z ∈ q.support ∩ S`
such that the tail `q.dropUntil z` meets `S` only at `z`. -/
private lemma exists_last_hit {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n))
    {u v : Fin n} (q : G.Walk u v) (hq_path : q.IsPath)
    (hhit : ∃ x ∈ q.support, x ∈ S) :
    ∃ (z : Fin n) (hz : z ∈ q.support), z ∈ S ∧
      ∀ a b, HasDirEdge (q.dropUntil z hz) a b → b ∉ S := by
  induction q with
  | nil =>
    rcases hhit with ⟨x, hx, hxS⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rw [hx] at hxS
    refine ⟨_, by simp, hxS, ?_⟩
    intro a b hab
    simp [SimpleGraph.Walk.dropUntil, HasDirEdge] at hab
  | @cons a b c hab q' ih =>
    have hq'_path : q'.IsPath := SimpleGraph.Walk.IsPath.of_cons hq_path
    have ha_not_q' : a ∉ q'.support := by
      have hnd := hq_path.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hhit' : ∃ x ∈ q'.support, x ∈ S
    · rcases ih hq'_path hhit' with ⟨z, hz', hzS, htail⟩
      have hza : z ≠ a := fun h => ha_not_q' (h ▸ hz')
      have hz : z ∈ (SimpleGraph.Walk.cons hab q').support := by simp [hz']
      refine ⟨z, hz, hzS, ?_⟩
      intro x y hxy
      have hdrop : (SimpleGraph.Walk.cons hab q').dropUntil z hz = q'.dropUntil z hz' := by
        simp [SimpleGraph.Walk.dropUntil, hza.symm]
      rw [hdrop] at hxy
      exact htail x y hxy
    · push Not at hhit'
      have haS : a ∈ S := by
        rcases hhit with ⟨x, hx, hxS⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hxS
        · exact False.elim (hhit' x hx' hxS)
      refine ⟨a, by simp, haS, ?_⟩
      intro x y hxy
      have hdrop : (SimpleGraph.Walk.cons hab q').dropUntil a (by simp) =
          SimpleGraph.Walk.cons hab q' := by
        simp [SimpleGraph.Walk.dropUntil]
      rw [hdrop] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | hxy'
      · exact hhit' b (by simp)
      · exact hhit' y (hasDirEdge_mem_support hxy').2

/-- Portal decomposition and cone-distance bound (10) inside `W_r` for arbitrary real weights. -/
private lemma petal_portal_and_dist {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G X)
    {x0 t : Fin n} (hx0 : x0 ∈ X) (ht : t ∈ X) (P : G.Walk x0 t)
    (hP_in : WalkIn X P) (hP_short : dwalkLen w P = distIn G X w x0 t)
    (r : ℝ) (hr_nn : 0 ≤ r) (hr_lt : r < distIn G X w x0 t) :
    let W := petalSet G X w P r
    let Y' := X \ W
    ∃ (y x : Fin n) (hyx : G.Adj y x) (P_pre : G.Walk x0 y) (P_suf : G.Walk x t),
      P = P_pre.append (.cons hyx P_suf) ∧
      WalkIn Y' P_pre ∧ WalkIn W P_suf ∧
      y ∈ Y' ∧ x ∈ W ∧
      distIn G X w x0 x = distIn G X w x0 y + w y x ∧
      petalTau G X w P x = distIn G X w x0 t - distIn G X w x0 x ∧
      petalTau G X w P y = distIn G X w x0 t - distIn G X w x0 y ∧
      petalTau G X w P x ≤ r ∧ r < petalTau G X w P y ∧
      dwalkLen w P_suf = distIn G X w x0 t - distIn G X w x0 x ∧
      (∀ v ∈ W, ∃ z ∈ P_suf.support,
        distIn G X w x0 x ≤ distIn G X w x0 z ∧
        distIn G X w x0 z ≤ distIn G X w x0 t ∧
        distIn G X w x0 z + distIn G W w z v ≤
          distIn G X w x0 v +
            (petalTau G X w P v - (distIn G X w x0 t - distIn G X w x0 z)) / 2) := by
  intro W Y'
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  have hwd_nn := wDir_nonneg G X w hw_pos hconn hx0 P
  have htau_x0 : petalTau G X w P x0 = distIn G X w x0 t := by
    have h1 := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short
      (SimpleGraph.Walk.start_mem_support P)
    rw [distIn_self G X w hw_nn hx0, sub_zero] at h1
    exact h1
  have htau_t : petalTau G X w P t = 0 := by
    unfold petalTau
    rw [distIn_self G X (wDir G X w P) hwd_nn ht]
    ring
  have hdec : ∀ a b, HasDirEdge P a b → petalTau G X w P b < petalTau G X w P a := by
    intro a b hab
    have hmem := hasDirEdge_mem_support hab
    have ha := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short hmem.1
    have hb := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short hmem.2
    have hdiff := hasDirEdge_shortest_diff G X w hw_nn P hP_in hP_short hab
    have hpos := hw_pos a b (hasDirEdge_adj hab)
    linarith
  rcases exists_portal_split (petalTau G X w P) r P (by linarith) (by linarith) hdec with
    ⟨y, x, hyx, P_pre, P_suf, hPeq, hpre_gt, hsuf_le⟩
  have hpre_mem : ∀ z ∈ P_pre.support, z ∈ P.support := by
    intro z hz; rw [hPeq, SimpleGraph.Walk.support_append]; exact List.mem_append_left _ hz
  have hsuf_mem : ∀ z ∈ P_suf.support, z ∈ P.support := by
    intro z hz; rw [hPeq, SimpleGraph.Walk.support_append]
    have : z ∈ (SimpleGraph.Walk.cons hyx P_suf).support.tail := by simp [hz]
    exact List.mem_append_right _ this
  have hpre_in : WalkIn Y' P_pre := by
    intro z hz
    simp only [Y', W, petalSet, mem_sdiff, mem_filter]
    exact ⟨hP_in z (hpre_mem z hz), fun h => by linarith [hpre_gt z hz, h.2]⟩
  have hsuf_in : WalkIn W P_suf := by
    intro z hz
    simp only [W, petalSet, mem_filter]
    exact ⟨hP_in z (hsuf_mem z hz), hsuf_le z hz⟩
  have hy_in : y ∈ Y' := hpre_in y (by simp)
  have hx_in : x ∈ W := hsuf_in x (by simp)
  have hyx_dir : HasDirEdge P y x := by
    rw [hPeq, hasDirEdge_append_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hdx_yx : distIn G X w x0 x = distIn G X w x0 y + w y x :=
    hasDirEdge_shortest_diff G X w hw_nn P hP_in hP_short hyx_dir
  have htau_x : petalTau G X w P x = distIn G X w x0 t - distIn G X w x0 x :=
    petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short (hsuf_mem x (by simp))
  have htau_y : petalTau G X w P y = distIn G X w x0 t - distIn G X w x0 y :=
    petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short (hpre_mem y (by simp))
  have htau_x_le : petalTau G X w P x ≤ r := hsuf_le x (by simp)
  have htau_y_gt : r < petalTau G X w P y := hpre_gt y (by simp)
  have hpre_inX : WalkIn X P_pre := fun z hz => hP_in z (hpre_mem z hz)
  have hsuf_inX : WalkIn X P_suf := fun z hz => hP_in z (hsuf_mem z hz)
  have hsuf_len : dwalkLen w P_suf = distIn G X w x0 t - distIn G X w x0 x := by
    have hsplit : dwalkLen w P_pre + w y x + dwalkLen w P_suf = distIn G X w x0 t := by
      rw [← hP_short, hPeq, dwalkLen_append]
      simp only [dwalkLen]; ring
    have hle1 : distIn G X w x0 y ≤ dwalkLen w P_pre := distIn_le_walk G X w hw_nn P_pre hpre_inX
    have hle2 : distIn G X w x t ≤ dwalkLen w P_suf := distIn_le_walk G X w hw_nn P_suf hsuf_inX
    have htri : distIn G X w x0 t ≤ distIn G X w x0 x + distIn G X w x t :=
      distIn_triangle G X w hw_nn (hconn x0 hx0 x (hP_in x (hsuf_mem x (by simp))))
        ⟨P_suf, hsuf_inX⟩
    linarith
  refine ⟨y, x, hyx, P_pre, P_suf, hPeq, hpre_in, hsuf_in, hy_in, hx_in, hdx_yx, htau_x,
    htau_y, htau_x_le, htau_y_gt, hsuf_len, ?_⟩
  intro v hv
  have hvX : v ∈ X := (mem_filter.mp hv).1
  have hv_le : petalTau G X w P v ≤ r := (mem_filter.mp hv).2
  rcases exists_shortest_path G X (wDir G X w P) hwd_nn (hconn t ht v hvX) with
    ⟨Q, hQ_path, hQ_in, hQ_len⟩
  have hQ_inW : WalkIn W Q := by
    intro u hu
    have hsub := shortest_path_sub G X (wDir G X w P) hwd_nn Q hQ_in hQ_len hu
    have hnn := distIn_nonneg G X (wDir G X w P) hwd_nn u v
    simp only [W, petalSet, mem_filter]
    refine ⟨hQ_in u hu, ?_⟩
    unfold petalTau at hv_le ⊢
    linarith [hsub.2.2]
  let S_suf : Finset (Fin n) := P_suf.support.toFinset
  have ht_hit : ∃ u ∈ Q.support, u ∈ S_suf :=
    ⟨t, SimpleGraph.Walk.start_mem_support Q, List.mem_toFinset.mpr (by simp)⟩
  rcases exists_last_hit S_suf Q hQ_path ht_hit with ⟨z, hzQ, hzS, htail⟩
  have hz_suf : z ∈ P_suf.support := List.mem_toFinset.mp hzS
  have hz_P : z ∈ P.support := hsuf_mem z hz_suf
  have hdx_x_le_z : distIn G X w x0 x ≤ distIn G X w x0 z := by
    have htau_z := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short hz_P
    have hdec_suf : ∀ a b, HasDirEdge P_suf a b → petalTau G X w P b < petalTau G X w P a := by
      intro a b hab
      apply hdec
      rw [hPeq, hasDirEdge_append_iff]
      exact Or.inr (Or.inr hab)
    have hle := walk_support_le_of_strict_dec (petalTau G X w P) P_suf hdec_suf z hz_suf
    linarith
  have hdx_z_le_t : distIn G X w x0 z ≤ distIn G X w x0 t := by
    have htau_z := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short hz_P
    have hnn : 0 ≤ petalTau G X w P z := by
      unfold petalTau
      linarith [distIn_nonneg G X (wDir G X w P) hwd_nn t z]
    linarith
  refine ⟨z, hz_suf, hdx_x_le_z, hdx_z_le_t, ?_⟩
  let Q2 := Q.dropUntil z hzQ
  have hQ2_inW : WalkIn W Q2 := fun u hu =>
    hQ_inW u (SimpleGraph.Walk.support_dropUntil_subset_support Q hzQ hu)
  have hQ2_inX : WalkIn X Q2 := fun u hu =>
    hQ_in u (SimpleGraph.Walk.support_dropUntil_subset_support Q hzQ hu)
  have hQ2_no_rev : ∀ a b, HasDirEdge Q2 a b → ¬ HasDirEdge P b a := by
    intro a b hab hPba
    have hb_not_suf : b ∉ P_suf.support := fun h => htail a b hab (List.mem_toFinset.mpr h)
    have hb_inW : b ∈ W := hQ2_inW b (hasDirEdge_mem_support hab).2
    have hb_P : b ∈ P.support := (hasDirEdge_mem_support hPba).1
    rw [hPeq, SimpleGraph.Walk.support_append] at hb_P
    rcases List.mem_append.mp hb_P with hb_pre | hb_tail
    · have hgt := hpre_gt b hb_pre
      have hle := (mem_filter.mp hb_inW).2
      linarith
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hb_tail
      exact hb_not_suf hb_tail
  have hQ2_wdir : dwalkLen (wDir G X w P) Q2 =
      dwalkLen w Q2 - (distIn G X w x0 v - distIn G X w x0 z) := by
    have heq : ∀ {u1 u2 : Fin n} (q : G.Walk u1 u2), WalkIn X q →
        (∀ a b, HasDirEdge q a b → ¬ HasDirEdge P b a) →
        dwalkLen (wDir G X w P) q =
          dwalkLen (fun a b => w a b - (distIn G X w x0 b - distIn G X w x0 a)) q := by
      intro u1 u2 q hq_in hq_nr
      induction q with
      | nil => rfl
      | @cons a b c hab q' ih =>
        have ha : a ∈ X := hq_in a (by simp)
        have hb : b ∈ X := hq_in b (by simp)
        have hnr : ¬ HasDirEdge P b a := hq_nr a b (Or.inl ⟨rfl, rfl⟩)
        have hq'_in : WalkIn X q' := fun u hu => hq_in u (by simp [hu])
        have hq'_nr : ∀ x y, HasDirEdge q' x y → ¬ HasDirEdge P y x :=
          fun x y hxy => hq_nr x y (Or.inr hxy)
        simp only [dwalkLen, wDir, ha, hb, and_self, hnr, ↓reduceIte, ih hq'_in hq'_nr]
    rw [heq Q2 hQ2_inX hQ2_no_rev, dwalkLen_diff]
  have hsubQ := shortest_path_sub G X (wDir G X w P) hwd_nn Q hQ_in hQ_len hzQ
  have htau_z := petalTau_eq_on_path G X w hw_pos hw_sym hconn hx0 ht P hP_in hP_short hz_P
  have hdz_W : distIn G W w z v ≤ dwalkLen w Q2 := distIn_le_walk G W w hw_nn Q2 hQ2_inW
  have hQ2_len : dwalkLen (wDir G X w P) Q2 =
      petalTau G X w P v / 2 - (distIn G X w x0 t - distIn G X w x0 z) / 2 := by
    have h1 : dwalkLen (wDir G X w P) Q2 =
        distIn G X (wDir G X w P) t v - distIn G X (wDir G X w P) t z := by
      linarith [hsubQ.2.1, hsubQ.2.2]
    unfold petalTau at htau_z ⊢
    linarith
  linarith

/-! ## Section 3: Telescoping-Log Weighted Ball-Growing and Local Potential -/

/-- Undirected edges of `G[X]` represented as ordered pairs `(u, v)` with `u.val < v.val`. -/
private noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (X ×ˢ X).filter (fun e => G.Adj e.1 e.2 ∧ e.1.val < e.2.val)

/-- Undirected cut edges of `G[Y]` crossing `W`. -/
private noncomputable def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) (Y W : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (edgesIn G Y).filter (fun e => (e.1 ∈ W) ≠ (e.2 ∈ W))

private lemma mem_edgesIn {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    {e : Fin n × Fin n} :
    e ∈ edgesIn G X ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ G.Adj e.1 e.2 ∧ e.1.val < e.2.val := by
  simp [edgesIn, and_assoc]

private lemma edgesIn_mono {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hsub : X ⊆ Y) : edgesIn G X ⊆ edgesIn G Y := by
  intro e he
  rw [mem_edgesIn] at he ⊢
  exact ⟨hsub he.1, hsub he.2.1, he.2.2⟩

private lemma cutEdges_sdiff {n : ℕ} (G : SimpleGraph (Fin n)) {Y W : Finset (Fin n)} :
    cutEdges G Y (Y \ W) = cutEdges G Y W := by
  ext e
  simp only [cutEdges, mem_filter, mem_edgesIn, mem_sdiff]
  constructor <;> rintro ⟨⟨h1, h2, hadj, hlt⟩, hne⟩ <;> refine ⟨⟨h1, h2, hadj, hlt⟩, ?_⟩
  · intro heq; apply hne; simp [h1, h2, heq]
  · intro heq; apply hne
    have : (e.1 ∈ W) ↔ (e.2 ∈ W) := by
      constructor <;> intro h
      · by_contra h2n
        have : e.2 ∈ Y ∧ e.2 ∉ W := ⟨h2, h2n⟩
        have : e.1 ∈ Y ∧ e.1 ∉ W := heq.mpr this
        exact this.2 h
      · by_contra h1n
        have : e.1 ∈ Y ∧ e.1 ∉ W := ⟨h1, h1n⟩
        have : e.2 ∈ Y ∧ e.2 ∉ W := heq.mp this
        exact this.2 h
    exact propext this

private lemma edgesIn_partition_sum {n : ℕ} (G : SimpleGraph (Fin n)) {Y W : Finset (Fin n)}
    (hsub : W ⊆ Y) (f : Fin n × Fin n → ℝ) :
    ∑ e ∈ edgesIn G Y, f e =
      ∑ e ∈ edgesIn G W, f e + ∑ e ∈ edgesIn G (Y \ W), f e + ∑ e ∈ cutEdges G Y W, f e := by
  have hd1 : Disjoint (edgesIn G W) (edgesIn G (Y \ W)) := by
    rw [Finset.disjoint_left]
    intro e heW heR
    exact (mem_sdiff.mp (mem_edgesIn.mp heR).1).2 (mem_edgesIn.mp heW).1
  have hd2 : Disjoint (edgesIn G W ∪ edgesIn G (Y \ W)) (cutEdges G Y W) := by
    rw [Finset.disjoint_left]
    intro e heU heC
    have hne : (e.1 ∈ W) ≠ (e.2 ∈ W) := (mem_filter.mp heC).2
    rcases mem_union.mp heU with heW | heR
    · have h1 := (mem_edgesIn.mp heW).1
      have h2 := (mem_edgesIn.mp heW).2.1
      exact hne (propext ⟨fun _ => h2, fun _ => h1⟩)
    · have h1 := (mem_sdiff.mp (mem_edgesIn.mp heR).1).2
      have h2 := (mem_sdiff.mp (mem_edgesIn.mp heR).2.1).2
      exact hne (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
  have hunion : edgesIn G Y = edgesIn G W ∪ edgesIn G (Y \ W) ∪ cutEdges G Y W := by
    ext e
    simp only [mem_union, cutEdges, mem_filter, mem_edgesIn, mem_sdiff]
    constructor
    · rintro ⟨h1, h2, hadj, hlt⟩
      by_cases hw1 : e.1 ∈ W <;> by_cases hw2 : e.2 ∈ W
      · exact Or.inl (Or.inl ⟨hw1, hw2, hadj, hlt⟩)
      · exact Or.inr ⟨⟨h1, h2, hadj, hlt⟩, fun h => hw2 (h.mp hw1)⟩
      · exact Or.inr ⟨⟨h1, h2, hadj, hlt⟩, fun h => hw1 (h.mpr hw2)⟩
      · exact Or.inl (Or.inr ⟨⟨h1, hw1⟩, ⟨h2, hw2⟩, hadj, hlt⟩)
    · rintro ((⟨hw1, hw2, hadj, hlt⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩, hadj, hlt⟩) | ⟨hY, _⟩)
      · exact ⟨hsub hw1, hsub hw2, hadj, hlt⟩
      · exact ⟨h1, h2, hadj, hlt⟩
      · exact hY
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]

private lemma edgesIn_partition_card {n : ℕ} (G : SimpleGraph (Fin n)) {Y W : Finset (Fin n)}
    (hsub : W ⊆ Y) :
    (edgesIn G Y).card =
      (edgesIn G W).card + (edgesIn G (Y \ W)).card + (cutEdges G Y W).card := by
  have h := edgesIn_partition_sum G hsub (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- Integer floor base-2 logarithm. -/
private def binLog : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + binLog ((n + 2) / 2)

private lemma lt_two_pow_binLog_succ (k : ℕ) : k < 2 ^ (binLog k + 1) := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [binLog]
    | 1 => simp [binLog]
    | n + 2 =>
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have h1 := ih ((n + 2) / 2) hlt
      simp only [binLog]
      have hpow : 2 ^ (1 + binLog ((n + 2) / 2) + 1) = 2 * 2 ^ (binLog ((n + 2) / 2) + 1) := by
        rw [show 1 + binLog ((n + 2) / 2) + 1 = (binLog ((n + 2) / 2) + 1) + 1 by omega,
          pow_succ, mul_comm]
      omega

private lemma two_pow_binLog_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ binLog k ≤ k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 => simp [binLog]
    | n + 2 =>
      have hlt : (n + 2) / 2 < n + 2 := by omega
      have hge : 1 ≤ (n + 2) / 2 := by omega
      have h1 := ih ((n + 2) / 2) hlt hge
      simp only [binLog]
      have hpow : 2 ^ (1 + binLog ((n + 2) / 2)) = 2 * 2 ^ binLog ((n + 2) / 2) := by
        rw [add_comm, pow_succ, mul_comm]
      omega

private lemma log_sub_ge_div {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / B ≤ Real.log B - Real.log A := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have h1 := Real.log_le_sub_one_of_pos (div_pos hA hB)
  rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)] at h1
  have h2 : (B - A) / B = 1 - A / B := by field_simp
  linarith

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (16 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
  have hexp : (2 : ℝ) < Real.exp (3 / 4) := by
    have hpos : 0 < Real.exp (3 / 4) := Real.exp_pos _
    have h4 : (Real.exp (3 / 4)) ^ 4 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hle
    push Not at hle
    have hpow : (Real.exp (3 / 4)) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (le_of_lt hpos) hle 4
    norm_num at hpow
    linarith
  have hlog := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

private lemma two_lt_log_sixteen : (2 : ℝ) < Real.log 16 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 < 16 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) h2
  rwa [Real.log_exp] at hlog

private lemma exp_neg_one_gt_quarter : (1 / 4 : ℝ) < Real.exp (-1) := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt hpos (by linarith)

/-- Sorted breakpoints of `F ∩ (a, b)` together with endpoints `a < b`. -/
private lemma sorted_breakpoints (F : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ (L : List ℝ) (hlen : 2 ≤ L.length), L.Pairwise (· < ·) ∧
      L[0]'(by omega) = a ∧ L[L.length - 1]'(by omega) = b ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i]'(by omega) < L[i + 1]'hi ∧
        ∀ x ∈ F, ¬ (L[i]'(by omega) < x ∧ x < L[i + 1]'hi) := by
  let S : Finset ℝ := (F.filter (fun x => a < x ∧ x < b)) ∪ {a, b}
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≤ ·)
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcard : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := Finset.subset_union_right
    have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
    linarith [Finset.card_le_card hsub]
  have hlen2 : 2 ≤ L.length := by omega
  have hpw : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
    exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem_iff : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hbound : ∀ x ∈ S, a ≤ x ∧ x ≤ b := by
    intro x hx
    simp only [S, mem_union, mem_filter, mem_insert, mem_singleton] at hx
    rcases hx with ⟨_, h1, h2⟩ | rfl | rfl
    · exact ⟨le_of_lt h1, le_of_lt h2⟩
    · exact ⟨le_rfl, le_of_lt hab⟩
    · exact ⟨le_of_lt hab, le_rfl⟩
  have hget_lt : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i < j → L[i]'hi < L[j]'hj := fun {i j} hi hj hij =>
    (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have h0_eq : L[0]'(by omega) = a := by
    have h0S : L[0]'(by omega) ∈ S := (hmem_iff _).mp (List.getElem_mem _)
    have hge : a ≤ L[0]'(by omega) := (hbound _ h0S).1
    have haL : a ∈ L := (hmem_iff a).mpr haS
    rcases List.getElem_of_mem haL with ⟨j, hj, hja⟩
    have hle : L[0]'(by omega) ≤ L[j]'hj := by
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact le_of_lt (hget_lt (by omega) hj (by omega))
    linarith
  have hlast_eq : L[L.length - 1]'(by omega) = b := by
    have hlastS : L[L.length - 1]'(by omega) ∈ S := (hmem_iff _).mp (List.getElem_mem _)
    have hle : L[L.length - 1]'(by omega) ≤ b := (hbound _ hlastS).2
    have hbL : b ∈ L := (hmem_iff b).mpr hbS
    rcases List.getElem_of_mem hbL with ⟨j, hj, hjb⟩
    have hge : L[j]'hj ≤ L[L.length - 1]'(by omega) := by
      by_cases hjl : j = L.length - 1
      · subst hjl; exact le_rfl
      · exact le_of_lt (hget_lt hj (by omega) (by omega))
    linarith
  refine ⟨L, hlen2, hpw, h0_eq, hlast_eq, ?_⟩
  intro i hi
  refine ⟨hget_lt (by omega) hi (by omega), ?_⟩
  intro x hxF ⟨h1, h2⟩
  have h0_le : a ≤ L[i]'(by omega) := (hbound _ ((hmem_iff _).mp (List.getElem_mem _))).1
  have h1_le : L[i + 1]'hi ≤ b := (hbound _ ((hmem_iff _).mp (List.getElem_mem _))).2
  have hxS : x ∈ S := by
    simp only [S, mem_union, mem_filter]
    exact Or.inl ⟨hxF, lt_of_le_of_lt h0_le h1, lt_of_lt_of_le h2 h1_le⟩
  rcases List.getElem_of_mem ((hmem_iff x).mpr hxS) with ⟨j, hj, hjx⟩
  rw [← hjx] at h1 h2
  have hij : i < j := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ h1
    · exact absurd (hget_lt hj (by omega) hlt) (not_lt_of_gt h1)
  have hji : j < i + 1 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ h2
    · exact absurd (hget_lt hi hj hlt) (not_lt_of_gt h2)
  omega

/-- Continuous piecewise-linear volume of edge `e` at radius `z` for short threshold `M`. -/
private noncomputable def edgeVol {n : ℕ} (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (M z : ℝ) (e : Fin n × Fin n) : ℝ :=
  let lo := min (f e.1) (f e.2)
  let hi := max (f e.1) (f e.2)
  if hi ≤ z then 1
  else if lo ≤ z ∧ w e.1 e.2 ≤ M then (z - lo) / (4 * w e.1 e.2)
  else 0

private noncomputable def volAt {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (M z : ℝ) : ℝ :=
  ∑ e ∈ edgesIn G Y, edgeVol f w M z e

private lemma telescoping_sum_range (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (g (i + 1) - g i) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Telescoping-log averaging on `[s, t]` for a `4`-Lipschitz coordinate `f`. -/
private lemma exists_good_ball_interval {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hlip : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → |f u - f v| ≤ 4 * w u v)
    {M s t V_lo V_hi B : ℝ} (hst : s < t)
    (hVlo_pos : 0 < V_lo) (hVlo : V_lo ≤ volAt G Y f w M s)
    (hVhi : volAt G Y f w M t ≤ V_hi)
    (hB : Real.log V_hi - Real.log V_lo ≤ B) :
    ∃ r : ℝ, s < r ∧ r < t ∧ (∀ v ∈ Y, f v ≠ r) ∧
      let S := Y.filter (fun v => f v ≤ r)
      let Cs := (cutEdges G Y S).filter (fun e => w e.1 e.2 ≤ M)
      (t - s) * (∑ e ∈ Cs, 1 / (4 * w e.1 e.2)) ≤
        B * ((edgesIn G S).card + Cs.card : ℝ) := by
  rcases sorted_breakpoints (Y.image f) hst with ⟨L, hlen2, hpw, hL0, hLlast, hLstep⟩
  let q := L.length - 1
  have hq_pos : 1 ≤ q := by omega
  let getL : ℕ → ℝ := fun i => if hi : i < L.length then L[i]'hi else t
  have hgetL_eq : ∀ (i : ℕ) (hi : i < L.length), getL i = L[i]'hi := fun i hi => by
    simp [getL, hi]
  have hgetL_0 : getL 0 = s := by rw [hgetL_eq 0 (by omega), hL0]
  have hgetL_q : getL q = t := by rw [hgetL_eq q (by omega), hLlast]
  have hvol_mono : ∀ z1 z2, z1 ≤ z2 → volAt G Y f w M z1 ≤ volAt G Y f w M z2 := by
    intro z1 z2 hz
    apply Finset.sum_le_sum
    intro e he
    have he' := mem_edgesIn.mp he
    have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
    have hdiff : max (f e.1) (f e.2) - min (f e.1) (f e.2) ≤ 4 * w e.1 e.2 := by
      have h1 := hlip e.1 he'.1 e.2 he'.2.1 he'.2.2.1
      rw [abs_le] at h1
      rcases le_total (f e.1) (f e.2) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; linarith
      · rw [max_eq_left hle, min_eq_right hle]; linarith
    unfold edgeVol
    dsimp only
    by_cases h1 : max (f e.1) (f e.2) ≤ z1
    · have h1' : max (f e.1) (f e.2) ≤ z2 := le_trans h1 hz
      simp only [h1, h1', ↓reduceIte, le_rfl]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : max (f e.1) (f e.2) ≤ z2
      · simp only [h2, ↓reduceIte]
        by_cases h3 : min (f e.1) (f e.2) ≤ z1 ∧ w e.1 e.2 ≤ M
        · simp only [h3, and_self, ↓reduceIte]
          exact (div_le_one (by linarith)).mpr (by linarith [h3.1])
        · simp only [h3, ↓reduceIte]; norm_num
      · simp only [h2, ↓reduceIte]
        by_cases h3 : min (f e.1) (f e.2) ≤ z1 ∧ w e.1 e.2 ≤ M
        · have h4 : min (f e.1) (f e.2) ≤ z2 ∧ w e.1 e.2 ≤ M := ⟨le_trans h3.1 hz, h3.2⟩
          simp only [h3, h4, and_self, ↓reduceIte]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        · simp only [h3, ↓reduceIte]
          by_cases h4 : min (f e.1) (f e.2) ≤ z2 ∧ w e.1 e.2 ≤ M
          · simp only [h4, and_self, ↓reduceIte]
            exact div_nonneg (by linarith [h4.1]) (by linarith)
          · simp only [h4, ↓reduceIte, le_rfl]
  by_contra hnone
  push Not at hnone
  have hstep_ineq : ∀ i ∈ Finset.range q,
      (getL (i + 1) - getL i) * (B / (t - s)) <
        Real.log (volAt G Y f w M (getL (i + 1))) - Real.log (volAt G Y f w M (getL i)) := by
    intro i hi_mem
    have hi : i + 1 < L.length := by
      have := Finset.mem_range.mp hi_mem; omega
    have hi0 : i < L.length := by omega
    have hstep := hLstep i hi
    have hz0 : getL i = L[i]'hi0 := hgetL_eq i hi0
    have hz1 : getL (i + 1) = L[i + 1]'hi := hgetL_eq (i + 1) hi
    let z0 := getL i
    let z1 := getL (i + 1)
    have hz_lt : z0 < z1 := by simpa [z0, z1, hz0, hz1] using hstep.1
    have hno_pt : ∀ v ∈ Y, ¬ (z0 < f v ∧ f v < z1) := by
      intro v hv
      simpa [z0, z1, hz0, hz1] using hstep.2 (f v) (Finset.mem_image_of_mem f hv)
    let rm := (z0 + z1) / 2
    have hs_le_z0 : s ≤ z0 := by
      rw [← hL0]
      by_cases hi_eq : i = 0
      · subst hi_eq; simp [z0, hz0]
      · have hlt := (List.pairwise_iff_getElem.mp hpw) 0 i (by omega) hi0 (by omega)
        simpa [z0, hz0] using le_of_lt hlt
    have hz1_le_t : z1 ≤ t := by
      rw [← hLlast]
      by_cases hi_eq : i + 1 = L.length - 1
      · simp [z1, hz1, hi_eq]
      · have hlt := (List.pairwise_iff_getElem.mp hpw) (i + 1) (L.length - 1)
          hi (by omega) (by omega)
        simpa [z1, hz1] using le_of_lt hlt
    have hrm_gt : s < rm := by dsimp only [rm]; linarith
    have hrm_lt : rm < t := by dsimp only [rm]; linarith
    have hrm_ne : ∀ v ∈ Y, f v ≠ rm := by
      intro v hv heq
      dsimp only [rm] at heq
      exact hno_pt v hv ⟨by linarith, by linarith⟩
    let S := Y.filter (fun v => f v ≤ rm)
    let Cs := (cutEdges G Y S).filter (fun e => w e.1 e.2 ≤ M)
    have hfail := hnone rm hrm_gt hrm_lt hrm_ne
    let Vleft := volAt G Y f w M z0
    let Vright := ∑ e ∈ edgesIn G Y,
      let lo := min (f e.1) (f e.2)
      let hi := max (f e.1) (f e.2)
      if hi ≤ z0 then 1
      else if lo ≤ z0 ∧ w e.1 e.2 ≤ M then (z1 - lo) / (4 * w e.1 e.2)
      else 0
    have hmem_S : ∀ v ∈ Y, (v ∈ S ↔ f v ≤ z0) := by
      intro v hv
      simp only [S, mem_filter, hv, true_and]
      constructor
      · intro hle
        dsimp only [rm] at hle
        by_contra hgt; push Not at hgt
        exact hno_pt v hv ⟨hgt, by linarith⟩
      · intro hle; dsimp only [rm]; linarith
    have hnot_S : ∀ v ∈ Y, (v ∉ S ↔ z1 ≤ f v) := by
      intro v hv
      rw [hmem_S v hv]
      constructor
      · intro hgt; push Not at hgt
        by_contra hlt; push Not at hlt
        exact hno_pt v hv ⟨hgt, hlt⟩
      · intro hge; linarith
    have hmem_Cs : ∀ e ∈ edgesIn G Y,
        (e ∈ Cs ↔ ¬ max (f e.1) (f e.2) ≤ z0 ∧ min (f e.1) (f e.2) ≤ z0 ∧ w e.1 e.2 ≤ M) := by
      intro e he
      have he' := mem_edgesIn.mp he
      have h1S := hmem_S e.1 he'.1
      have h2S := hmem_S e.2 he'.2.1
      simp only [Cs, cutEdges, mem_filter, he, true_and]
      constructor
      · rintro ⟨hne, hwM⟩
        refine ⟨?_, ?_, hwM⟩
        · intro hmax
          have h1 : f e.1 ≤ z0 := le_trans (le_max_left _ _) hmax
          have h2 : f e.2 ≤ z0 := le_trans (le_max_right _ _) hmax
          exact hne (propext ⟨fun _ => h2S.mpr h2, fun _ => h1S.mpr h1⟩)
        · by_contra hmin; push Not at hmin
          have h1 : ¬ f e.1 ≤ z0 := by linarith [min_le_left (f e.1) (f e.2)]
          have h2 : ¬ f e.2 ≤ z0 := by linarith [min_le_right (f e.1) (f e.2)]
          exact hne (propext ⟨fun h => absurd (h1S.mp h) h1, fun h => absurd (h2S.mp h) h2⟩)
      · rintro ⟨hmax, hmin, hwM⟩
        refine ⟨?_, hwM⟩
        intro heq
        rcases le_total (f e.1) (f e.2) with hle | hle
        · rw [min_eq_left hle] at hmin
          rw [max_eq_right hle] at hmax
          have h1 : e.1 ∈ S := h1S.mpr hmin
          have h2 : e.2 ∈ S := heq.mp h1
          exact hmax (h2S.mp h2)
        · rw [min_eq_right hle] at hmin
          rw [max_eq_left hle] at hmax
          have h2 : e.2 ∈ S := h2S.mpr hmin
          have h1 : e.1 ∈ S := heq.mpr h2
          exact hmax (h1S.mp h1)
    have hVdiff : Vright - Vleft = (z1 - z0) * ∑ e ∈ Cs, 1 / (4 * w e.1 e.2) := by
      have hsub : Vright - Vleft = ∑ e ∈ edgesIn G Y,
          if ¬ max (f e.1) (f e.2) ≤ z0 ∧ min (f e.1) (f e.2) ≤ z0 ∧ w e.1 e.2 ≤ M
          then (z1 - z0) * (1 / (4 * w e.1 e.2)) else 0 := by
        simp only [Vright, Vleft, volAt, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e he
        unfold edgeVol
        dsimp only
        by_cases h1 : max (f e.1) (f e.2) ≤ z0
        · simp only [h1, not_true_eq_false, false_and, ↓reduceIte]; ring
        · simp only [h1, not_false_eq_true, true_and, ↓reduceIte]
          by_cases h2 : min (f e.1) (f e.2) ≤ z0 ∧ w e.1 e.2 ≤ M
          · simp only [h2, and_self, ↓reduceIte]; ring
          · simp only [h2, ↓reduceIte]; ring
      rw [hsub, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨he, hcond⟩; exact (hmem_Cs e he).mpr hcond
      · intro heC
        have heY : e ∈ edgesIn G Y := (mem_filter.mp (mem_filter.mp heC).1).1
        exact ⟨heY, (hmem_Cs e heY).mp heC⟩
    have hVright_le_next : Vright ≤ volAt G Y f w M z1 := by
      apply Finset.sum_le_sum
      intro e he
      have he' := mem_edgesIn.mp he
      have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
      have hdiff : max (f e.1) (f e.2) - min (f e.1) (f e.2) ≤ 4 * w e.1 e.2 := by
        have h1 := hlip e.1 he'.1 e.2 he'.2.1 he'.2.2.1
        rw [abs_le] at h1
        rcases le_total (f e.1) (f e.2) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; linarith
        · rw [max_eq_left hle, min_eq_right hle]; linarith
      unfold edgeVol
      dsimp only
      by_cases h1 : max (f e.1) (f e.2) ≤ z0
      · have h1' : max (f e.1) (f e.2) ≤ z1 := by linarith
        simp only [h1, h1', ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]
        have hhi_ge : z1 ≤ max (f e.1) (f e.2) := by
          rcases le_total (f e.1) (f e.2) with hle | hle
          · rw [max_eq_right hle] at h1 ⊢
            exact (hnot_S e.2 he'.2.1).mp (fun h => h1 ((hmem_S e.2 he'.2.1).mp h))
          · rw [max_eq_left hle] at h1 ⊢
            exact (hnot_S e.1 he'.1).mp (fun h => h1 ((hmem_S e.1 he'.1).mp h))
        by_cases h2 : min (f e.1) (f e.2) ≤ z0 ∧ w e.1 e.2 ≤ M
        · have h2' : min (f e.1) (f e.2) ≤ z1 ∧ w e.1 e.2 ≤ M := ⟨by linarith [h2.1], h2.2⟩
          simp only [h2, and_self, ↓reduceIte]
          by_cases h3 : max (f e.1) (f e.2) ≤ z1
          · simp only [h3, ↓reduceIte]
            exact (div_le_one (by linarith)).mpr (by linarith)
          · simp only [h3, h2', and_self, ↓reduceIte, le_rfl]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : max (f e.1) (f e.2) ≤ z1
          · simp only [h3, ↓reduceIte]; norm_num
          · simp only [h3, ↓reduceIte]
            by_cases h4 : min (f e.1) (f e.2) ≤ z1 ∧ w e.1 e.2 ≤ M
            · simp only [h4, and_self, ↓reduceIte]
              exact div_nonneg (by linarith [h4.1]) (by linarith)
            · simp only [h4, ↓reduceIte, le_rfl]
    have hVright_le_D : Vright ≤ ((edgesIn G S).card + Cs.card : ℝ) := by
      have hdisj : Disjoint (edgesIn G S) Cs := by
        rw [Finset.disjoint_left]
        intro e heS heC
        have he' := mem_edgesIn.mp heS
        have hne := (mem_filter.mp (mem_filter.mp heC).1).2
        exact hne (propext ⟨fun _ => he'.2.1, fun _ => he'.1⟩)
      have hcard_eq : ((edgesIn G S).card + Cs.card : ℝ) =
          ∑ e ∈ edgesIn G Y, if e ∈ edgesIn G S ∪ Cs then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        have hsub : edgesIn G S ∪ Cs ⊆ edgesIn G Y := by
          intro e he
          rcases mem_union.mp he with heS | heC
          · exact edgesIn_mono (Finset.filter_subset _ Y) heS
          · exact (mem_filter.mp (mem_filter.mp heC).1).1
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.card_union_of_disjoint hdisj]
        push_cast; rfl
      rw [hcard_eq]
      apply Finset.sum_le_sum
      intro e he
      have he' := mem_edgesIn.mp he
      have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
      have hdiff : max (f e.1) (f e.2) - min (f e.1) (f e.2) ≤ 4 * w e.1 e.2 := by
        have h1 := hlip e.1 he'.1 e.2 he'.2.1 he'.2.2.1
        rw [abs_le] at h1
        rcases le_total (f e.1) (f e.2) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; linarith
        · rw [max_eq_left hle, min_eq_right hle]; linarith
      dsimp only
      by_cases h1 : max (f e.1) (f e.2) ≤ z0
      · have hmemU : e ∈ edgesIn G S ∪ Cs := by
          apply mem_union_left
          rw [mem_edgesIn]
          exact ⟨(hmem_S e.1 he'.1).mpr (le_trans (le_max_left _ _) h1),
            (hmem_S e.2 he'.2.1).mpr (le_trans (le_max_right _ _) h1), he'.2.2⟩
        simp only [h1, hmemU, ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : min (f e.1) (f e.2) ≤ z0 ∧ w e.1 e.2 ≤ M
        · have hmemU : e ∈ edgesIn G S ∪ Cs :=
            mem_union_right _ ((hmem_Cs e he).mpr ⟨h1, h2.1, h2.2⟩)
          simp only [h2, hmemU, ↓reduceIte]
          have hhi_ge : z1 ≤ max (f e.1) (f e.2) := by
            rcases le_total (f e.1) (f e.2) with hle | hle
            · rw [max_eq_right hle] at h1 ⊢
              exact (hnot_S e.2 he'.2.1).mp (fun h => h1 ((hmem_S e.2 he'.2.1).mp h))
            · rw [max_eq_left hle] at h1 ⊢
              exact (hnot_S e.1 he'.1).mp (fun h => h1 ((hmem_S e.1 he'.1).mp h))
          exact (div_le_one (by linarith)).mpr (by linarith)
        · simp only [h2, ↓reduceIte]
          split_ifs <;> norm_num
    have hVleft_pos : 0 < Vleft := lt_of_lt_of_le hVlo_pos (le_trans hVlo (hvol_mono s z0 hs_le_z0))
    have hVleft_le_right : Vleft ≤ Vright := by
      have hsum_nn : 0 ≤ ∑ e ∈ Cs, 1 / (4 * w e.1 e.2) := by
        apply Finset.sum_nonneg
        intro e he
        have he' := mem_edgesIn.mp (mem_filter.mp (mem_filter.mp he).1).1
        exact div_nonneg zero_le_one (by linarith [hw_pos e.1 e.2 he'.2.2.1])
      have : 0 ≤ (z1 - z0) * ∑ e ∈ Cs, 1 / (4 * w e.1 e.2) :=
        mul_nonneg (by linarith) hsum_nn
      linarith
    have hVright_pos : 0 < Vright := lt_of_lt_of_le hVleft_pos hVleft_le_right
    have hD_pos : 0 < ((edgesIn G S).card + Cs.card : ℝ) := lt_of_lt_of_le hVright_pos hVright_le_D
    have h1 : (z1 - z0) * (B / (t - s)) <
        (Vright - Vleft) / ((edgesIn G S).card + Cs.card : ℝ) := by
      rw [hVdiff, mul_div_assoc]
      apply mul_lt_mul_of_pos_left _ (by linarith)
      rw [div_lt_div_iff₀ (by linarith) hD_pos]
      linarith
    have h2 : (Vright - Vleft) / ((edgesIn G S).card + Cs.card : ℝ) ≤ (Vright - Vleft) / Vright :=
      div_le_div_of_nonneg_left (by linarith) hVright_pos hVright_le_D
    have h3 : (Vright - Vleft) / Vright ≤ Real.log Vright - Real.log Vleft :=
      log_sub_ge_div hVleft_pos hVleft_le_right
    have h4 : Real.log Vright ≤ Real.log (volAt G Y f w M z1) :=
      Real.log_le_log hVright_pos hVright_le_next
    linarith
  have hsum_lt :
      ∑ i ∈ Finset.range q, (getL (i + 1) - getL i) * (B / (t - s)) <
        ∑ i ∈ Finset.range q,
          (Real.log (volAt G Y f w M (getL (i + 1))) - Real.log (volAt G Y f w M (getL i))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hstep_ineq
  have hlhs : ∑ i ∈ Finset.range q, (getL (i + 1) - getL i) * (B / (t - s)) = B := by
    rw [← Finset.sum_mul, telescoping_sum_range, hgetL_q, hgetL_0]
    field_simp [ne_of_gt (sub_pos.mpr hst)]
  have hrhs :
      ∑ i ∈ Finset.range q,
        (Real.log (volAt G Y f w M (getL (i + 1))) - Real.log (volAt G Y f w M (getL i))) =
      Real.log (volAt G Y f w M t) - Real.log (volAt G Y f w M s) := by
    rw [telescoping_sum_range (fun i => Real.log (volAt G Y f w M (getL i))), hgetL_q, hgetL_0]
  have hrhs_le : Real.log (volAt G Y f w M t) - Real.log (volAt G Y f w M s) ≤ B := by
    have hs_pos : 0 < volAt G Y f w M s := lt_of_lt_of_le hVlo_pos hVlo
    have ht_pos : 0 < volAt G Y f w M t := lt_of_lt_of_le hs_pos (hvol_mono s t (le_of_lt hst))
    have h1 := Real.log_le_log ht_pos hVhi
    have h2 := Real.log_le_log hVlo_pos hVlo
    linarith
  linarith

/-- One-sided ball in `Y` under `f`, either non-strict (`f v ≤ r`) or strict (`f v < r`). -/
private noncomputable def ballSet {n : ℕ} (Y : Finset (Fin n)) (f : Fin n → ℝ)
    (r : ℝ) (strict : Bool) : Finset (Fin n) :=
  Y.filter (fun v => if strict then f v < r else f v ≤ r)

private lemma ballSet_mono {n : ℕ} (Y : Finset (Fin n)) (f : Fin n → ℝ) (strict : Bool)
    {r1 r2 : ℝ} (hle : r1 ≤ r2) : ballSet Y f r1 strict ⊆ ballSet Y f r2 strict := by
  intro v hv
  simp only [ballSet, mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> linarith

private lemma ballSet_eq_le_of_ne {n : ℕ} (Y : Finset (Fin n)) (f : Fin n → ℝ) (strict : Bool)
    {r : ℝ} (hne : ∀ v ∈ Y, f v ≠ r) :
    ballSet Y f r strict = Y.filter (fun v => f v ≤ r) := by
  ext v
  simp only [ballSet, mem_filter]
  cases strict
  · simp
  · simp only [↓reduceIte, and_congr_right_iff]
    intro hv
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hne v hv)⟩

/-- Unit potential term `k * (log k + u)` (0 for `k = 0`). -/
private noncomputable def phiUnit (u : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) * (Real.log k + u)

/-- Full local potential `Φ(k) = 65536 * L * phiUnit u k`. -/
private noncomputable def phiPot (u : ℝ) (L k : ℕ) : ℝ :=
  (65536 : ℝ) * (L : ℝ) * phiUnit u k

private lemma phiUnit_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ phiUnit u k := by
  unfold phiUnit
  split_ifs with hk
  · exact le_rfl
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hk1) hu)

private lemma phiUnit_sub_ge_base {u : ℝ} (hu : 0 ≤ u) {mY mR c : ℕ}
    (hsum : mR + c = mY) :
    (c : ℝ) * u ≤ phiUnit u mY - phiUnit u mR := by
  by_cases hY : mY = 0
  · have hc0 : c = 0 := by omega
    have hR0 : mR = 0 := by omega
    simp [phiUnit, hY, hc0, hR0]
  · have hY_pos : (1 : ℝ) ≤ mY := by exact_mod_cast Nat.pos_of_ne_zero hY
    have hlogY : 0 ≤ Real.log mY := Real.log_nonneg hY_pos
    have hcast : (mY : ℝ) = (mR : ℝ) + (c : ℝ) := by exact_mod_cast hsum.symm
    by_cases hR : mR = 0
    · simp only [phiUnit, hY, hR, ↓reduceIte, sub_zero]
      have hcY : (mY : ℝ) = c := by linarith [show (mR : ℝ) = 0 by exact_mod_cast hR]
      have hc_nn : (0 : ℝ) ≤ c := by positivity
      nlinarith
    · simp only [phiUnit, hY, hR, ↓reduceIte]
      have hR_pos : (0 : ℝ) < mR := by exact_mod_cast Nat.pos_of_ne_zero hR
      have hR_le : (mR : ℝ) ≤ mY := by exact_mod_cast (show mR ≤ mY by omega)
      have hlog_le : Real.log mR ≤ Real.log mY := Real.log_le_log hR_pos hR_le
      nlinarith [show (0 : ℝ) ≤ c by positivity]

private lemma phiUnit_drop_general {u K : ℝ} (hu : 2 < u) (hK_ge : 1 ≤ K) (hK_le : K ≤ 2 * u)
    {mY mW mR cS cL : ℕ} (hsum : mW + mR + (cS + cL) = mY)
    (hmW_le : (mW : ℝ) ≤ 2 * (mY : ℝ) * Real.exp (-K)) :
    (K / 4) * ((mW : ℝ) + (cS : ℝ)) + u * (cL : ℝ) ≤
      phiUnit u mY - phiUnit u mW - phiUnit u mR := by
  by_cases hY : mY = 0
  · have : mW = 0 ∧ mR = 0 ∧ cS = 0 ∧ cL = 0 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩
    simp [phiUnit, hY]
  · have hY_pos : (0 : ℝ) < mY := by exact_mod_cast Nat.pos_of_ne_zero hY
    have hY_ge1 : (1 : ℝ) ≤ mY := by exact_mod_cast Nat.pos_of_ne_zero hY
    have hlogY : 0 ≤ Real.log mY := Real.log_nonneg hY_ge1
    have hcast : (mY : ℝ) = (mW : ℝ) + (mR : ℝ) + (cS : ℝ) + (cL : ℝ) := by
      have : mW + mR + cS + cL = mY := by omega
      exact_mod_cast this.symm
    have hmR_term : phiUnit u mR ≤ (mR : ℝ) * (Real.log mY + u) := by
      by_cases hR : mR = 0
      · simp [phiUnit, hR]
      · simp only [phiUnit, hR, ↓reduceIte]
        have hR_pos : (0 : ℝ) < mR := by exact_mod_cast Nat.pos_of_ne_zero hR
        have hR_le : (mR : ℝ) ≤ mY := by exact_mod_cast (show mR ≤ mY by omega)
        have hlog_le : Real.log mR ≤ Real.log mY := Real.log_le_log hR_pos hR_le
        nlinarith
    have hmW_term : (mW : ℝ) * (K / 4) ≤ (mW : ℝ) * (Real.log mY + u) - phiUnit u mW := by
      by_cases hW : mW = 0
      · simp [phiUnit, hW]
      · simp only [phiUnit, hW, ↓reduceIte]
        have hW_pos : (0 : ℝ) < mW := by exact_mod_cast Nat.pos_of_ne_zero hW
        have hlogW : Real.log mW ≤ Real.log (2 * (mY : ℝ) * Real.exp (-K)) :=
          Real.log_le_log hW_pos hmW_le
        have hlog_rhs : Real.log (2 * (mY : ℝ) * Real.exp (-K)) =
            Real.log 2 + Real.log mY - K := by
          rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
            Real.log_mul (by norm_num) (ne_of_gt hY_pos), Real.log_exp]
          ring
        have hdiff : K / 4 ≤ Real.log mY - Real.log mW := by
          linarith [log_two_lt_three_quarters]
        nlinarith
    have hc_term : (cS : ℝ) * (K / 4) + (cL : ℝ) * u ≤
        ((cS : ℝ) + (cL : ℝ)) * (Real.log mY + u) := by
      have hcS_nn : (0 : ℝ) ≤ cS := by positivity
      have hcL_nn : (0 : ℝ) ≤ cL := by positivity
      nlinarith
    have hphiY : phiUnit u mY = (mY : ℝ) * (Real.log mY + u) := by simp [phiUnit, hY]
    have hsplit : (mY : ℝ) * (Real.log mY + u) =
        (mW : ℝ) * (Real.log mY + u) + (mR : ℝ) * (Real.log mY + u) +
        ((cS : ℝ) + (cL : ℝ)) * (Real.log mY + u) := by
      rw [hcast]; ring
    linarith

private lemma volAt_ge_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) (strict : Bool) (M z : ℝ) :
    ((edgesIn G (ballSet Y f z strict)).card : ℝ) ≤ volAt G Y f w M z := by
  have hsub : edgesIn G (ballSet Y f z strict) ⊆ edgesIn G Y :=
    edgesIn_mono (Finset.filter_subset _ Y)
  have hcard : ((edgesIn G (ballSet Y f z strict)).card : ℝ) =
      ∑ e ∈ edgesIn G Y, if e ∈ edgesIn G (ballSet Y f z strict) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hcard]
  apply Finset.sum_le_sum
  intro e he
  have he' := mem_edgesIn.mp he
  have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
  by_cases h1 : e ∈ edgesIn G (ballSet Y f z strict)
  · simp only [h1, ↓reduceIte]
    have h1' := mem_edgesIn.mp h1
    have hf1 : f e.1 ≤ z := by
      have := (mem_filter.mp h1'.1).2
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> linarith
    have hf2 : f e.2 ≤ z := by
      have := (mem_filter.mp h1'.2.1).2
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> linarith
    have hmax : max (f e.1) (f e.2) ≤ z := max_le hf1 hf2
    simp only [edgeVol, hmax, ↓reduceIte, le_rfl]
  · simp only [h1, ↓reduceIte]
    unfold edgeVol; dsimp only
    by_cases h2 : max (f e.1) (f e.2) ≤ z
    · simp only [h2, ↓reduceIte]; norm_num
    · simp only [h2, ↓reduceIte]
      by_cases h3 : min (f e.1) (f e.2) ≤ z ∧ w e.1 e.2 ≤ M
      · simp only [h3, and_self, ↓reduceIte]; exact div_nonneg (by linarith [h3.1]) (by linarith)
      · simp only [h3, ↓reduceIte, le_rfl]

private lemma volAt_le_edgesIn_shifted {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hlip : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → |f u - f v| ≤ 4 * w u v)
    (strict : Bool) {M tp bp : ℝ} (hM_nn : 0 ≤ M) (hshift : tp + 4 * M < bp) :
    volAt G Y f w M tp ≤ ((edgesIn G (ballSet Y f bp strict)).card : ℝ) := by
  have hsub : edgesIn G (ballSet Y f bp strict) ⊆ edgesIn G Y :=
    edgesIn_mono (Finset.filter_subset _ Y)
  have hcard : ((edgesIn G (ballSet Y f bp strict)).card : ℝ) =
      ∑ e ∈ edgesIn G Y, if e ∈ edgesIn G (ballSet Y f bp strict) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [hcard]
  apply Finset.sum_le_sum
  intro e he
  have he' := mem_edgesIn.mp he
  have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
  have hdiff : max (f e.1) (f e.2) - min (f e.1) (f e.2) ≤ 4 * w e.1 e.2 := by
    have h1 := hlip e.1 he'.1 e.2 he'.2.1 he'.2.2.1
    rw [abs_le] at h1
    rcases le_total (f e.1) (f e.2) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; linarith
    · rw [max_eq_left hle, min_eq_right hle]; linarith
  have hmem_of_lt : max (f e.1) (f e.2) < bp → e ∈ edgesIn G (ballSet Y f bp strict) := by
    intro hlt
    rw [mem_edgesIn]
    refine ⟨?_, ?_, he'.2.2⟩
    · simp only [ballSet, mem_filter]
      refine ⟨he'.1, ?_⟩
      have : f e.1 < bp := lt_of_le_of_lt (le_max_left _ _) hlt
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · simp only [ballSet, mem_filter]
      refine ⟨he'.2.1, ?_⟩
      have : f e.2 < bp := lt_of_le_of_lt (le_max_right _ _) hlt
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  unfold edgeVol; dsimp only
  by_cases h1 : max (f e.1) (f e.2) ≤ tp
  · have hlt : max (f e.1) (f e.2) < bp := by linarith
    have hmem := hmem_of_lt hlt
    simp only [h1, hmem, ↓reduceIte, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : min (f e.1) (f e.2) ≤ tp ∧ w e.1 e.2 ≤ M
    · have hlt : max (f e.1) (f e.2) < bp := by linarith [h2.1, h2.2]
      have hmem := hmem_of_lt hlt
      simp only [h2, hmem, ↓reduceIte]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · simp only [h2, ↓reduceIte]
      split_ifs <;> norm_num

private lemma cut_cost_le_phi_drop {R Δ u K h M invSum shortSum longSum : ℝ} {L mY mW mR cS cL : ℕ}
    (hR_pos : 0 < R) (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 16 * R)
    (hL_pos : 1 ≤ L) (hu_gt : 2 < u) (hK_ge1 : 1 ≤ K) (hK_le : K ≤ 2 * u)
    (hh_eq : h = R / (16 * (L : ℝ))) (hM_eq : M = R / (64 * (L : ℝ)))
    (hshort_eq : shortSum = (32 * Δ) * invSum)
    (hball : h * invSum ≤ (2 * K) * ((mW : ℝ) + (cS : ℝ)))
    (hlong_le : longSum ≤ (cL : ℝ) * (8 * Δ / M))
    (hsum : mW + mR + (cS + cL) = mY)
    (hmW_le : (mW : ℝ) ≤ 2 * (mY : ℝ) * Real.exp (-K)) :
    shortSum + longSum + phiPot u L mW + phiPot u L mR ≤ phiPot u L mY := by
  have hL_real : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hh_pos : 0 < h := by rw [hh_eq]; positivity
  have hΔR : Δ / R ≤ 16 := (div_le_iff₀ hR_pos).mpr hΔ_le
  have hinv_le : invSum ≤ (2 * K / h) * ((mW : ℝ) + (cS : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh_pos]
    linarith
  have hcoeff1 : (32 * Δ) * (2 * K / h) = 1024 * (L : ℝ) * K * (Δ / R) := by
    rw [hh_eq]; field_simp; ring
  have hcoeff1_le : (32 * Δ) * (2 * K / h) ≤ 16384 * (L : ℝ) * K := by
    rw [hcoeff1]
    have hLK : 0 ≤ (L : ℝ) * K := by positivity
    nlinarith
  have hshort_le : shortSum ≤ (65536 : ℝ) * (L : ℝ) * ((K / 4) * ((mW : ℝ) + (cS : ℝ))) := by
    have hnn : (0 : ℝ) ≤ (mW : ℝ) + (cS : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hinv_le (by linarith : (0 : ℝ) ≤ 32 * Δ)
    have h2 : (32 * Δ) * ((2 * K / h) * ((mW : ℝ) + (cS : ℝ))) =
        ((32 * Δ) * (2 * K / h)) * ((mW : ℝ) + (cS : ℝ)) := by ring
    have h3 := mul_le_mul_of_nonneg_right hcoeff1_le hnn
    linarith
  have hcoeff2 : 8 * Δ / M = 512 * (L : ℝ) * (Δ / R) := by
    rw [hM_eq]; field_simp; ring
  have hlong_le2 : longSum ≤ (65536 : ℝ) * (L : ℝ) * (u * (cL : ℝ)) := by
    have hc_nn : (0 : ℝ) ≤ cL := by positivity
    have h1 : 512 * (L : ℝ) * (Δ / R) ≤ 8192 * (L : ℝ) := by nlinarith
    have h2 : (cL : ℝ) * (8 * Δ / M) ≤ (cL : ℝ) * (8192 * (L : ℝ)) := by
      rw [hcoeff2]; exact mul_le_mul_of_nonneg_left h1 hc_nn
    have h3 : (cL : ℝ) * (8192 * (L : ℝ)) ≤ (65536 : ℝ) * (L : ℝ) * (u * (cL : ℝ)) := by
      have h4 : 8192 * (L : ℝ) ≤ (65536 : ℝ) * (L : ℝ) * u := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 hc_nn
      linarith
    linarith
  have hdrop := phiUnit_drop_general hu_gt hK_ge1 hK_le hsum hmW_le
  have hdropL : (65536 : ℝ) * (L : ℝ) * ((K / 4) * ((mW : ℝ) + (cS : ℝ)) + u * (cL : ℝ)) ≤
      (65536 : ℝ) * (L : ℝ) * (phiUnit u mY - phiUnit u mW - phiUnit u mR) :=
    mul_le_mul_of_nonneg_left hdrop (by positivity)
  unfold phiPot
  linarith

/-- Abstract one-sided ball-growing cut lemma covering both forward (`strict = false`)
and backward (`strict = true`) petal sweeps. -/
private lemma exists_good_one_sided_cut {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hlip : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → |f u - f v| ≤ 4 * w u v)
    {A B R Δ u : ℝ} {L : ℕ} (strict : Bool)
    (hR_pos : 0 < R) (hwidth : B - A = R / 4)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 16 * R)
    (hL_pos : 1 ≤ L) (hu_gt : 2 < u)
    (hu_lt_pow : u < (2 : ℝ) ^ L) (hpow_le : (2 : ℝ) ^ (L - 1) ≤ u + 1)
    (hmY_pos : 1 ≤ (edgesIn G Y).card)
    (hu_ge_m : Real.log (2 * ((edgesIn G Y).card : ℝ)) ≤ u)
    (hhalf : ((edgesIn G (ballSet Y f B strict)).card : ℝ) ≤ ((edgesIn G Y).card : ℝ) / 2) :
    ∃ r : ℝ, A ≤ r ∧ r ≤ B ∧
      let S := ballSet Y f r strict
      ∑ e ∈ cutEdges G Y S, (8 * Δ / w e.1 e.2) +
          phiPot u L (edgesIn G S).card + phiPot u L (edgesIn G (Y \ S)).card ≤
        phiPot u L (edgesIn G Y).card := by
  have hL_real : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hmY_real : (0 : ℝ) < (edgesIn G Y).card := by exact_mod_cast hmY_pos
  let h : ℝ := R / (16 * (L : ℝ))
  let M : ℝ := R / (64 * (L : ℝ))
  have hh_pos : 0 < h := by positivity
  have hM_pos : 0 < M := by positivity
  have h4M : 4 * M = h := by simp only [M, h]; field_simp; ring
  have hAB : A < B := by linarith
  by_cases hbase : (edgesIn G (ballSet Y f A strict)).card = 0 ∧
      ∀ e ∈ cutEdges G Y (ballSet Y f A strict), M < w e.1 e.2
  · refine ⟨A, le_rfl, le_of_lt hAB, ?_⟩
    intro S
    have hS_sub : S ⊆ Y := Finset.filter_subset _ Y
    have hpart := edgesIn_partition_card G hS_sub
    have hS0 : (edgesIn G S).card = 0 := hbase.1
    have hsum_cut : ∑ e ∈ cutEdges G Y S, (8 * Δ / w e.1 e.2) ≤
        ((cutEdges G Y S).card : ℝ) * (512 * (L : ℝ) * (Δ / R)) := by
      calc ∑ e ∈ cutEdges G Y S, (8 * Δ / w e.1 e.2)
          ≤ ∑ _e ∈ cutEdges G Y S, (8 * Δ / M) := by
            apply Finset.sum_le_sum
            intro e he
            exact div_le_div_of_nonneg_left (by linarith) hM_pos (le_of_lt (hbase.2 e he))
        _ = ((cutEdges G Y S).card : ℝ) * (8 * Δ / M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((cutEdges G Y S).card : ℝ) * (512 * (L : ℝ) * (Δ / R)) := by
            simp only [M]; field_simp; ring
    have hΔR : Δ / R ≤ 16 := (div_le_iff₀ hR_pos).mpr hΔ_le
    have hc_nn : (0 : ℝ) ≤ (cutEdges G Y S).card := by positivity
    have hcut_le : ∑ e ∈ cutEdges G Y S, (8 * Δ / w e.1 e.2) ≤
        ((cutEdges G Y S).card : ℝ) * (8192 * (L : ℝ)) := by
      have h1 : 512 * (L : ℝ) * (Δ / R) ≤ 8192 * (L : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
      linarith
    have hdrop := phiUnit_sub_ge_base (by linarith : (0 : ℝ) ≤ u)
      (show (edgesIn G (Y \ S)).card + (cutEdges G Y S).card = (edgesIn G Y).card by omega)
    have hdropL : (65536 : ℝ) * (L : ℝ) * (((cutEdges G Y S).card : ℝ) * u) ≤
        (65536 : ℝ) * (L : ℝ) *
          (phiUnit u (edgesIn G Y).card - phiUnit u (edgesIn G (Y \ S)).card) :=
      mul_le_mul_of_nonneg_left hdrop (by positivity)
    have hcmp : ((cutEdges G Y S).card : ℝ) * (8192 * (L : ℝ)) ≤
        (65536 : ℝ) * (L : ℝ) * (((cutEdges G Y S).card : ℝ) * u) := by
      have h1 : 8192 * (L : ℝ) ≤ (65536 : ℝ) * (L : ℝ) * u := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc_nn
      linarith
    have hphiS : phiPot u L (edgesIn G S).card = 0 := by simp [phiPot, phiUnit, hS0]
    rw [hphiS]
    unfold phiPot
    linarith
  · have hE_s1 : 1 ≤ (edgesIn G (ballSet Y f (A + h) strict)).card := by
      by_cases hE0 : (edgesIn G (ballSet Y f A strict)).card = 0
      · have hnot : ¬ ∀ e ∈ cutEdges G Y (ballSet Y f A strict), M < w e.1 e.2 :=
          fun hall => hbase ⟨hE0, hall⟩
        push Not at hnot
        rcases hnot with ⟨e, heC, hwM⟩
        have heY : e ∈ edgesIn G Y := (mem_filter.mp heC).1
        have he' := mem_edgesIn.mp heY
        have hne := (mem_filter.mp heC).2
        have hlip_e := hlip e.1 he'.1 e.2 he'.2.1 he'.2.2.1
        rw [abs_le] at hlip_e
        have he_in : e ∈ edgesIn G (ballSet Y f (A + h) strict) := by
          rw [mem_edgesIn]
          refine ⟨?_, ?_, he'.2.2⟩
          · by_cases h1 : e.1 ∈ ballSet Y f A strict
            · exact ballSet_mono Y f strict (by linarith) h1
            · have h2 : e.2 ∈ ballSet Y f A strict := by
                by_contra h2; exact hne (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
              simp only [ballSet, mem_filter] at h2 ⊢
              refine ⟨he'.1, ?_⟩
              cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> linarith
          · by_cases h2 : e.2 ∈ ballSet Y f A strict
            · exact ballSet_mono Y f strict (by linarith) h2
            · have h1 : e.1 ∈ ballSet Y f A strict := by
                by_contra h1; exact hne (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
              simp only [ballSet, mem_filter] at h1 ⊢
              refine ⟨he'.2.1, ?_⟩
              cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> linarith
        exact Finset.card_pos.mpr ⟨e, he_in⟩
      · have hpos : 1 ≤ (edgesIn G (ballSet Y f A strict)).card := Nat.pos_of_ne_zero hE0
        exact le_trans hpos
          (Finset.card_le_card (edgesIn_mono (ballSet_mono Y f strict (by linarith))))
    let bp : ℕ → ℝ := fun p => A + (p : ℝ) * (R / (4 * (L : ℝ)))
    let Tp : ℕ → ℝ := fun p => 2 * ((edgesIn G Y).card : ℝ) * Real.exp (-(2 : ℝ) ^ (L - p))
    have hex_p : ∃ p : ℕ, 1 ≤ p ∧ p ≤ L ∧
        ((edgesIn G (ballSet Y f (bp p) strict)).card : ℝ) ≤ Tp p := by
      refine ⟨L, hL_pos, le_rfl, ?_⟩
      have hbpL : bp L = B := by
        simp only [bp]
        have h1 : (L : ℝ) * (R / (4 * (L : ℝ))) = R / 4 := by field_simp
        linarith
      rw [hbpL]
      have hTpL : Tp L = 2 * ((edgesIn G Y).card : ℝ) * Real.exp (-1) := by simp [Tp]
      rw [hTpL]
      have hq := exp_neg_one_gt_quarter
      nlinarith
    let p := Nat.find hex_p
    have hp_spec := Nat.find_spec hex_p
    have hp_ge1 : 1 ≤ p := hp_spec.1
    have hp_leL : p ≤ L := hp_spec.2.1
    have hp_ub : ((edgesIn G (ballSet Y f (bp p) strict)).card : ℝ) ≤ Tp p := hp_spec.2.2
    let ap : ℝ := A + ((p - 1 : ℕ) : ℝ) * (R / (4 * (L : ℝ)))
    let sp : ℝ := ap + h
    let tp : ℝ := ap + 2 * h
    have hbp_eq : bp p = ap + 4 * h := by
      simp only [bp, ap, h]
      have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp_ge1
      have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by linarith
      rw [this]; field_simp; ring
    have hst : sp < tp := by simp only [sp, tp]; linarith
    have hA_le_sp : A ≤ sp := by
      have hnn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (R / (4 * (L : ℝ))) := by positivity
      linarith
    have hbp_le_B : bp p ≤ B := by
      have hpL_r : (p : ℝ) ≤ L := by exact_mod_cast hp_leL
      have hmul : (p : ℝ) * (R / (4 * (L : ℝ))) ≤ (L : ℝ) * (R / (4 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hpL_r (by positivity)
      have h1 : (L : ℝ) * (R / (4 * (L : ℝ))) = R / 4 := by field_simp
      linarith
    let K : ℝ := (2 : ℝ) ^ (L - p)
    have hK_ge1 : 1 ≤ K := one_le_pow₀ (by norm_num)
    have hK_le : K ≤ 2 * u := by
      have hsub_le : L - p ≤ L - 1 := by omega
      have hpow_mono : (2 : ℝ) ^ (L - p) ≤ (2 : ℝ) ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) hsub_le
      linarith
    have hV_tp_le_Tp : volAt G Y f w M tp ≤ Tp p :=
      le_trans (volAt_le_edgesIn_shifted G Y f w hw_pos hlip strict (le_of_lt hM_pos)
        (by linarith)) hp_ub
    have hVlo_ex : ∃ V_lo : ℝ, 0 < V_lo ∧ V_lo ≤ volAt G Y f w M sp ∧
        Real.log (Tp p) - Real.log V_lo ≤ 2 * K := by
      by_cases hp1 : p = 1
      · refine ⟨1, zero_lt_one, ?_, ?_⟩
        · have hsp1 : sp = A + h := by simp [sp, ap, hp1]
          rw [hsp1]
          exact le_trans (by exact_mod_cast hE_s1)
            (volAt_ge_edgesIn G Y f w hw_pos strict M (A + h))
        · rw [Real.log_one, sub_zero]
          have hTp_log : Real.log (Tp p) = Real.log (2 * ((edgesIn G Y).card : ℝ)) - K := by
            simp only [Tp, K]
            rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
            ring
          have h2K : (2 : ℝ) ^ L = 2 * K := by
            simp only [K, hp1]
            have : L = (L - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ, mul_comm]
          linarith
      · have hp_ge2 : 2 ≤ p := by omega
        have hprev : ¬ (1 ≤ p - 1 ∧ p - 1 ≤ L ∧
            ((edgesIn G (ballSet Y f (bp (p - 1)) strict)).card : ℝ) ≤ Tp (p - 1)) :=
          Nat.find_min hex_p (by omega)
        have hgt : Tp (p - 1) < ((edgesIn G (ballSet Y f (bp (p - 1)) strict)).card : ℝ) := by
          by_contra hle; push Not at hle
          exact hprev ⟨by omega, by omega, hle⟩
        have hTp_pos : 0 < Tp (p - 1) := by unfold Tp; positivity
        refine ⟨Tp (p - 1), hTp_pos, ?_, ?_⟩
        · have hmono : ((edgesIn G (ballSet Y f (bp (p - 1)) strict)).card : ℝ) ≤
              ((edgesIn G (ballSet Y f sp strict)).card : ℝ) := by
            have hap_le : bp (p - 1) ≤ sp := by simp only [bp, sp, ap]; linarith
            exact_mod_cast Finset.card_le_card (edgesIn_mono (ballSet_mono Y f strict hap_le))
          exact le_trans (le_of_lt hgt)
            (le_trans hmono (volAt_ge_edgesIn G Y f w hw_pos strict M sp))
        · have hpow_prev : (2 : ℝ) ^ (L - (p - 1)) = 2 * K := by
            simp only [K]
            have : L - (p - 1) = (L - p) + 1 := by omega
            rw [this, pow_succ, mul_comm]
          have hlog1 : Real.log (Tp p) = Real.log (2 * ((edgesIn G Y).card : ℝ)) - K := by
            simp only [Tp, K]
            rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
            ring
          have hlog2 : Real.log (Tp (p - 1)) = Real.log (2 * ((edgesIn G Y).card : ℝ)) - 2 * K := by
            simp only [Tp, hpow_prev]
            rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
            ring
          linarith
    rcases hVlo_ex with ⟨V_lo, hVlo_pos, hVlo, hlog_diff⟩
    rcases exists_good_ball_interval G Y f w hw_pos hlip hst hVlo_pos hVlo hV_tp_le_Tp hlog_diff
      with ⟨r, hr_gt, hr_lt, hr_ne, hball⟩
    refine ⟨r, by linarith, by linarith, ?_⟩
    intro S
    have hS_eq : S = Y.filter (fun v => f v ≤ r) := ballSet_eq_le_of_ne Y f strict hr_ne
    have hS_sub : S ⊆ Y := Finset.filter_subset _ Y
    let Cs := (cutEdges G Y S).filter (fun e => w e.1 e.2 ≤ M)
    let Cl := (cutEdges G Y S).filter (fun e => ¬ w e.1 e.2 ≤ M)
    have hball' : h * (∑ e ∈ Cs, 1 / (4 * w e.1 e.2)) ≤
        (2 * K) * (((edgesIn G S).card : ℝ) + (Cs.card : ℝ)) := by
      have hts : tp - sp = h := by simp only [tp, sp]; ring
      dsimp only at hball
      rw [← hS_eq, hts] at hball
      exact hball
    have hshort_eq : ∑ e ∈ Cs, (8 * Δ / w e.1 e.2) = (32 * Δ) * ∑ e ∈ Cs, 1 / (4 * w e.1 e.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have he' := mem_edgesIn.mp (mem_filter.mp (mem_filter.mp he).1).1
      have hw_p : 0 < w e.1 e.2 := hw_pos e.1 e.2 he'.2.2.1
      field_simp; ring
    have hlong_le : ∑ e ∈ Cl, (8 * Δ / w e.1 e.2) ≤ (Cl.card : ℝ) * (8 * Δ / M) := by
      calc ∑ e ∈ Cl, (8 * Δ / w e.1 e.2)
          ≤ ∑ _e ∈ Cl, (8 * Δ / M) := by
            apply Finset.sum_le_sum
            intro e he
            have hnot : ¬ w e.1 e.2 ≤ M := (mem_filter.mp he).2
            push Not at hnot
            exact div_le_div_of_nonneg_left (by linarith) hM_pos (le_of_lt hnot)
        _ = (Cl.card : ℝ) * (8 * Δ / M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcut_split : ∑ e ∈ cutEdges G Y S, (8 * Δ / w e.1 e.2) =
        ∑ e ∈ Cs, (8 * Δ / w e.1 e.2) + ∑ e ∈ Cl, (8 * Δ / w e.1 e.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (cutEdges G Y S) (fun e => w e.1 e.2 ≤ M)]
    have hcut_card : Cs.card + Cl.card = (cutEdges G Y S).card := by
      have h1 := Finset.sum_filter_add_sum_filter_not (cutEdges G Y S)
        (fun e => w e.1 e.2 ≤ M) (fun _ => (1 : ℕ))
      simpa only [Cs, Cl, Finset.sum_const, smul_eq_mul, mul_one] using h1
    have hpart := edgesIn_partition_card G hS_sub
    have hS_le_Tp : ((edgesIn G S).card : ℝ) ≤ 2 * ((edgesIn G Y).card : ℝ) * Real.exp (-K) := by
      have hmono : ((edgesIn G S).card : ℝ) ≤
          ((edgesIn G (ballSet Y f (bp p) strict)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (edgesIn_mono (ballSet_mono Y f strict (by linarith)))
      exact le_trans hmono hp_ub
    rw [hcut_split]
    exact cut_cost_le_phi_drop hR_pos hΔ_pos hΔ_le hL_pos hu_gt hK_ge1 hK_le rfl rfl
      hshort_eq hball' hlong_le (by omega) hS_le_Tp

/-- Two-sided petal ball-growing: chooses `r ∈ [R/2, R]` paying all cut-edge stretch
`∑ (8 Δ / w)` from the local potential drop `Φ(Y) - Φ(W_r) - Φ(Y \ W_r)`. -/
private lemma exists_good_petal_radius {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    (hw_sym : ∀ u v, w u v = w v u) (hconn : ConnIn G Y)
    {x0 t : Fin n} (hx0 : x0 ∈ Y) (ht : t ∈ Y) (P : G.Walk x0 t)
    {R Δ u : ℝ} {L : ℕ}
    (hR_pos : 0 < R) (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 16 * R)
    (hL_pos : 1 ≤ L) (hu_gt : 2 < u)
    (hu_lt_pow : u < (2 : ℝ) ^ L) (hpow_le : (2 : ℝ) ^ (L - 1) ≤ u + 1)
    (hmY_pos : 1 ≤ (edgesIn G Y).card)
    (hu_ge_m : Real.log (2 * ((edgesIn G Y).card : ℝ)) ≤ u) :
    ∃ r : ℝ, R / 2 ≤ r ∧ r ≤ R ∧
      let W := petalSet G Y w P r
      ∑ e ∈ cutEdges G Y W, (8 * Δ / w e.1 e.2) +
          phiPot u L (edgesIn G W).card + phiPot u L (edgesIn G (Y \ W)).card ≤
        phiPot u L (edgesIn G Y).card := by
  have hlip : ∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b →
      |petalTau G Y w P a - petalTau G Y w P b| ≤ 4 * w a b :=
    fun a ha b hb hab => petalTau_lipschitz G Y w hw_pos hw_sym hconn hx0 ht P ha hb hab
  by_cases hhalf : ((edgesIn G (petalSet G Y w P (3 * R / 4))).card : ℝ) ≤
      ((edgesIn G Y).card : ℝ) / 2
  · have hball_eq : ballSet Y (petalTau G Y w P) (3 * R / 4) false =
        petalSet G Y w P (3 * R / 4) := by
      ext v; simp [ballSet, petalSet]
    rcases exists_good_one_sided_cut G Y (petalTau G Y w P) w hw_pos hlip false
        hR_pos (by ring : 3 * R / 4 - R / 2 = R / 4) hΔ_pos hΔ_le hL_pos hu_gt hu_lt_pow
        hpow_le hmY_pos hu_ge_m (by rwa [hball_eq]) with ⟨r, hr1, hr2, hcut⟩
    refine ⟨r, hr1, by linarith, ?_⟩
    have hSeq : ballSet Y (petalTau G Y w P) r false = petalSet G Y w P r := by
      ext v; simp [ballSet, petalSet]
    simpa only [hSeq] using hcut
  · push Not at hhalf
    let fneg : Fin n → ℝ := fun v => -petalTau G Y w P v
    have hlip_neg : ∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b → |fneg a - fneg b| ≤ 4 * w a b := by
      intro a ha b hb hab
      have h1 := hlip a ha b hb hab
      simpa only [fneg, neg_sub_neg, abs_sub_comm] using h1
    have hball_neg : ∀ q : ℝ, ballSet Y fneg q true = Y \ petalSet G Y w P (-q) := by
      intro q
      ext v
      simp only [ballSet, fneg, petalSet, mem_filter, mem_sdiff, ↓reduceIte]
      constructor
      · rintro ⟨hv, hlt⟩; exact ⟨hv, fun h => by linarith [h.2]⟩
      · rintro ⟨hv, hnot⟩
        refine ⟨hv, ?_⟩
        by_contra hge; push Not at hge
        exact hnot ⟨hv, by linarith⟩
    have hhalf_neg : ((edgesIn G (ballSet Y fneg (-(3 * R / 4)) true)).card : ℝ) ≤
        ((edgesIn G Y).card : ℝ) / 2 := by
      rw [hball_neg, neg_neg]
      have hW_sub : petalSet G Y w P (3 * R / 4) ⊆ Y := Finset.filter_subset _ Y
      have hpart := edgesIn_partition_card G hW_sub
      have hcast : ((edgesIn G (petalSet G Y w P (3 * R / 4))).card : ℝ) +
          ((edgesIn G (Y \ petalSet G Y w P (3 * R / 4))).card : ℝ) ≤ ((edgesIn G Y).card : ℝ) := by
        exact_mod_cast (show (edgesIn G (petalSet G Y w P (3 * R / 4))).card +
          (edgesIn G (Y \ petalSet G Y w P (3 * R / 4))).card ≤ (edgesIn G Y).card by omega)
      linarith
    rcases exists_good_one_sided_cut G Y fneg w hw_pos hlip_neg true
        hR_pos (by ring : -(3 * R / 4) - (-R) = R / 4) hΔ_pos hΔ_le hL_pos hu_gt hu_lt_pow
        hpow_le hmY_pos hu_ge_m hhalf_neg with ⟨q, hq1, hq2, hcut⟩
    refine ⟨-q, by linarith, by linarith, ?_⟩
    have hS : ballSet Y fneg q true = Y \ petalSet G Y w P (-q) := hball_neg q
    have hYs : Y \ (Y \ petalSet G Y w P (-q)) = petalSet G Y w P (-q) :=
      Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ Y)
    dsimp only at hcut ⊢
    rw [hS, cutEdges_sdiff, hYs] at hcut
    linarith

/-! ## Section 4: Two-Tree Bridge Gluing and Hierarchical Petal Decomposition -/

/-- Disjoint union of two trees connected by a single bridge edge `{y, x}`. -/
private def glueTree {n : ℕ} (T1 T2 : SimpleGraph (Fin n)) {y x : Fin n} (hyx : y ≠ x) :
    SimpleGraph (Fin n) where
  Adj a b := T1.Adj a b ∨ T2.Adj a b ∨ (a = y ∧ b = x) ∨ (a = x ∧ b = y)
  symm := ⟨fun a b h => by
    rcases h with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun a h => by
    rcases h with h1 | h2 | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · exact T1.loopless.irrefl a h1
    · exact T2.loopless.irrefl a h2
    · exact hyx heq
    · exact hyx heq.symm⟩

private lemma dwalkLen_mapLe {n : ℕ} {H1 H2 : SimpleGraph (Fin n)} (hle : H1 ≤ H2)
    (d : Fin n → Fin n → ℝ) {u v : Fin n} (p : H1.Walk u v) :
    dwalkLen d (p.mapLe hle) = dwalkLen d p := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [SimpleGraph.Walk.mapLe, dwalkLen, ih]

private lemma walkIn_mapLe {n : ℕ} {H1 H2 : SimpleGraph (Fin n)} (hle : H1 ≤ H2)
    {X : Finset (Fin n)} {u v : Fin n} {p : H1.Walk u v} (hp : WalkIn X p) :
    WalkIn X (p.mapLe hle) := by
  have hsup : ∀ {a b : Fin n} (q : H1.Walk a b), (q.mapLe hle).support = q.support := by
    intro a b q
    induction q with
    | nil => rfl
    | cons _ q' ih => simp [SimpleGraph.Walk.mapLe, ih]
  intro z hz
  rw [hsup p] at hz
  exact hp z hz

private lemma distIn_mono_graph {n : ℕ} {H1 H2 : SimpleGraph (Fin n)} (hle : H1 ≤ H2)
    {X1 X2 : Finset (Fin n)} (hsub : X1 ⊆ X2) (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, H2.Adj u v → 0 ≤ d u v) {u v : Fin n} (hreach : ReachIn H1 X1 u v) :
    distIn H2 X2 d u v ≤ distIn H1 X1 d u v := by
  have hd1 : ∀ a b, H1.Adj a b → 0 ≤ d a b := fun a b hab => hd a b (hle hab)
  rcases exists_shortest_path H1 X1 d hd1 hreach with ⟨p, _, hp_in, hp_len⟩
  have h1 := distIn_le_walk H2 X2 d hd (p.mapLe hle) (walkIn_mono hsub (walkIn_mapLe hle hp_in))
  rw [dwalkLen_mapLe hle] at h1
  linarith

private lemma hasDirEdge_mem_edges {n : ℕ} {H : SimpleGraph (Fin n)}
    {a b u v : Fin n} {p : H.Walk a b} (h : HasDirEdge p u v) : s(u, v) ∈ p.edges := by
  induction p with
  | nil => exact False.elim h
  | @cons x y z hxy q ih =>
    rcases h with ⟨rfl, rfl⟩ | hq
    · simp
    · simp [ih hq]

/-- Lift a walk of `H2` into `H1` when every edge of the walk lies in `H1`. -/
private def liftWalk {n : ℕ} {H1 H2 : SimpleGraph (Fin n)} :
    ∀ {a b : Fin n} (p : H2.Walk a b),
      (∀ u v, HasDirEdge p u v → H1.Adj u v) → H1.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons _ q, h =>
    .cons (h _ _ (Or.inl ⟨rfl, rfl⟩)) (liftWalk q (fun u v huv => h u v (Or.inr huv)))

private lemma liftWalk_support {n : ℕ} {H1 H2 : SimpleGraph (Fin n)}
    {a b : Fin n} (p : H2.Walk a b) (h : ∀ u v, HasDirEdge p u v → H1.Adj u v) :
    (liftWalk p h).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [liftWalk, ih]

private lemma liftWalk_edges {n : ℕ} {H1 H2 : SimpleGraph (Fin n)}
    {a b : Fin n} (p : H2.Walk a b) (h : ∀ u v, HasDirEdge p u v → H1.Adj u v) :
    (liftWalk p h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [liftWalk, ih]

/-- Gluing two vertex-disjoint trees `T1` on `X1` and `T2` on `X2` via a single bridge `{y, x}`
produces an acyclic spanning tree of `X1 ∪ X2` with distance bounds. -/
private lemma glueTree_props {n : ℕ} (G T1 T2 : SimpleGraph (Fin n))
    {X1 X2 : Finset (Fin n)} {y x : Fin n}
    (hdisj : Disjoint X1 X2) (hy : y ∈ X1) (hx : x ∈ X2)
    (hG_yx : G.Adj y x) (hT1_le : T1 ≤ G) (hT2_le : T2 ≤ G)
    (hT1_in : ∀ a b, T1.Adj a b → a ∈ X1 ∧ b ∈ X1)
    (hT2_in : ∀ a b, T2.Adj a b → a ∈ X2 ∧ b ∈ X2)
    (hT1_conn : ConnIn T1 X1) (hT2_conn : ConnIn T2 X2)
    (hT1_acyc : T1.IsAcyclic) (hT2_acyc : T2.IsAcyclic)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b) :
    have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisj hy (h ▸ hx)
    let T := glueTree T1 T2 hyx
    T ≤ G ∧ (∀ a b, T.Adj a b → a ∈ X1 ∪ X2 ∧ b ∈ X1 ∪ X2) ∧
    ConnIn T (X1 ∪ X2) ∧ T.IsAcyclic ∧
    (∀ u ∈ X1, ∀ v ∈ X1, distIn T (X1 ∪ X2) w u v ≤ distIn T1 X1 w u v) ∧
    (∀ u ∈ X2, ∀ v ∈ X2, distIn T (X1 ∪ X2) w u v ≤ distIn T2 X2 w u v) ∧
    (∀ u ∈ X1, ∀ v ∈ X2,
      distIn T (X1 ∪ X2) w u v ≤ distIn T1 X1 w u y + w y x + distIn T2 X2 w x v) := by
  intro hyx T
  have hT_le : T ≤ G := by
    intro a b hab
    rcases hab with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hT1_le h1
    · exact hT2_le h2
    · exact hG_yx
    · exact hG_yx.symm
  have hT_in : ∀ a b, T.Adj a b → a ∈ X1 ∪ X2 ∧ b ∈ X1 ∪ X2 := by
    intro a b hab
    rcases hab with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hT1_in a b h1; exact ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩
    · have h := hT2_in a b h2; exact ⟨mem_union_right _ h.1, mem_union_right _ h.2⟩
    · exact ⟨mem_union_left _ hy, mem_union_right _ hx⟩
    · exact ⟨mem_union_right _ hx, mem_union_left _ hy⟩
  have hT1_le_T : T1 ≤ T := fun _ _ h => Or.inl h
  have hT2_le_T : T2 ≤ T := fun _ _ h => Or.inr (Or.inl h)
  have hTyx : T.Adj y x := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hreach1 : ∀ u ∈ X1, ∀ v ∈ X1, ReachIn T (X1 ∪ X2) u v := by
    intro u hu v hv
    rcases hT1_conn u hu v hv with ⟨p, hp⟩
    exact ⟨p.mapLe hT1_le_T, walkIn_mono Finset.subset_union_left (walkIn_mapLe hT1_le_T hp)⟩
  have hreach2 : ∀ u ∈ X2, ∀ v ∈ X2, ReachIn T (X1 ∪ X2) u v := by
    intro u hu v hv
    rcases hT2_conn u hu v hv with ⟨p, hp⟩
    exact ⟨p.mapLe hT2_le_T, walkIn_mono Finset.subset_union_right (walkIn_mapLe hT2_le_T hp)⟩
  have hreach_yx : ReachIn T (X1 ∪ X2) y x := ⟨.cons hTyx .nil, by
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ hy
    · exact mem_union_right _ hx⟩
  have hT_conn : ConnIn T (X1 ∪ X2) := by
    intro u hu v hv
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
    · exact hreach1 u hu1 v hv1
    · exact reachIn_trans (hreach1 u hu1 y hy) (reachIn_trans hreach_yx (hreach2 x hx v hv2))
    · exact reachIn_symm
        (reachIn_trans (hreach1 v hv1 y hy) (reachIn_trans hreach_yx (hreach2 x hx u hu2)))
    · exact hreach2 u hu2 v hv2
  have hstay2 : ∀ {a b : Fin n} (q : T.Walk a b), a ∈ X2 →
      (∀ u v, HasDirEdge q u v → ¬ ((u = y ∧ v = x) ∨ (u = x ∧ v = y))) →
      b ∈ X2 ∧ ∀ u v, HasDirEdge q u v → T2.Adj u v := by
    intro a b q ha hnb
    induction q with
    | nil => exact ⟨ha, fun _ _ h => False.elim h⟩
    | @cons u v w huv q' ih =>
      have hnb0 := hnb u v (Or.inl ⟨rfl, rfl⟩)
      have hv2 : T2.Adj u v := by
        rcases huv with h1 | h2 | h3 | h4
        · exact False.elim (Finset.disjoint_left.mp hdisj (hT1_in u v h1).1 ha)
        · exact h2
        · exact False.elim (hnb0 (Or.inl h3))
        · exact False.elim (hnb0 (Or.inr h4))
      have hres := ih (hT2_in u v hv2).2 (fun a1 b1 h1 => hnb a1 b1 (Or.inr h1))
      refine ⟨hres.1, ?_⟩
      intro a1 b1 h1
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · exact hv2
      · exact hres.2 a1 b1 h1'
  have hstay1 : ∀ {a b : Fin n} (q : T.Walk a b), a ∈ X1 →
      (∀ u v, HasDirEdge q u v → ¬ ((u = y ∧ v = x) ∨ (u = x ∧ v = y))) →
      b ∈ X1 ∧ ∀ u v, HasDirEdge q u v → T1.Adj u v := by
    intro a b q ha hnb
    induction q with
    | nil => exact ⟨ha, fun _ _ h => False.elim h⟩
    | @cons u v w huv q' ih =>
      have hnb0 := hnb u v (Or.inl ⟨rfl, rfl⟩)
      have hv1 : T1.Adj u v := by
        rcases huv with h1 | h2 | h3 | h4
        · exact h1
        · exact False.elim (Finset.disjoint_left.mp hdisj ha (hT2_in u v h2).1)
        · exact False.elim (hnb0 (Or.inl h3))
        · exact False.elim (hnb0 (Or.inr h4))
      have hres := ih (hT1_in u v hv1).2 (fun a1 b1 h1 => hnb a1 b1 (Or.inr h1))
      refine ⟨hres.1, ?_⟩
      intro a1 b1 h1
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · exact hv1
      · exact hres.2 a1 b1 h1'
  have hT_acyc : T.IsAcyclic := by
    intro v c hc
    have hno_bridge : ∀ u1 v1, HasDirEdge c u1 v1 →
        ¬ ((u1 = y ∧ v1 = x) ∨ (u1 = x ∧ v1 = y)) := by
      have hno_yx : ∀ (c' : T.Walk v v), c'.IsCycle → ¬ HasDirEdge c' y x := by
        intro c' hc' hyx_dir
        rcases hasDirEdge_split c' hyx_dir with ⟨p1, _, p2, rfl⟩
        have hnd : (p1.edges ++ s(y, x) :: p2.edges).Nodup := by
          rw [← SimpleGraph.Walk.edges_cons, ← SimpleGraph.Walk.edges_append]
          exact hc'.edges_nodup
        have hnot1 : s(y, x) ∉ p1.edges := by
          intro hmem
          have h1 := List.nodup_append.mp hnd
          exact h1.2.2 s(y, x) hmem s(y, x) (by simp) rfl
        have hnot2 : s(y, x) ∉ p2.edges := by
          have h1 := (List.nodup_append.mp hnd).2.1
          exact (List.nodup_cons.mp h1).1
        have hq_nb : ∀ a1 b1, HasDirEdge (p2.append p1) a1 b1 →
            ¬ ((a1 = y ∧ b1 = x) ∨ (a1 = x ∧ b1 = y)) := by
          intro a1 b1 hab hbr
          have hsym : s(a1, b1) = s(y, x) := by
            rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          rw [hasDirEdge_append_iff] at hab
          rcases hab with h2 | h1
          · exact hnot2 (hsym ▸ hasDirEdge_mem_edges h2)
          · exact hnot1 (hsym ▸ hasDirEdge_mem_edges h1)
        have hy_in2 : y ∈ X2 := (hstay2 (p2.append p1) hx hq_nb).1
        exact Finset.disjoint_left.mp hdisj hy hy_in2
      intro u1 v1 hab hbr
      rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_yx c hc hab
      · exact hno_yx c.reverse hc.reverse ((hasDirEdge_reverse_iff c).mpr hab)
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hvb q =>
      have hnb0 := hno_bridge v b (Or.inl ⟨rfl, rfl⟩)
      rcases hvb with h1 | h2 | h3 | h4
      · have hv1 : v ∈ X1 := (hT1_in v b h1).1
        have hall1 := (hstay1 (.cons (Or.inl h1) q) hv1 hno_bridge).2
        let c1 : T1.Walk v v := liftWalk (.cons (Or.inl h1) q) hall1
        have hc1_cyc : c1.IsCycle := by
          refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
          · rw [liftWalk_edges]; exact hc.edges_nodup
          · intro hnil; simp [c1, liftWalk] at hnil
          · rw [liftWalk_support]; exact hc.support_nodup
        exact hT1_acyc c1 hc1_cyc
      · have hv2 : v ∈ X2 := (hT2_in v b h2).1
        have hall2 := (hstay2 (.cons (Or.inr (Or.inl h2)) q) hv2 hno_bridge).2
        let c2 : T2.Walk v v := liftWalk (.cons (Or.inr (Or.inl h2)) q) hall2
        have hc2_cyc : c2.IsCycle := by
          refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
          · rw [liftWalk_edges]; exact hc.edges_nodup
          · intro hnil; simp [c2, liftWalk] at hnil
          · rw [liftWalk_support]; exact hc.support_nodup
        exact hT2_acyc c2 hc2_cyc
      · exact False.elim (hnb0 (Or.inl h3))
      · exact False.elim (hnb0 (Or.inr h4))
  have hwT_nn : ∀ a b, T.Adj a b → 0 ≤ w a b := fun a b hab => hw_nn a b (hT_le hab)
  refine ⟨hT_le, hT_in, hT_conn, hT_acyc, ?_, ?_, ?_⟩
  · intro u hu v hv
    exact distIn_mono_graph hT1_le_T Finset.subset_union_left w hwT_nn (hT1_conn u hu v hv)
  · intro u hu v hv
    exact distIn_mono_graph hT2_le_T Finset.subset_union_right w hwT_nn (hT2_conn u hu v hv)
  · intro u hu v hv
    have h1 := distIn_triangle T (X1 ∪ X2) w hwT_nn (hreach1 u hu y hy)
      (reachIn_trans hreach_yx (hreach2 x hx v hv))
    have h2 := distIn_triangle T (X1 ∪ X2) w hwT_nn hreach_yx (hreach2 x hx v hv)
    have h3 := distIn_le_edge T (X1 ∪ X2) w hwT_nn (mem_union_left _ hy) (mem_union_right _ hx) hTyx
    have h4 := distIn_mono_graph hT1_le_T (Finset.subset_union_left : X1 ⊆ X1 ∪ X2) w hwT_nn
      (hT1_conn u hu y hy)
    have h5 := distIn_mono_graph hT2_le_T (Finset.subset_union_right : X2 ⊆ X1 ∪ X2) w hwT_nn
      (hT2_conn x hx v hv)
    linarith

/-- Total stretch over undirected edges of `G[X]` in tree `T` under original weights `w`. -/
private noncomputable def edgeStretch {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (T : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) : ℝ :=
  ∑ e ∈ edgesIn G X, distIn T X w e.1 e.2 / w e.1 e.2

/-- Edge weight function obtained by halving the weights along a path `p`. -/
private noncomputable def halvePath {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Fin n → Fin n → ℝ) {a b : Fin n} (p : G.Walk a b) (u v : Fin n) : ℝ :=
  if HasDirEdge p u v ∨ HasDirEdge p v u then w u v / 2 else w u v

private lemma halvePath_symm {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Fin n → Fin n → ℝ) (hw_sym : ∀ u v, w u v = w v u)
    {a b : Fin n} (p : G.Walk a b) (u v : Fin n) :
    halvePath w p u v = halvePath w p v u := by
  simp only [halvePath, or_comm, hw_sym u v]

private lemma halvePath_bounds {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    {a b : Fin n} (p : G.Walk a b) {u v : Fin n} (hadj : G.Adj u v) :
    w u v / 2 ≤ halvePath w p u v ∧ halvePath w p u v ≤ w u v := by
  unfold halvePath
  split_ifs <;> constructor <;> linarith [hw_pos u v hadj]

private lemma halvePath_lt_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Fin n → Fin n → ℝ) {a b : Fin n} (p : G.Walk a b) {u v : Fin n}
    (hlt : halvePath w p u v < w u v) : u ∈ p.support ∧ v ∈ p.support := by
  unfold halvePath at hlt
  split_ifs at hlt with h
  · rcases h with h1 | h2
    · exact hasDirEdge_mem_support h1
    · exact (hasDirEdge_mem_support h2).symm
  · linarith

private lemma dwalkLen_halvePath_sub {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Fin n → Fin n → ℝ) {a b c d : Fin n} (p : G.Walk a b) (q : G.Walk c d)
    (hsub : ∀ u v, HasDirEdge q u v → HasDirEdge p u v) :
    dwalkLen (halvePath w p) q = dwalkLen w q / 2 := by
  induction q with
  | nil => simp [dwalkLen]
  | @cons x y z hxy q' ih =>
    have hxy_p : HasDirEdge p x y := hsub x y (Or.inl ⟨rfl, rfl⟩)
    have hq' := ih (fun u v huv => hsub u v (Or.inr huv))
    simp only [dwalkLen, halvePath, hxy_p, true_or, ↓reduceIte, hq']
    ring

private lemma halvePath_is_shortest {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v)
    {x t : Fin n} (p : G.Walk x t) (hp_in : WalkIn W p)
    (hp_short : dwalkLen w p = distIn G W w x t) :
    dwalkLen (halvePath w p) p = distIn G W (halvePath w p) x t := by
  have hw_nn : ∀ a b, G.Adj a b → 0 ≤ w a b := fun a b hab => le_of_lt (hw_pos a b hab)
  have hhp_nn : ∀ a b, G.Adj a b → 0 ≤ halvePath w p a b := fun a b hab =>
    le_trans (by linarith [hw_pos a b hab]) (halvePath_bounds w hw_pos p hab).1
  apply le_antisymm
  · rcases exists_shortest_path G W (halvePath w p) hhp_nn ⟨p, hp_in⟩ with ⟨q, _, hq_in, hq_len⟩
    rw [← hq_len, dwalkLen_halvePath_sub w p p (fun _ _ h => h)]
    have h1 : dwalkLen (fun a b => (1 / 2 : ℝ) * w a b) q ≤ dwalkLen (halvePath w p) q :=
      dwalkLen_mono _ _ (fun a b hab => by
        have := (halvePath_bounds w hw_pos p hab).1; linarith) q
    rw [dwalkLen_scale] at h1
    have h2 : distIn G W w x t ≤ dwalkLen w q := distIn_le_walk G W w hw_nn q hq_in
    linarith
  · exact distIn_le_walk G W (halvePath w p) hhp_nn p hp_in

/-- Postcondition for a hierarchical petal decomposition spanning tree on `X`. -/
private def GoodTree {n : ℕ} (G : SimpleGraph (Fin n)) (w_orig w_i : Fin n → Fin n → ℝ)
    (u : ℝ) (L : ℕ) (X : Finset (Fin n)) (x0 t : Fin n) (T : SimpleGraph (Fin n)) : Prop :=
  T ≤ G ∧ (∀ a b, T.Adj a b → a ∈ X ∧ b ∈ X) ∧ ConnIn T X ∧ T.IsAcyclic ∧
  distIn T X w_orig x0 t ≤ 2 * distIn G X w_i x0 t ∧
  (∀ v ∈ X, distIn T X w_orig x0 v ≤ 4 * distIn G X w_i x0 v) ∧
  edgeStretch G X T w_orig ≤ phiPot u L (edgesIn G X).card

/-- Gluing stretch accounting for a single petal cut `W ⊂ Y`. -/
private lemma glue_edgeStretch_le {n : ℕ} (G : SimpleGraph (Fin n))
    (w_orig w_i : Fin n → Fin n → ℝ)
    (hw_orig_pos : ∀ a b, G.Adj a b → 0 < w_orig a b)
    (hw_orig_sym : ∀ a b, w_orig a b = w_orig b a)
    (hw_bounds : ∀ a b, G.Adj a b → w_orig a b / 2 ≤ w_i a b ∧ w_i a b ≤ w_orig a b)
    {Y W : Finset (Fin n)} (hW_sub : W ⊆ Y) {x0 : Fin n} (hx0 : x0 ∈ Y)
    {T T_Y' T_W : SimpleGraph (Fin n)} (hT_le : T ≤ G) (hT_conn : ConnIn T Y)
    (hdist_Y' : ∀ a ∈ Y \ W, ∀ b ∈ Y \ W, distIn T Y w_orig a b ≤ distIn T_Y' (Y \ W) w_orig a b)
    (hdist_W : ∀ a ∈ W, ∀ b ∈ W, distIn T Y w_orig a b ≤ distIn T_W W w_orig a b)
    {Δ u : ℝ} {L : ℕ}
    (hΔ_ub : ∀ v ∈ Y, distIn G Y w_i x0 v ≤ Δ)
    (hinvB : ∀ v ∈ Y, distIn T Y w_orig x0 v ≤ 4 * distIn G Y w_i x0 v)
    (hstr_Y' : edgeStretch G (Y \ W) T_Y' w_orig ≤ phiPot u L (edgesIn G (Y \ W)).card)
    (hstr_W : edgeStretch G W T_W w_orig ≤ phiPot u L (edgesIn G W).card)
    (hcut_pot : ∑ e ∈ cutEdges G Y W, (8 * Δ / w_i e.1 e.2) +
        phiPot u L (edgesIn G W).card + phiPot u L (edgesIn G (Y \ W)).card ≤
      phiPot u L (edgesIn G Y).card) :
    edgeStretch G Y T w_orig ≤ phiPot u L (edgesIn G Y).card := by
  have hwT_nn : ∀ a b, T.Adj a b → 0 ≤ w_orig a b :=
    fun a b hab => le_of_lt (hw_orig_pos a b (hT_le hab))
  unfold edgeStretch
  rw [edgesIn_partition_sum G hW_sub]
  have h1 : ∑ e ∈ edgesIn G W, distIn T Y w_orig e.1 e.2 / w_orig e.1 e.2 ≤
      edgeStretch G W T_W w_orig := by
    apply Finset.sum_le_sum
    intro e he
    have he' := mem_edgesIn.mp he
    exact div_le_div_of_nonneg_right (hdist_W e.1 he'.1 e.2 he'.2.1)
      (le_of_lt (hw_orig_pos e.1 e.2 he'.2.2.1))
  have h2 : ∑ e ∈ edgesIn G (Y \ W), distIn T Y w_orig e.1 e.2 / w_orig e.1 e.2 ≤
      edgeStretch G (Y \ W) T_Y' w_orig := by
    apply Finset.sum_le_sum
    intro e he
    have he' := mem_edgesIn.mp he
    exact div_le_div_of_nonneg_right (hdist_Y' e.1 he'.1 e.2 he'.2.1)
      (le_of_lt (hw_orig_pos e.1 e.2 he'.2.2.1))
  have h3 : ∑ e ∈ cutEdges G Y W, distIn T Y w_orig e.1 e.2 / w_orig e.1 e.2 ≤
      ∑ e ∈ cutEdges G Y W, (8 * Δ / w_i e.1 e.2) := by
    apply Finset.sum_le_sum
    intro e he
    have he' := mem_edgesIn.mp (mem_filter.mp he).1
    have hadj := he'.2.2.1
    have htri := distIn_triangle T Y w_orig hwT_nn (hT_conn e.1 he'.1 x0 hx0)
      (hT_conn x0 hx0 e.2 he'.2.1)
    have hsym := distIn_symm T Y w_orig hwT_nn hw_orig_sym (hT_conn e.1 he'.1 x0 hx0)
    have hb1 := hinvB e.1 he'.1
    have hb2 := hinvB e.2 he'.2.1
    have hd1 := hΔ_ub e.1 he'.1
    have hd2 := hΔ_ub e.2 he'.2.1
    have hdist_le : distIn T Y w_orig e.1 e.2 ≤ 8 * Δ := by linarith
    have hw_p := hw_orig_pos e.1 e.2 hadj
    have hwi_b := hw_bounds e.1 e.2 hadj
    have hwi_p : 0 < w_i e.1 e.2 := by linarith
    have hΔ_nn : 0 ≤ Δ := by
      have h0 : 0 ≤ distIn G Y w_i x0 x0 :=
        distIn_nonneg G Y w_i
          (fun a b hab => by linarith [hw_orig_pos a b hab, (hw_bounds a b hab).1]) x0 x0
      linarith [hΔ_ub x0 hx0]
    calc distIn T Y w_orig e.1 e.2 / w_orig e.1 e.2
        ≤ (8 * Δ) / w_orig e.1 e.2 := div_le_div_of_nonneg_right hdist_le (le_of_lt hw_p)
      _ ≤ (8 * Δ) / w_i e.1 e.2 := div_le_div_of_nonneg_left (by linarith) hwi_p hwi_b.2
  linarith

/-- Connected induced subgraph on `Y` with two distinct vertices has at least one edge. -/
private lemma card_edgesIn_pos_of_ne {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (hconn : ConnIn G Y) {u v : Fin n} (hu : u ∈ Y) (hv : v ∈ Y) (hne : u ≠ v) :
    1 ≤ (edgesIn G Y).card := by
  rcases hconn u hu v hv with ⟨p, hp⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ b _ hab q =>
    have ha : u ∈ Y := hp u (by simp)
    have hb : b ∈ Y := hp b (by simp)
    have hne_ab : u ≠ b := hab.ne
    have hval_ne : u.val ≠ b.val := fun h => hne_ab (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Finset.card_pos.mpr ⟨(u, b), mem_edgesIn.mpr ⟨ha, hb, hab, hlt⟩⟩
    · exact Finset.card_pos.mpr ⟨(b, u), mem_edgesIn.mpr ⟨hb, ha, hab.symm, hgt⟩⟩

/-- Inner induction carving petals `W_j` until all remaining vertices lie at distance `≤ r0`. -/
private lemma petal_loop_tree {n : ℕ} (G : SimpleGraph (Fin n))
    (w_orig : Fin n → Fin n → ℝ)
    (hw_orig_pos : ∀ a b, G.Adj a b → 0 < w_orig a b)
    (hw_orig_sym : ∀ a b, w_orig a b = w_orig b a)
    {u : ℝ} {L N : ℕ}
    (hL_pos : 1 ≤ L) (hu_gt : 2 < u)
    (hu_lt_pow : u < (2 : ℝ) ^ L) (hpow_le : (2 : ℝ) ^ (L - 1) ≤ u + 1)
    (hu_ge_G : Real.log (2 * ((edgesIn G Finset.univ).card : ℝ)) ≤ u)
    (hIH : ∀ Z : Finset (Fin n), Z.card < N → ConnIn G Z →
      ∀ x0 ∈ Z, ∀ t ∈ Z, ∀ w_i : Fin n → Fin n → ℝ,
        (∀ a b, w_i a b = w_i b a) →
        (∀ a b, G.Adj a b → w_orig a b / 2 ≤ w_i a b ∧ w_i a b ≤ w_orig a b) →
        ∀ P0 : G.Walk x0 t, WalkIn Z P0 → dwalkLen w_i P0 = distIn G Z w_i x0 t →
        (∀ a ∈ Z, ∀ b ∈ Z, G.Adj a b → w_i a b < w_orig a b → a ∈ P0.support ∧ b ∈ P0.support) →
        ∃ T, GoodTree G w_orig w_i u L Z x0 t T)
    (w_i : Fin n → Fin n → ℝ)
    (hw_sym : ∀ a b, w_i a b = w_i b a)
    (hw_bounds : ∀ a b, G.Adj a b → w_orig a b / 2 ≤ w_i a b ∧ w_i a b ≤ w_orig a b)
    {Δ r0 Rp : ℝ} (hΔ_pos : 0 < Δ) (hRp_pos : 0 < Rp) (hΔ_le : Δ ≤ 16 * Rp) (hRp_lt : Rp < r0) :
    ∀ k : ℕ, ∀ Y : Finset (Fin n), Y.card = k → Y.card ≤ N → ConnIn G Y →
      ∀ x0 ∈ Y, ∀ t0 ∈ Y, ∀ P_prot : G.Walk x0 t0,
        WalkIn Y P_prot → dwalkLen w_i P_prot = distIn G Y w_i x0 t0 →
        (∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b → w_i a b < w_orig a b →
          a ∈ P_prot.support ∧ b ∈ P_prot.support) →
        (∀ v ∈ Y, distIn G Y w_i x0 v ≤ Δ) →
        (∀ z ∈ P_prot.support, distIn G Y w_i x0 z < r0 - Rp) →
        (Y.card < N ∨ ∃ v ∈ Y, r0 < distIn G Y w_i x0 v) →
        ∃ T, GoodTree G w_orig w_i u L Y x0 t0 T := by
  have hwi_pos : ∀ a b, G.Adj a b → 0 < w_i a b := fun a b hab => by
    linarith [hw_orig_pos a b hab, (hw_bounds a b hab).1]
  have hwi_nn : ∀ a b, G.Adj a b → 0 ≤ w_i a b := fun a b hab => le_of_lt (hwi_pos a b hab)
  have hw_orig_nn : ∀ a b, G.Adj a b → 0 ≤ w_orig a b :=
    fun a b hab => le_of_lt (hw_orig_pos a b hab)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_loop =>
    intro Y hk hYN hY_conn x0 hx0 t0 ht0 P_prot hP_in hP_short hP_halved hΔ_ub hprot_lt hstrict
    by_cases hfar : ∃ v ∈ Y, r0 < distIn G Y w_i x0 v
    · rcases hfar with ⟨tj, htj_in, htj_far⟩
      have hne_x0_tj : x0 ≠ tj := by
        intro heq; subst heq
        rw [distIn_self G Y w_i hwi_nn hx0] at htj_far
        linarith
      have hmY_pos : 1 ≤ (edgesIn G Y).card :=
        card_edgesIn_pos_of_ne G Y hY_conn hx0 htj_in hne_x0_tj
      have hu_ge_Y : Real.log (2 * ((edgesIn G Y).card : ℝ)) ≤ u := by
        have hle : (edgesIn G Y).card ≤ (edgesIn G Finset.univ).card :=
          Finset.card_le_card (edgesIn_mono (Finset.subset_univ Y))
        have h1 : Real.log (2 * ((edgesIn G Y).card : ℝ)) ≤
            Real.log (2 * ((edgesIn G Finset.univ).card : ℝ)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hle)
        linarith
      rcases exists_shortest_path G Y w_i hwi_nn (hY_conn x0 hx0 tj htj_in) with
        ⟨Pj, _, hPj_in, hPj_short⟩
      rcases exists_good_petal_radius G Y w_i hwi_pos hw_sym hY_conn hx0 htj_in Pj
          hRp_pos hΔ_pos hΔ_le hL_pos hu_gt hu_lt_pow hpow_le hmY_pos hu_ge_Y
        with ⟨rj, hrj_lo, hrj_hi, hcut_pot⟩
      let W := petalSet G Y w_i Pj rj
      let Y' := Y \ W
      have hW_sub : W ⊆ Y := Finset.filter_subset _ Y
      have hrj_nn : 0 ≤ rj := by linarith
      have hrj_lt : rj < distIn G Y w_i x0 tj := by linarith
      have hcomp := petal_complement_props G Y w_i hwi_pos hw_sym hY_conn hx0 htj_in Pj
        hPj_in hPj_short rj hrj_lt
      have hW_conn := petal_connected G Y w_i hwi_pos hY_conn hx0 htj_in Pj rj hrj_nn
      rcases petal_portal_and_dist G Y w_i hwi_pos hw_sym hY_conn hx0 htj_in Pj
          hPj_in hPj_short rj hrj_nn hrj_lt
        with ⟨yj, xj, hyx, P_pre, P_suf, hPjeq, hpre_in, hsuf_in, hyj_in, hxj_in, hdx_yx,
          htau_x, htau_y, htau_x_le, htau_y_gt, hsuf_len, hcone⟩
      -- Every vertex in W has distance > r0 - Rp from x0, so W is disjoint from P_prot.
      have hW_far : ∀ v ∈ W, r0 - Rp < distIn G Y w_i x0 v := by
        intro v hv
        have hvY : v ∈ Y := hW_sub hv
        have hv_tau : petalTau G Y w_i Pj v ≤ rj := (mem_filter.mp hv).2
        have hdiff := petalTau_ge_diff G Y w_i hwi_pos hw_sym hY_conn hx0 htj_in Pj
          hPj_in hPj_short hvY
        linarith
      have hP_in_Y' : WalkIn Y' P_prot := by
        intro z hz
        simp only [Y', mem_sdiff]
        exact ⟨hP_in z hz, fun hzW => by linarith [hprot_lt z hz, hW_far z hzW]⟩
      have hW_unhalved : ∀ a ∈ W, ∀ b ∈ W, G.Adj a b → w_i a b = w_orig a b := by
        intro a ha b hb hadj
        have hle := (hw_bounds a b hadj).2
        by_contra hne
        have hlt : w_i a b < w_orig a b := lt_of_le_of_ne hle hne
        have hmem := hP_halved a (hW_sub ha) b (hW_sub hb) hadj hlt
        linarith [hprot_lt a hmem.1, hW_far a ha]
      have hcard_Y'_lt : Y'.card < k := by
        have hsub : Y' ⊂ Y := Finset.sdiff_ssubset hW_sub ⟨tj, hW_conn.1⟩
        have := Finset.card_lt_card hsub
        omega
      have hcard_W_lt : W.card < N := by
        have hsub : W ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hW_sub, fun heq => by
          have hx0W : x0 ∈ W := heq.symm ▸ hx0
          exact (mem_sdiff.mp hcomp.1).2 hx0W⟩
        have := Finset.card_lt_card hsub
        omega
      -- Recurse on Y' via inner induction.
      have ht0_in_Y' : t0 ∈ Y' := hP_in_Y' t0 (by simp)
      have hP_short_Y' : dwalkLen w_i P_prot = distIn G Y' w_i x0 t0 := by
        rw [hP_short, hcomp.2.2 t0 ht0_in_Y']
      have hP_halved_Y' : ∀ a ∈ Y', ∀ b ∈ Y', G.Adj a b → w_i a b < w_orig a b →
          a ∈ P_prot.support ∧ b ∈ P_prot.support :=
        fun a ha b hb hadj hlt => hP_halved a (sdiff_subset ha) b (sdiff_subset hb) hadj hlt
      have hΔ_ub_Y' : ∀ v ∈ Y', distIn G Y' w_i x0 v ≤ Δ := fun v hv => by
        rw [hcomp.2.2 v hv]; exact hΔ_ub v (sdiff_subset hv)
      have hprot_lt_Y' : ∀ z ∈ P_prot.support, distIn G Y' w_i x0 z < r0 - Rp := fun z hz => by
        rw [hcomp.2.2 z (hP_in_Y' z hz)]; exact hprot_lt z hz
      rcases ih_loop Y'.card hcard_Y'_lt Y' rfl (by omega) hcomp.2.1 x0 hcomp.1 t0 ht0_in_Y'
          P_prot hP_in_Y' hP_short_Y' hP_halved_Y' hΔ_ub_Y' hprot_lt_Y' (Or.inl (by omega))
        with ⟨T_Y', hTY'_le, hTY'_in, hTY'_conn, hTY'_acyc, hTY'_A, hTY'_B, hTY'_C⟩
      -- Recurse on W via outer IH with halved weights on P_suf.
      let w_W := halvePath w_orig P_suf
      have hsuf_orig_short : dwalkLen w_orig P_suf = distIn G W w_orig xj tj := by
        have heq_len : dwalkLen w_orig P_suf = dwalkLen w_i P_suf :=
          dwalkLen_congr_in W w_orig w_i (fun a ha b hb hab => (hW_unhalved a ha b hb hab).symm)
            P_suf hsuf_in
        apply le_antisymm
        · rcases exists_shortest_path G W w_orig hw_orig_nn (hW_conn.2 xj hxj_in tj hW_conn.1)
            with ⟨q, _, hq_in, hq_len⟩
          have hq_eq : dwalkLen w_orig q = dwalkLen w_i q :=
            dwalkLen_congr_in W w_orig w_i (fun a ha b hb hab => (hW_unhalved a ha b hb hab).symm)
              q hq_in
          have htri := distIn_triangle G Y w_i hwi_nn (hY_conn x0 hx0 xj (hW_sub hxj_in))
            ⟨q, walkIn_mono hW_sub hq_in⟩
          have hq_le := distIn_le_walk G Y w_i hwi_nn q (walkIn_mono hW_sub hq_in)
          linarith
        · exact distIn_le_walk G W w_orig hw_orig_nn P_suf hsuf_in
      have hsuf_wW_short : dwalkLen w_W P_suf = distIn G W w_W xj tj :=
        halvePath_is_shortest G W w_orig hw_orig_pos P_suf hsuf_in hsuf_orig_short
      rcases hIH W hcard_W_lt hW_conn.2 xj hxj_in tj hW_conn.1 w_W
          (halvePath_symm w_orig hw_orig_sym P_suf)
          (fun a b hab => halvePath_bounds w_orig hw_orig_pos P_suf hab)
          P_suf hsuf_in hsuf_wW_short
          (fun a _ b _ _ hlt => halvePath_lt_mem w_orig P_suf hlt)
        with ⟨T_W, hTW_le, hTW_in, hTW_conn, hTW_acyc, hTW_A, hTW_B, hTW_C⟩
      -- Glue T_Y' and T_W via bridge (yj, xj).
      have hdisj : Disjoint Y' W := Finset.sdiff_disjoint
      have hunion : Y' ∪ W = Y := Finset.sdiff_union_of_subset hW_sub
      have hglue := glueTree_props G T_Y' T_W hdisj hyj_in hxj_in hyx hTY'_le hTW_le
        hTY'_in hTW_in hTY'_conn hTW_conn hTY'_acyc hTW_acyc w_orig hw_orig_nn
      have hyx_ne : yj ≠ xj := fun h => Finset.disjoint_left.mp hdisj hyj_in (h ▸ hxj_in)
      let T_Y := glueTree T_Y' T_W hyx_ne
      rcases hglue with ⟨hT_le, hT_in, hT_conn, hT_acyc, hdist_Y', hdist_W, hdist_cross⟩
      rw [hunion] at hT_in hT_conn hdist_Y' hdist_W hdist_cross
      have hinvA : distIn T_Y Y w_orig x0 t0 ≤ 2 * distIn G Y w_i x0 t0 := by
        have h1 := hdist_Y' x0 hcomp.1 t0 ht0_in_Y'
        rw [hcomp.2.2 t0 ht0_in_Y'] at hTY'_A
        linarith
      have hinvB : ∀ v ∈ Y, distIn T_Y Y w_orig x0 v ≤ 4 * distIn G Y w_i x0 v := by
        intro v hv
        by_cases hvW : v ∈ W
        · rcases hcone v hvW with ⟨z, hz_suf, hdx_xz, hdx_zt, hcone_ineq⟩
          have hzW : z ∈ W := hsuf_in z hz_suf
          have hcross := hdist_cross x0 hcomp.1 v hvW
          have hByj := hTY'_B yj hyj_in
          rw [hcomp.2.2 yj hyj_in] at hByj
          have hBv := hTW_B v hvW
          have hwW_nn : ∀ a b, G.Adj a b → 0 ≤ w_W a b := fun a b hab =>
            le_trans (by linarith [hw_orig_pos a b hab])
              (halvePath_bounds w_orig hw_orig_pos P_suf hab).1
          have htriW := distIn_triangle G W w_W hwW_nn (hW_conn.2 xj hxj_in z hzW)
            (hW_conn.2 z hzW v hvW)
          have hxz_wW : distIn G W w_W xj z ≤ (distIn G Y w_i x0 z - distIn G Y w_i x0 xj) / 2 := by
            let P_xz := P_suf.takeUntil z hz_suf
            have hPxz_in : WalkIn W P_xz := fun a ha =>
              hsuf_in a (SimpleGraph.Walk.support_takeUntil_subset_support P_suf hz_suf ha)
            have hPxz_sub : ∀ a b, HasDirEdge P_xz a b → HasDirEdge P_suf a b := by
              intro a b hab
              have hsp := SimpleGraph.Walk.take_spec P_suf hz_suf
              rw [← hsp, hasDirEdge_append_iff]; exact Or.inl hab
            have h1 := distIn_le_walk G W w_W hwW_nn P_xz hPxz_in
            rw [dwalkLen_halvePath_sub w_orig P_suf P_xz hPxz_sub] at h1
            have h2 : dwalkLen w_orig P_xz = dwalkLen w_i P_xz :=
              dwalkLen_congr_in W w_orig w_i (fun a ha b hb hab => (hW_unhalved a ha b hb hab).symm)
                P_xz hPxz_in
            have hPxz_wi : dwalkLen w_i P_xz = distIn G Y w_i x0 z - distIn G Y w_i x0 xj := by
              have hP_sub_spec := SimpleGraph.Walk.take_spec P_suf hz_suf
              have hP_drop_in : WalkIn W (P_suf.dropUntil z hz_suf) := fun a ha =>
                hsuf_in a (SimpleGraph.Walk.support_dropUntil_subset_support P_suf hz_suf ha)
              have hsum : dwalkLen w_i P_xz + dwalkLen w_i (P_suf.dropUntil z hz_suf) =
                  distIn G Y w_i x0 tj - distIn G Y w_i x0 xj := by
                rw [← dwalkLen_append, hP_sub_spec, hsuf_len]
              have hle1 : distIn G Y w_i x0 z ≤ distIn G Y w_i x0 xj + dwalkLen w_i P_xz := by
                have ht1 := distIn_triangle G Y w_i hwi_nn (hY_conn x0 hx0 xj (hW_sub hxj_in))
                  ⟨P_xz, walkIn_mono hW_sub hPxz_in⟩
                have ht2 := distIn_le_walk G Y w_i hwi_nn P_xz (walkIn_mono hW_sub hPxz_in)
                linarith
              have hle2 : distIn G Y w_i x0 tj ≤
                  distIn G Y w_i x0 z + dwalkLen w_i (P_suf.dropUntil z hz_suf) := by
                have ht1 := distIn_triangle G Y w_i hwi_nn (hY_conn x0 hx0 z (hW_sub hzW))
                  ⟨P_suf.dropUntil z hz_suf, walkIn_mono hW_sub hP_drop_in⟩
                have ht2 := distIn_le_walk G Y w_i hwi_nn (P_suf.dropUntil z hz_suf)
                  (walkIn_mono hW_sub hP_drop_in)
                linarith
              linarith
            linarith
          have hzv_wW : distIn G W w_W z v ≤ distIn G W w_i z v := by
            rcases exists_shortest_path G W w_i hwi_nn (hW_conn.2 z hzW v hvW)
              with ⟨q, _, hq_in, hq_len⟩
            have h1 := distIn_le_walk G W w_W hwW_nn q hq_in
            have h2 : dwalkLen w_W q ≤ dwalkLen w_orig q :=
              dwalkLen_mono w_W w_orig
                (fun a b hab => (halvePath_bounds w_orig hw_orig_pos P_suf hab).2) q
            have h3 : dwalkLen w_orig q = dwalkLen w_i q :=
              dwalkLen_congr_in W w_orig w_i (fun a ha b hb hab => (hW_unhalved a ha b hb hab).symm)
                q hq_in
            linarith
          have hyx_w : w_orig yj xj ≤ 2 * w_i yj xj := by linarith [(hw_bounds yj xj hyx).1]
          have htau_v_le : petalTau G Y w_i Pj v ≤ rj := (mem_filter.mp hvW).2
          linarith
        · have hvY' : v ∈ Y' := mem_sdiff.mpr ⟨hv, hvW⟩
          have h1 := hdist_Y' x0 hcomp.1 v hvY'
          have h2 := hTY'_B v hvY'
          rw [hcomp.2.2 v hvY'] at h2
          linarith
      have hinvC : edgeStretch G Y T_Y w_orig ≤ phiPot u L (edgesIn G Y).card :=
        glue_edgeStretch_le G w_orig w_i hw_orig_pos hw_orig_sym hw_bounds hW_sub hx0
          hT_le hT_conn hdist_Y' hdist_W hΔ_ub hinvB hTY'_C hTW_C hcut_pot
      exact ⟨T_Y, hT_le, hT_in, hT_conn, hT_acyc, hinvA, hinvB, hinvC⟩
    · push Not at hfar
      have hcard_lt : Y.card < N := by
        rcases hstrict with hlt | ⟨v, hv, hgt⟩
        · exact hlt
        · linarith [hfar v hv]
      exact hIH Y hcard_lt hY_conn x0 hx0 t0 ht0 w_i hw_sym hw_bounds
        P_prot hP_in hP_short hP_halved

/-- Outer strong induction building a hierarchical petal decomposition spanning tree on `X`. -/
private lemma exists_good_tree {n : ℕ} (G : SimpleGraph (Fin n))
    (w_orig : Fin n → Fin n → ℝ)
    (hw_orig_pos : ∀ a b, G.Adj a b → 0 < w_orig a b)
    (hw_orig_sym : ∀ a b, w_orig a b = w_orig b a)
    {u : ℝ} {L : ℕ}
    (hL_pos : 1 ≤ L) (hu_gt : 2 < u)
    (hu_lt_pow : u < (2 : ℝ) ^ L) (hpow_le : (2 : ℝ) ^ (L - 1) ≤ u + 1)
    (hu_ge_G : Real.log (2 * ((edgesIn G Finset.univ).card : ℝ)) ≤ u) :
    ∀ k : ℕ, ∀ X : Finset (Fin n), X.card = k → ConnIn G X →
      ∀ x0 ∈ X, ∀ t ∈ X, ∀ w_i : Fin n → Fin n → ℝ,
        (∀ a b, w_i a b = w_i b a) →
        (∀ a b, G.Adj a b → w_orig a b / 2 ≤ w_i a b ∧ w_i a b ≤ w_orig a b) →
        ∀ P0 : G.Walk x0 t, WalkIn X P0 → dwalkLen w_i P0 = distIn G X w_i x0 t →
        (∀ a ∈ X, ∀ b ∈ X, G.Adj a b → w_i a b < w_orig a b → a ∈ P0.support ∧ b ∈ P0.support) →
        ∃ T, GoodTree G w_orig w_i u L X x0 t T := by
  have hw_orig_nn : ∀ a b, G.Adj a b → 0 ≤ w_orig a b :=
    fun a b hab => le_of_lt (hw_orig_pos a b hab)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro X hk hX_conn x0 hx0 t ht w_i hw_sym hw_bounds P0 hP0_in hP0_short hP0_halved
    have hwi_pos : ∀ a b, G.Adj a b → 0 < w_i a b := fun a b hab => by
      linarith [hw_orig_pos a b hab, (hw_bounds a b hab).1]
    have hwi_nn : ∀ a b, G.Adj a b → 0 ≤ w_i a b := fun a b hab => le_of_lt (hwi_pos a b hab)
    have hIH_clean : ∀ Z : Finset (Fin n), Z.card < X.card → ConnIn G Z →
        ∀ x0' ∈ Z, ∀ t' ∈ Z, ∀ w' : Fin n → Fin n → ℝ,
          (∀ a b, w' a b = w' b a) →
          (∀ a b, G.Adj a b → w_orig a b / 2 ≤ w' a b ∧ w' a b ≤ w_orig a b) →
          ∀ P' : G.Walk x0' t', WalkIn Z P' → dwalkLen w' P' = distIn G Z w' x0' t' →
          (∀ a ∈ Z, ∀ b ∈ Z, G.Adj a b → w' a b < w_orig a b → a ∈ P'.support ∧ b ∈ P'.support) →
          ∃ T, GoodTree G w_orig w' u L Z x0' t' T :=
      fun Z hlt => ih Z.card (hk ▸ hlt) Z rfl
    by_cases hcard1 : X.card ≤ 1
    · -- Base case |X| = 1: empty graph ⊥ is a tree on {x0}.
      have hsing : ∀ v ∈ X, v = x0 := by
        intro v hv
        have h1 : X = {x0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx0, fun z hz => by
          by_contra hne
          have h2 : ({x0, z} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hne)
          have hsub : ({x0, z} : Finset (Fin n)) ⊆ X := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          omega⟩
        rw [h1, mem_singleton] at hv; exact hv
      refine ⟨⊥, bot_le, fun _ _ h => False.elim h, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb
        rw [hsing a ha, hsing b hb]
        exact ⟨.nil, by
          intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rwa [hz]⟩
      · intro v c hc
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons h _ => exact False.elim h
      · rw [hsing t ht, distIn_self ⊥ X w_orig (fun _ _ h => False.elim h) hx0,
          distIn_self G X w_i hwi_nn hx0]
        linarith
      · intro v hv
        rw [hsing v hv, distIn_self ⊥ X w_orig (fun _ _ h => False.elim h) hx0,
          distIn_self G X w_i hwi_nn hx0]
        linarith
      · have hemp : edgesIn G X = ∅ := by
          ext e; simp only [mem_edgesIn, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2, hadj, _⟩
          rw [hsing e.1 h1, hsing e.2 h2] at hadj
          exact G.loopless.irrefl x0 hadj
        simp [edgeStretch, hemp, phiPot, phiUnit]
    · -- |X| ≥ 2: let Δ = max_{v ∈ X} distIn G X w_i x0 v > 0.
      have hcard2 : 2 ≤ X.card := by omega
      have hne_ex : ∃ v ∈ X, v ≠ x0 := by
        by_contra hall; push Not at hall
        have hsub : X ⊆ {x0} := fun v hv => mem_singleton.mpr (hall v hv)
        have := Finset.card_le_card hsub
        simp at this; omega
      rcases Finset.exists_max_image X (fun v => distIn G X w_i x0 v) ⟨x0, hx0⟩ with
        ⟨vmax, hvmax_in, hvmax_max⟩
      let Δ := distIn G X w_i x0 vmax
      have hΔ_pos : 0 < Δ := by
        rcases hne_ex with ⟨v1, hv1_in, hv1_ne⟩
        have hpos := distIn_pos_of_ne G X w_i hwi_pos (hX_conn x0 hx0 v1 hv1_in) hv1_ne.symm
        exact lt_of_lt_of_le hpos (hvmax_max v1 hv1_in)
      by_cases hcase : distIn G X w_i x0 t ≤ Δ / 2
      · -- Case I: dx t ≤ Δ / 2. Run petal_loop_tree directly on X with r0 = 3Δ/4, Rp = Δ/8.
        have hprot_lt : ∀ z ∈ P0.support, distIn G X w_i x0 z < 3 * Δ / 4 - Δ / 8 := by
          intro z hz
          have hsub := shortest_path_sub G X w_i hwi_nn P0 hP0_in hP0_short hz
          have hnn := distIn_nonneg G X w_i hwi_nn z t
          linarith [hsub.2.2]
        exact petal_loop_tree G w_orig hw_orig_pos hw_orig_sym hL_pos hu_gt hu_lt_pow hpow_le
          hu_ge_G hIH_clean w_i hw_sym hw_bounds hΔ_pos (by linarith) (by linarith) (by linarith)
          X.card X rfl le_rfl hX_conn x0 hx0 t ht P0 hP0_in hP0_short hP0_halved
          hvmax_max hprot_lt (Or.inr ⟨vmax, hvmax_in, by linarith⟩)
      · -- Case II: dx t > Δ / 2. Carve first petal W1 with t1 = t, R1 = dx t / 2.
        push Not at hcase
        let R1 := distIn G X w_i x0 t / 2
        have hR1_pos : 0 < R1 := by dsimp only [R1]; linarith
        have hΔ_le_R1 : Δ ≤ 16 * R1 := by dsimp only [R1]; linarith
        have hne_x0_t : x0 ≠ t := by
          intro heq; subst heq
          rw [distIn_self G X w_i hwi_nn hx0] at hcase; linarith
        have hmX_pos : 1 ≤ (edgesIn G X).card :=
          card_edgesIn_pos_of_ne G X hX_conn hx0 ht hne_x0_t
        have hu_ge_X : Real.log (2 * ((edgesIn G X).card : ℝ)) ≤ u := by
          have hle : (edgesIn G X).card ≤ (edgesIn G Finset.univ).card :=
            Finset.card_le_card (edgesIn_mono (Finset.subset_univ X))
          have h1 : Real.log (2 * ((edgesIn G X).card : ℝ)) ≤
              Real.log (2 * ((edgesIn G Finset.univ).card : ℝ)) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hle)
          linarith
        rcases exists_good_petal_radius G X w_i hwi_pos hw_sym hX_conn hx0 ht P0
            hR1_pos hΔ_pos hΔ_le_R1 hL_pos hu_gt hu_lt_pow hpow_le hmX_pos hu_ge_X
          with ⟨r1, hr1_lo, hr1_hi, hcut_pot⟩
        let W1 := petalSet G X w_i P0 r1
        let Y1 := X \ W1
        have hW1_sub : W1 ⊆ X := Finset.filter_subset _ X
        have hr1_nn : 0 ≤ r1 := by linarith
        have hr1_lt : r1 < distIn G X w_i x0 t := by dsimp only [R1] at hr1_hi; linarith
        have hcomp1 := petal_complement_props G X w_i hwi_pos hw_sym hX_conn hx0 ht P0
          hP0_in hP0_short r1 hr1_lt
        have hW1_conn := petal_connected G X w_i hwi_pos hX_conn hx0 ht P0 r1 hr1_nn
        rcases petal_portal_and_dist G X w_i hwi_pos hw_sym hX_conn hx0 ht P0
            hP0_in hP0_short r1 hr1_nn hr1_lt
          with ⟨y1, x1, hyx1, P_pre1, P_suf1, hP0eq, hpre1_in, hsuf1_in, hy1_in, hx1_in,
            hdx_yx1, htau_x1, htau_y1, htau_x1_le, htau_y1_gt, hsuf1_len, hcone1⟩
        have hcard_Y1_lt : Y1.card < X.card :=
          Finset.card_lt_card (Finset.sdiff_ssubset hW1_sub ⟨t, hW1_conn.1⟩)
        have hcard_W1_lt : W1.card < X.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW1_sub, fun heq => by
            have hx0W : x0 ∈ W1 := heq ▸ hx0
            exact (mem_sdiff.mp hcomp1.1).2 hx0W⟩)
        -- Properties of P_pre1 inside Y1 = X \ W1.
        have hpre1_mem_P0 : ∀ z ∈ P_pre1.support, z ∈ P0.support := by
          intro z hz; rw [hP0eq, SimpleGraph.Walk.support_append]; exact List.mem_append_left _ hz
        have hsuf1_mem_P0 : ∀ z ∈ P_suf1.support, z ∈ P0.support := by
          intro z hz; rw [hP0eq, SimpleGraph.Walk.support_append]
          have : z ∈ (SimpleGraph.Walk.cons hyx1 P_suf1).support.tail := by simp [hz]
          exact List.mem_append_right _ this
        have hpre1_short_Y1 : dwalkLen w_i P_pre1 = distIn G Y1 w_i x0 y1 := by
          rw [hcomp1.2.2 y1 hy1_in]
          have h1 : dwalkLen w_i P_pre1 + w_i y1 x1 + dwalkLen w_i P_suf1 =
              distIn G X w_i x0 t := by
            rw [← hP0_short, hP0eq, dwalkLen_append]; simp only [dwalkLen]; ring
          linarith
        have hpre1_halved : ∀ a ∈ Y1, ∀ b ∈ Y1, G.Adj a b → w_i a b < w_orig a b →
            a ∈ P_pre1.support ∧ b ∈ P_pre1.support := by
          intro a ha b hb hadj hlt
          have hmem := hP0_halved a (sdiff_subset ha) b (sdiff_subset hb) hadj hlt
          have hnot_W : ∀ z, z ∈ Y1 → z ∈ P0.support → z ∈ P_pre1.support := by
            intro z hzY hzP
            rw [hP0eq, SimpleGraph.Walk.support_append] at hzP
            rcases List.mem_append.mp hzP with h1 | h2
            · exact h1
            · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
              exact False.elim ((mem_sdiff.mp hzY).2 (hsuf1_in z h2))
          exact ⟨hnot_W a ha hmem.1, hnot_W b hb hmem.2⟩
        have hpre1_lt : ∀ z ∈ P_pre1.support, distIn G Y1 w_i x0 z < 7 * Δ / 8 - Δ / 16 := by
          intro z hz
          rw [hcomp1.2.2 z (hpre1_in z hz)]
          have hsub := shortest_path_sub G X w_i hwi_nn P_pre1
            (walkIn_mono sdiff_subset hpre1_in)
            (by rw [hpre1_short_Y1, hcomp1.2.2 y1 hy1_in]) hz
          have hnn := distIn_nonneg G X w_i hwi_nn z y1
          have hdy1 : distIn G X w_i x0 y1 < 3 * Δ / 4 := by
            have ht_le : distIn G X w_i x0 t ≤ Δ := hvmax_max t ht
            dsimp only [R1] at hr1_lo
            linarith
          linarith [hsub.2.2]
        have hΔ_ub_Y1 : ∀ v ∈ Y1, distIn G Y1 w_i x0 v ≤ Δ := fun v hv => by
          rw [hcomp1.2.2 v hv]; exact hvmax_max v (sdiff_subset hv)
        -- Call petal_loop_tree on Y1 with r0 = 7Δ/8, Rp = Δ/16, target y1.
        rcases petal_loop_tree G w_orig hw_orig_pos hw_orig_sym hL_pos hu_gt hu_lt_pow hpow_le
            hu_ge_G hIH_clean w_i hw_sym hw_bounds hΔ_pos (by linarith) (by linarith) (by linarith)
            Y1.card Y1 rfl (le_of_lt hcard_Y1_lt) hcomp1.2.1 x0 hcomp1.1 y1 hy1_in
            P_pre1 hpre1_in hpre1_short_Y1 hpre1_halved hΔ_ub_Y1 hpre1_lt (Or.inl hcard_Y1_lt)
          with ⟨T_Y1, hTY1_le, hTY1_in, hTY1_conn, hTY1_acyc, hTY1_A, hTY1_B, hTY1_C⟩
        -- Call outer IH on W1 with root x1, target t, unchanged weights w_i!
        have hsuf1_short_W1 : dwalkLen w_i P_suf1 = distIn G W1 w_i x1 t := by
          apply le_antisymm
          · rcases exists_shortest_path G W1 w_i hwi_nn (hW1_conn.2 x1 hx1_in t hW1_conn.1)
              with ⟨q, _, hq_in, hq_len⟩
            have htri := distIn_triangle G X w_i hwi_nn (hX_conn x0 hx0 x1 (hW1_sub hx1_in))
              ⟨q, walkIn_mono hW1_sub hq_in⟩
            have hq_le := distIn_le_walk G X w_i hwi_nn q (walkIn_mono hW1_sub hq_in)
            linarith
          · exact distIn_le_walk G W1 w_i hwi_nn P_suf1 hsuf1_in
        have hsuf1_halved : ∀ a ∈ W1, ∀ b ∈ W1, G.Adj a b → w_i a b < w_orig a b →
            a ∈ P_suf1.support ∧ b ∈ P_suf1.support := by
          intro a ha b hb hadj hlt
          have hmem := hP0_halved a (hW1_sub ha) b (hW1_sub hb) hadj hlt
          have hnot_Y1 : ∀ z, z ∈ W1 → z ∈ P0.support → z ∈ P_suf1.support := by
            intro z hzW hzP
            rw [hP0eq, SimpleGraph.Walk.support_append] at hzP
            rcases List.mem_append.mp hzP with h1 | h2
            · exact False.elim ((mem_sdiff.mp (hpre1_in z h1)).2 hzW)
            · simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
              exact h2
          exact ⟨hnot_Y1 a ha hmem.1, hnot_Y1 b hb hmem.2⟩
        rcases hIH_clean W1 hcard_W1_lt hW1_conn.2 x1 hx1_in t hW1_conn.1 w_i hw_sym hw_bounds
            P_suf1 hsuf1_in hsuf1_short_W1 hsuf1_halved
          with ⟨T_W1, hTW1_le, hTW1_in, hTW1_conn, hTW1_acyc, hTW1_A, hTW1_B, hTW1_C⟩
        -- Glue T_Y1 and T_W1 via bridge (y1, x1).
        have hdisj1 : Disjoint Y1 W1 := Finset.sdiff_disjoint
        have hunion1 : Y1 ∪ W1 = X := Finset.sdiff_union_of_subset hW1_sub
        have hyx1_ne : y1 ≠ x1 := fun h => Finset.disjoint_left.mp hdisj1 hy1_in (h ▸ hx1_in)
        let T_X := glueTree T_Y1 T_W1 hyx1_ne
        have hglue1 := glueTree_props G T_Y1 T_W1 hdisj1 hy1_in hx1_in hyx1 hTY1_le hTW1_le
          hTY1_in hTW1_in hTY1_conn hTW1_conn hTY1_acyc hTW1_acyc w_orig hw_orig_nn
        rcases hglue1 with ⟨hT_le, hT_in, hT_conn, hT_acyc, hdist_Y1, hdist_W1, hdist_cross1⟩
        rw [hunion1] at hT_in hT_conn hdist_Y1 hdist_W1 hdist_cross1
        have hyx1_w : w_orig y1 x1 ≤ 2 * w_i y1 x1 := by linarith [(hw_bounds y1 x1 hyx1).1]
        have hinvA : distIn T_X X w_orig x0 t ≤ 2 * distIn G X w_i x0 t := by
          have hcross := hdist_cross1 x0 hcomp1.1 t hW1_conn.1
          rw [hcomp1.2.2 y1 hy1_in] at hTY1_A
          linarith
        have hinvB : ∀ v ∈ X, distIn T_X X w_orig x0 v ≤ 4 * distIn G X w_i x0 v := by
          intro v hv
          by_cases hvW : v ∈ W1
          · rcases hcone1 v hvW with ⟨z, hz_suf, hdx_xz, hdx_zt, hcone_ineq⟩
            have hzW : z ∈ W1 := hsuf1_in z hz_suf
            have hcross := hdist_cross1 x0 hcomp1.1 v hvW
            rw [hcomp1.2.2 y1 hy1_in] at hTY1_A
            have hBv := hTW1_B v hvW
            have htriW := distIn_triangle G W1 w_i hwi_nn (hW1_conn.2 x1 hx1_in z hzW)
              (hW1_conn.2 z hzW v hvW)
            have hxz_W1 : distIn G W1 w_i x1 z ≤ distIn G X w_i x0 z - distIn G X w_i x0 x1 := by
              have hP_sub := shortest_path_sub G W1 w_i hwi_nn P_suf1 hsuf1_in hsuf1_short_W1 hz_suf
              have hPxz_in : WalkIn X (P_suf1.takeUntil z hz_suf) := fun a ha =>
                hW1_sub (hsuf1_in a
                  (SimpleGraph.Walk.support_takeUntil_subset_support P_suf1 hz_suf ha))
              have hdrop_in : WalkIn X (P_suf1.dropUntil z hz_suf) := fun a ha =>
                hW1_sub (hsuf1_in a
                  (SimpleGraph.Walk.support_dropUntil_subset_support P_suf1 hz_suf ha))
              have hle1 : distIn G X w_i x0 z ≤
                  distIn G X w_i x0 x1 + dwalkLen w_i (P_suf1.takeUntil z hz_suf) := by
                have ht1 := distIn_triangle G X w_i hwi_nn (hX_conn x0 hx0 x1 (hW1_sub hx1_in))
                  ⟨_, hPxz_in⟩
                have ht2 := distIn_le_walk G X w_i hwi_nn _ hPxz_in
                linarith
              have hle2 : distIn G X w_i x0 t ≤
                  distIn G X w_i x0 z + dwalkLen w_i (P_suf1.dropUntil z hz_suf) := by
                have ht1 := distIn_triangle G X w_i hwi_nn (hX_conn x0 hx0 z (hW1_sub hzW))
                  ⟨_, hdrop_in⟩
                have ht2 := distIn_le_walk G X w_i hwi_nn _ hdrop_in
                linarith
              linarith [hP_sub.1, hP_sub.2.1, hP_sub.2.2]
            have htau_v_le : petalTau G X w_i P0 v ≤ r1 := (mem_filter.mp hvW).2
            dsimp only [R1] at hr1_hi
            linarith
          · have hvY1 : v ∈ Y1 := mem_sdiff.mpr ⟨hv, hvW⟩
            have h1 := hdist_Y1 x0 hcomp1.1 v hvY1
            have h2 := hTY1_B v hvY1
            rw [hcomp1.2.2 v hvY1] at h2
            linarith
        have hinvC : edgeStretch G X T_X w_orig ≤ phiPot u L (edgesIn G X).card :=
          glue_edgeStretch_le G w_orig w_i hw_orig_pos hw_orig_sym hw_bounds hW1_sub hx0
            hT_le hT_conn hdist_Y1 hdist_W1 hvmax_max hinvB hTY1_C hTW1_C hcut_pot
        exact ⟨T_X, hT_le, hT_in, hT_conn, hT_acyc, hinvA, hinvB, hinvC⟩

/-! ## Section 5: Asymptotic Constants and `BR.solution` -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp (1 / 2) < 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) h1
  rwa [Real.log_exp] at hlog

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (4 : ℝ) < Real.exp 2 := by rw [hsq]; nlinarith
  have hlog := Real.log_lt_log (by norm_num) h4
  rwa [Real.log_exp] at hlog

private lemma inv25_lt_log_log_three : (1 / 25 : ℝ) < Real.log (Real.log 3) := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h25 : Real.exp (1 / 25) < 21 / 20 := by
    have hpos : 0 < Real.exp (1 / 25) := Real.exp_pos _
    have hpow : (Real.exp (1 / 25)) ^ 25 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge; push Not at hge
    have h1 : (21 / 20 : ℝ) ^ 25 ≤ (Real.exp (1 / 25)) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) hge 25
    rw [hpow] at h1
    have h2 : (2.72 : ℝ) < (21 / 20 : ℝ) ^ 25 := by norm_num
    linarith
  have h21 : Real.exp (21 / 20) < 3 := by
    have hpos : 0 < Real.exp (21 / 20) := Real.exp_pos _
    have hpow : (Real.exp (21 / 20)) ^ 20 = (Real.exp 1) ^ 21 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    by_contra hge; push Not at hge
    have h1 : (3 : ℝ) ^ 20 ≤ (Real.exp (21 / 20)) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hge 20
    have h2 : (Real.exp 1) ^ 21 < (2.72 : ℝ) ^ 21 :=
      pow_lt_pow_left₀ he (le_of_lt hpos1) (by norm_num)
    have h3 : (2.72 : ℝ) ^ 21 < (3 : ℝ) ^ 20 := by norm_num
    linarith
  have hlog3 : (21 / 20 : ℝ) < Real.log 3 := by
    have h1 := Real.log_lt_log (Real.exp_pos (21 / 20)) h21
    rwa [Real.log_exp] at h1
  have hloglog : (1 / 25 : ℝ) < Real.log (Real.log 3) := by
    have h1 := Real.log_lt_log (Real.exp_pos (1 / 25)) (lt_trans h25 hlog3)
    rwa [Real.log_exp] at h1
  exact hloglog

private lemma pair_sum_eq_two_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℝ)
    (hsym : ∀ u v, f u v = f v u) :
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u v else 0) =
      2 * ∑ e ∈ edgesIn G Finset.univ, f e.1 e.2 := by
  have hprod : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u v else 0) =
      ∑ e : Fin n × Fin n, if G.Adj e.1 e.2 then f e.1 e.2 else 0 := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let E_lt : Finset (Fin n × Fin n) := edgesIn G Finset.univ
  let E_gt : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => G.Adj e.1 e.2 ∧ e.2.val < e.1.val)
  have hdisj : Disjoint E_lt E_gt := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hlt := (mem_edgesIn.mp h1).2.2.2
    have hgt := (mem_filter.mp h2).2.2
    omega
  have hunion : (Finset.univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)) = E_lt ∪ E_gt := by
    ext e
    simp only [E_lt, E_gt, edgesIn, mem_union, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · intro hadj
      have hne : e.1.val ≠ e.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨hadj, hgt⟩
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
  have hswap : ∑ e ∈ E_gt, f e.1 e.2 = ∑ e ∈ E_lt, f e.1 e.2 := by
    refine Finset.sum_nbij (fun e => (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he
      have h := (mem_filter.mp he).2
      exact mem_edgesIn.mpr ⟨mem_univ _, mem_univ _, h.1.symm, h.2⟩
    · intro e1 _ e2 _ heq
      have h1 : e1.2 = e2.2 := congrArg Prod.fst heq
      have h2 : e1.1 = e2.1 := congrArg Prod.snd heq
      exact Prod.ext h2 h1
    · intro e he
      have h := mem_edgesIn.mp he
      refine ⟨(e.2, e.1), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_coe, E_gt, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨h.2.2.1.symm, h.2.2.2⟩
    · intro e _; exact hsym e.1 e.2
  rw [← Finset.sum_filter, hunion, Finset.sum_union hdisj, hswap]
  ring

private lemma treeDist_eq_distIn_univ {n : ℕ} (T : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (u v : Fin n) :
    treeDist T w u v = distIn T Finset.univ (fun a b => w s(a, b)) u v := by
  unfold treeDist distIn
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ _ => mem_univ _, dwalkLen_eq_walkLength w p⟩
  · rintro ⟨p, _, rfl⟩
    exact ⟨p, (dwalkLen_eq_walkLength w p).symm⟩

private theorem upper_bound : Boundless.Problems.Curated.LowStretchSpanningTree.Upper := by
  refine ⟨41615360, by norm_num, ?_⟩
  intro n hn G hconn w hw
  let w_orig : Fin n → Fin n → ℝ := fun a b => w s(a, b)
  have hw_pos : ∀ a b, G.Adj a b → 0 < w_orig a b := fun a b _ => hw s(a, b)
  have hw_sym : ∀ a b, w_orig a b = w_orig b a := fun a b => by
    simp only [w_orig, Sym2.eq_swap]
  have hG_conn : ConnIn G Finset.univ := fun u _ v _ => by
    rcases hconn u v with ⟨p⟩
    exact ⟨p, fun _ _ => mem_univ _⟩
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  have hm_pos : 1 ≤ (edgesIn G Finset.univ).card :=
    card_edgesIn_pos_of_ne G Finset.univ hG_conn (mem_univ x0) (mem_univ x1) (by
      intro h; have := congrArg Fin.val h; simp [x0, x1] at this)
  let m : ℕ := (edgesIn G Finset.univ).card
  let u : ℝ := Real.log (max 16 (2 * (m : ℝ)))
  let L : ℕ := binLog (Nat.ceil u) + 1
  have hm_le_n2 : m ≤ n * n := by
    have hsub : edgesIn G Finset.univ ⊆ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ :=
      Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    simpa [m] using hcard
  have hu_gt : 2 < u := by
    have hle : Real.log 16 ≤ u := Real.log_le_log (by norm_num) (le_max_left _ _)
    linarith [two_lt_log_sixteen]
  have hu_ge_G : Real.log (2 * (m : ℝ)) ≤ u :=
    Real.log_le_log (by positivity) (le_max_right _ _)
  have hL_pos : 1 ≤ L := by omega
  have hu_lt_pow : u < (2 : ℝ) ^ L := by
    have h1 : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
    have h2 : Nat.ceil u < 2 ^ L := lt_two_pow_binLog_succ (Nat.ceil u)
    have h3 : (Nat.ceil u : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast h2
    linarith
  have hceil_pos : 1 ≤ Nat.ceil u := by
    have : (0 : ℝ) < u := by linarith
    exact Nat.ceil_pos.mpr this
  have hpow_le : (2 : ℝ) ^ (L - 1) ≤ u + 1 := by
    have h1 : 2 ^ binLog (Nat.ceil u) ≤ Nat.ceil u := two_pow_binLog_le (Nat.ceil u) hceil_pos
    have h2 : (2 : ℝ) ^ (L - 1) ≤ (Nat.ceil u : ℝ) := by
      have : L - 1 = binLog (Nat.ceil u) := by omega
      rw [this]; exact_mod_cast h1
    have h3 : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hP0_short : dwalkLen w_orig (.nil : G.Walk x0 x0) = distIn G Finset.univ w_orig x0 x0 := by
    rw [distIn_self G Finset.univ w_orig (fun a b hab => le_of_lt (hw_pos a b hab)) (mem_univ x0)]
    rfl
  rcases exists_good_tree G w_orig hw_pos hw_sym hL_pos hu_gt hu_lt_pow hpow_le hu_ge_G
      Finset.univ.card Finset.univ rfl hG_conn x0 (mem_univ x0) x0 (mem_univ x0)
      w_orig hw_sym (fun a b hab => ⟨by linarith [hw_pos a b hab], le_rfl⟩)
      .nil (fun _ _ => mem_univ _) hP0_short (fun _ _ _ _ _ hlt => absurd hlt (lt_irrefl _))
    with ⟨T, hT_le, _, hT_conn, hT_acyc, _, _, hT_str⟩
  have : Nonempty (Fin n) := ⟨x0⟩
  refine ⟨T, hT_le, ⟨?_, hT_acyc⟩, ?_⟩
  · refine ⟨fun a b => ?_⟩
    rcases hT_conn a (mem_univ a) b (mem_univ b) with ⟨p, _⟩
    exact ⟨p⟩
  · have hwT_nn : ∀ a b, T.Adj a b → 0 ≤ w_orig a b :=
      fun a b hab => le_of_lt (hw_pos a b (hT_le hab))
    have hnum : numPairs G = 2 * (m : ℝ) := by
      unfold numPairs
      have h := pair_sum_eq_two_edgesIn G (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    have htot : totalStretch G T w = 2 * edgeStretch G Finset.univ T w_orig := by
      unfold totalStretch edgeStretch
      have h1 : ∀ u v : Fin n,
          treeDist T w u v / w s(u, v) = distIn T Finset.univ w_orig u v / w_orig u v := by
        intro u v; rw [treeDist_eq_distIn_univ]
      simp_rw [h1]
      exact pair_sum_eq_two_edgesIn G (fun a b => distIn T Finset.univ w_orig a b / w_orig a b)
        (fun a b => by
          rw [distIn_symm T Finset.univ w_orig hwT_nn hw_sym
            (hT_conn a (mem_univ a) b (mem_univ b)), hw_sym a b])
    -- Bound (L : ℝ) * (Real.log m + u) ≤ 635 * Real.log n * Real.log (Real.log n).
    have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_lt_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hlogn_gt1 : (1 : ℝ) < Real.log n :=
      lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hn_r)
    have hloglogn_gt : (1 / 25 : ℝ) < Real.log (Real.log n) :=
      lt_of_lt_of_le inv25_lt_log_log_three
        (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hn_r))
    have hm_r_le : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (m : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hm_le_n2
      linarith [sq (n : ℝ)]
    have h2m_le_n3 : max 16 (2 * (m : ℝ)) ≤ (n : ℝ) ^ 3 := by
      apply max_le
      · nlinarith [sq_nonneg ((n : ℝ) - 3)]
      · nlinarith [sq_nonneg (n : ℝ)]
    have hu_le : u ≤ 3 * Real.log n := by
      have h1 : u ≤ Real.log ((n : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) h2m_le_n3
      rw [Real.log_pow] at h1
      norm_num at h1
      exact h1
    have hlogm_le : Real.log m ≤ 2 * Real.log n := by
      have h1 : Real.log m ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hm_r_le
      rw [Real.log_pow] at h1
      norm_num at h1
      exact h1
    have hL_le : (L : ℝ) ≤ 127 * Real.log (Real.log n) := by
      have hpow_le_4log : (2 : ℝ) ^ (L - 1) ≤ 4 * Real.log n := by linarith
      have hlog_pow : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (4 * Real.log n) :=
        Real.log_le_log (by positivity) hpow_le_4log
      rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at hlog_pow
      have hL1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        have := Nat.sub_add_cancel hL_pos
        have hcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast this
        linarith
      rw [hL1_cast] at hlog_pow
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
        have : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
        linarith
      have hhalf : ((L : ℝ) - 1) * (1 / 2) ≤ ((L : ℝ) - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt half_lt_log_two) hL_nn
      linarith [log_four_lt_two]
    have hphi_eq : phiPot u L m = (65536 : ℝ) * (L : ℝ) * ((m : ℝ) * (Real.log m + u)) := by
      have hm0 : m ≠ 0 := by omega
      simp [phiPot, phiUnit, hm0]
    have hprod_le : (L : ℝ) * (Real.log m + u) ≤
        635 * Real.log n * Real.log (Real.log n) := by
      have h1 : Real.log m + u ≤ 5 * Real.log n := by linarith
      have h2 : (0 : ℝ) ≤ Real.log m + u := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        linarith [Real.log_nonneg hm1]
      have h3 : (0 : ℝ) ≤ (L : ℝ) := by positivity
      have h4 := mul_le_mul hL_le h1 h2 (by linarith)
      linarith
    have hm_nn : (0 : ℝ) ≤ m := by positivity
    rw [htot, hnum]
    rw [hphi_eq] at hT_str
    have hmul := mul_le_mul_of_nonneg_left hprod_le
      (by positivity : (0 : ℝ) ≤ 65536 * (2 * (m : ℝ)))
    linarith

end LowStretchPetalProof

theorem BR.solution : Boundless.Problems.Curated.LowStretchSpanningTree.Upper :=
  LowStretchPetalProof.upper_bound

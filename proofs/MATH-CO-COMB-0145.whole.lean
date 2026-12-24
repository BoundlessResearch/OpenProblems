import Boundless.Problems.Curated.MathCoComb0147DoAllBetweennessUniformGraphsWithB
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# MATH-CO-COMB-0145: betweenness-uniform graphs with betweenness below one

We prove `Boundless.Problems.Curated.BetweennessUniformGraphs.Goal`: a connected
betweenness-uniform graph whose common betweenness centrality is less than `1` has
betweenness `l / (l + 1)` for some natural number `l`.

## Proof outline

Let `G` have `n` vertices and common betweenness `a < 1`, and let `H` be its complement.

1. **Diameter at most two.** Summing over vertices, `n * a = sum_{x < y} (dist x y - 1)`, which is
   at least the number of edges of `H`. If some distance is at least `3`, the closed
   neighbourhoods of the two vertices in `H` cover everything, so `H` has at least `n - 1` edges
   and the sum is at least `n`. Hence all distances are at most `2`, and `H` has fewer than `n`
   edges.
2. **Reformulation.** For an edge `e` of `H` let `c e` be the size of its closed neighbourhood in
   `H`. Uniformity says that `D u = sum 1 / (n - c e)`, over the edges `e` of `H` meeting the
   closed neighbourhood of `u`, does not depend on `u` (`hD`).
3. **Stars.** If `u` is a leaf of `H` attached to `v`, comparing `D u` with `D v` shows that all
   neighbours of `v` are leaves (`star_of_leaf`). All these stars have the same number `l` of
   leaves (`center_degree_eq`), because `D = l / (n - l - 1)`.
4. **Nothing else.** Let `K` be the set of vertices outside the stars, with `k` vertices, `m`
   edges, and minimum degree at least two; let `p` be the number of vertices in stars and
   `s = l + 1`. If `K` is nonempty we show `p <= (m - k) * s`, which forces `H` to have at least
   `n` edges, a contradiction. With `t u` the number of edges meeting the closed neighbourhood of
   `u`, the condition `D u = D` reads `t u - l = sum (s - c e) / (n - c e)`. Moreover
   `c e <= t v` for `v` in `e` (`cl_le_card_TE`).
   * If `c e <= s` on all edges in `K`, then `t u >= s` on `K`; summing over `K` and using the
     Cauchy-Schwarz inequality gives the claim (`caseA`).
   * Otherwise an edge with `c e > s` has an endpoint for which the identity bounds `n` from
     above, while its two degrees bound `m - k` from below (`caseB`).

So `H` is a disjoint union of stars with `l` leaves, or has no edges, and `a = l / (l + 1)`.
-/

namespace BUGStars

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (H : SimpleGraph V)

/-- The edge `e` meets the closed neighbourhood of `u`. -/
def Tch (e : Sym2 V) (u : V) : Prop := ∃ v ∈ e, v = u ∨ H.Adj u v

/-- Edges inside `S`. -/
noncomputable def ES (S : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

/-- Edges touching the closed neighbourhood of `u`. -/
noncomputable def TE (u : V) : Finset (Sym2 V) := H.edgeFinset.filter (fun e => Tch H e u)

/-- Size of the closed neighbourhood of an edge. -/
noncomputable def cl (e : Sym2 V) : ℕ := (univ.filter (fun u => Tch H e u)).card

variable {H}

/-- `S` is a union of connected components of `H`. -/
def Closed (H : SimpleGraph V) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S

lemma tch_mem_of_closed {S : Finset V} (hS : Closed H S) {e : Sym2 V} (he : e ∈ H.edgeFinset)
    {u : V} (ht : Tch H e u) (hu : u ∈ S) : ∀ v ∈ e, v ∈ S := by
  obtain ⟨v, hv, h⟩ := ht
  have hvS : v ∈ S := by
    rcases h with rfl | h
    · exact hu
    · exact hS _ hu _ h
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have hvw : H.Adj v w := by simpa using he
  intro x hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact hvS
  · exact hS _ hvS _ hvw

lemma mem_of_tch {S : Finset V} (hS : Closed H S) {e : Sym2 V}
    {u : V} (ht : Tch H e u) (hall : ∀ v ∈ e, v ∈ S) : u ∈ S := by
  obtain ⟨v, hv, h⟩ := ht
  rcases h with rfl | h
  · exact hall _ hv
  · exact hS _ (hall _ hv) _ h.symm

lemma double_count {S : Finset V} (hS : Closed H S) (f : Sym2 V → ℝ) :
    ∑ u ∈ S, ∑ e ∈ TE H u, f e = ∑ e ∈ ES H S, (cl H e : ℝ) * f e := by
  have : ∑ u ∈ S, ∑ e ∈ TE H u, f e
      = ∑ e ∈ ES H S, ∑ u ∈ univ.filter (fun u => Tch H e u), f e := by
    apply Finset.sum_comm'
    intro u e
    simp only [TE, ES, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hu, he, ht⟩
      exact ⟨ht, he, tch_mem_of_closed hS he ht hu⟩
    · rintro ⟨ht, he, hall⟩
      exact ⟨mem_of_tch hS ht hall, he, ht⟩
  rw [this]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, cl]

lemma card_mem_edge {e : Sym2 V} (he : e ∈ H.edgeFinset) :
    (univ.filter (fun u => u ∈ e)).card = 2 := by
  induction e with
  | _ a b =>
    have hab : H.Adj a b := by simpa using he
    have : univ.filter (fun u => u ∈ s(a, b)) = {a, b} := by
      ext x; simp
    rw [this, Finset.card_pair hab.ne]

lemma degree_eq (v : V) : H.degree v = (H.edgeFinset.filter (fun e => v ∈ e)).card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]

lemma sum_degree_closed {S : Finset V} (hS : Closed H S) :
    ∑ u ∈ S, H.degree u = 2 * (ES H S).card := by
  have : ∑ u ∈ S, ∑ e ∈ H.edgeFinset.filter (fun e => u ∈ e), 1
      = ∑ e ∈ ES H S, ∑ u ∈ univ.filter (fun u => u ∈ e), 1 := by
    apply Finset.sum_comm'
    intro u e
    simp only [ES, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hu, he, ht⟩
      exact ⟨ht, he, tch_mem_of_closed hS he ⟨u, ht, Or.inl rfl⟩ hu⟩
    · rintro ⟨ht, he, hall⟩
      exact ⟨hall _ ht, he, ht⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  have h2 : ∑ e ∈ ES H S, (univ.filter (fun u => u ∈ e)).card = ∑ e ∈ ES H S, 2 :=
    Finset.sum_congr rfl (fun e he => card_mem_edge (mem_filter.1 he).1)
  rw [Finset.sum_congr rfl (fun u _ => degree_eq u), this, h2]
  simp [mul_comm]

/-- An endpoint of an edge in the minimum degree two part touches at least `cl e` edges. -/
lemma cl_le_card_TE {v : V} {e : Sym2 V} (he : e ∈ H.edgeFinset) (hve : v ∈ e)
    (hdeg : ∀ w, (w = v ∨ H.Adj v w) → 2 ≤ H.degree w) : cl H e ≤ (TE H v).card := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
  have hvw : H.Adj v w := by simpa using he
  set A := H.neighborFinset v with hA
  set B := H.neighborFinset w with hB
  have hcl : cl H s(v, w) = (A ∪ B).card := by
    unfold cl; congr 1; ext x
    simp only [Tch, mem_filter, mem_univ, true_and, Sym2.mem_iff, exists_eq_or_imp,
      exists_eq_left, hA, hB, mem_union, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((rfl | h) | (rfl | h))
      · exact Or.inr hvw.symm
      · exact Or.inl h.symm
      · exact Or.inl hvw
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr (Or.inr h.symm)
  set Iv := H.edgeFinset.filter (fun e => v ∈ e) with hIv
  set Iw := H.edgeFinset.filter (fun e => w ∈ e) with hIw
  have hdv : A.card = Iv.card := by rw [hA, SimpleGraph.card_neighborFinset_eq_degree, degree_eq]
  have hdw : B.card = Iw.card := by rw [hB, SimpleGraph.card_neighborFinset_eq_degree, degree_eq]
  have hint : Iv ∩ Iw = {s(v, w)} := by
    ext e
    simp only [hIv, hIw, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact ((Sym2.mem_and_mem_iff hvw.ne).1 ⟨h1, h2⟩)
    · rintro rfl
      exact ⟨⟨he, by simp⟩, ⟨he, by simp⟩⟩
  have hUI : (Iv ∪ Iw).card + 1 = Iv.card + Iw.card := by
    have := Finset.card_union_add_card_inter Iv Iw
    rw [hint, card_singleton] at this; exact this
  have hAB := Finset.card_union_add_card_inter A B
  have hsub : Iv ∪ Iw ⊆ TE H v := by
    intro e h
    simp only [hIv, hIw, mem_union, mem_filter] at h
    simp only [TE, mem_filter]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, v, h2, Or.inl rfl⟩
    · exact ⟨h1, w, h2, Or.inr hvw⟩
  by_cases hc : (A ∩ B).Nonempty
  · have h1 := Finset.card_pos.2 hc
    have h2 := Finset.card_le_card hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    have h2v : 2 ≤ A.card := by
      rw [hA, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v (Or.inl rfl)
    obtain ⟨v', hv'A, hv'w⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) w
    have hvv' : H.Adj v v' := by simpa [hA] using hv'A
    have h2v' : 2 ≤ (H.neighborFinset v').card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v' (Or.inr hvv')
    obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_ne (by omega : 1 < (H.neighborFinset v').card) v
    have hv'x : H.Adj v' x := by simpa using hx
    have hxw : x ≠ w := by
      rintro rfl
      have : v' ∈ A ∩ B := by
        simp [hA, hB, hvv', hv'x.symm]
      rw [hc] at this; simp at this
    have hnot : s(v', x) ∉ Iv ∪ Iw := by
      simp only [hIv, hIw, mem_union, mem_filter, Sym2.mem_iff, not_or, not_and]
      exact ⟨fun _ => ⟨hvv'.ne, hxv.symm⟩, fun _ => ⟨hv'w.symm, hxw.symm⟩⟩
    have hins : insert s(v', x) (Iv ∪ Iw) ⊆ TE H v := by
      intro e h
      rcases Finset.mem_insert.1 h with rfl | h
      · simp only [TE, mem_filter]
        exact ⟨by simpa using hv'x, v', by simp, Or.inr hvv'⟩
      · exact hsub h
    have h2 := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnot] at h2
    rw [hc, card_empty] at hAB
    omega

lemma caseA {p s k m S1 S2 : ℝ} (hk : 0 < k) (hs : 1 ≤ s) (hkm : k ≤ m)
    (hsm : s ≤ m) (h1 : k * s ≤ S1) (h2 : S1 ^ 2 ≤ m * S2)
    (h3 : p * (S1 - k * s + k) ≤ s * S1 - S2) : p ≤ (m - k) * s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ S1 = k * s + r := ⟨S1 - k * s, by linarith, by ring⟩
  have hm : 0 < m := by linarith
  have hq : 0 ≤ (m - k) * s := mul_nonneg (by linarith) (by linarith)
  set q := (m - k) * s with hqd
  have h4 : q * (r + k) < s * (k * s + r) - S2 := by
    have : q * (r + k) < p * (r + k) := mul_lt_mul_of_pos_right hcon (by linarith)
    have e : k * s + r - k * s + k = r + k := by ring
    rw [e] at h3; linarith
  have h5 : m * (q * (r + k)) < m * (s * (k * s + r) - S2) := mul_lt_mul_of_pos_left h4 hm
  have h6 : m * (s * (k * s + r) - S2) ≤ (k * s + r) * (q - r) := by
    have : (k * s + r) * (q - r) = m * s * (k * s + r) - (k * s + r) ^ 2 := by rw [hqd]; ring
    rw [this]; nlinarith
  have h7 : (k * s + r) * (q - r) ≤ (k * s + r) * q := by
    apply mul_le_mul_of_nonneg_left (by linarith); positivity
  have h8 : (k * s + r) ≤ m * (r + k) := by nlinarith
  have h9 : (k * s + r) * q ≤ m * (r + k) * q := mul_le_mul_of_nonneg_right h8 hq
  nlinarith

lemma caseB {p s k m T : ℝ} (hs : 2 ≤ s) (hp : 0 < p) (hT : s + 1 ≤ T) (hk : s + 1 ≤ k)
    (h1 : (T - s + 1) * (p + k - 3) ≤ (T - 1) * (s - 3)) (h2 : s - 3 ≤ 2 * (m - k)) :
    p ≤ (m - k) * s := by
  have ht : 0 < T - s + 1 := by linarith
  have hs3 : 3 < s := by
    by_contra hcon
    push Not at hcon
    have : 0 < (T - s + 1) * (p + k - 3) := mul_pos ht (by linarith)
    have : (T - 1) * (s - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have h3 : 2 * (T - 1) ≤ s * (T - s + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 hs)]
  have h4 : 2 * (T - 1) * (s - 3) ≤ s * (T - s + 1) * (s - 3) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : (T - s + 1) * (2 * (p + k - 3)) ≤ (T - s + 1) * (s * (s - 3)) := by nlinarith
  have h6 := le_of_mul_le_mul_left h5 ht
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ s)]

section uniform

variable {D : ℝ}

lemma w_pos (hc : ∀ e ∈ H.edgeFinset, cl H e < Fintype.card V) {e : Sym2 V}
    (he : e ∈ H.edgeFinset) : (0 : ℝ) < 1 / ((Fintype.card V : ℝ) - cl H e) := by
  have : (cl H e : ℝ) < Fintype.card V := by exact_mod_cast hc e he
  exact one_div_pos.2 (by linarith)

lemma leaf_nbr {u v x : V} (hu : H.degree u = 1) (huv : H.Adj u v) (hx : H.Adj u x) : x = v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hu
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hu
  have h1 : v ∈ H.neighborFinset u := by simpa using huv
  have h2 : x ∈ H.neighborFinset u := by simpa using hx
  rw [hy, mem_singleton] at h1 h2
  rw [h1, h2]

lemma TE_leaf {u v : V} (huv : H.Adj v u) (hu : H.degree u = 1) :
    TE H u = H.edgeFinset.filter (fun e => v ∈ e) := by
  ext e
  simp only [TE, mem_filter, and_congr_right_iff]
  intro he
  constructor
  · rintro ⟨x, hx, rfl | h⟩
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
      have hxy : H.Adj x y := by simpa using he
      rw [leaf_nbr hu huv.symm hxy]; simp
    · rw [← leaf_nbr hu huv.symm h]; exact hx
  · intro hv
    exact ⟨v, hv, Or.inr huv.symm⟩

variable (hc : ∀ e ∈ H.edgeFinset, cl H e < Fintype.card V)
  (hD : ∀ u, ∑ e ∈ TE H u, 1 / ((Fintype.card V : ℝ) - cl H e) = D)

include hc hD

/-- All neighbours of a vertex with a leaf neighbour are leaves. -/
lemma star_of_leaf {u v : V} (huv : H.Adj v u) (hu : H.degree u = 1) {w : V} (hw : H.Adj v w) :
    H.degree w = 1 := by
  have hTu := TE_leaf huv hu
  have hsub : TE H u ⊆ TE H v := by
    rw [hTu]; intro e he
    simp only [TE, mem_filter] at he ⊢
    exact ⟨he.1, v, he.2, Or.inl rfl⟩
  have hpos : 0 < H.degree w := (H.degree_pos_iff_exists_adj w).2 ⟨v, hw.symm⟩
  by_contra hne
  have h2 : 1 < (H.neighborFinset w).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_ne h2 v
  have hwx : H.Adj w x := by simpa using hx
  have hmem : s(w, x) ∈ TE H v := by
    simp only [TE, mem_filter]
    exact ⟨by simpa using hwx, w, by simp, Or.inr hw⟩
  have hnot : s(w, x) ∉ TE H u := by
    rw [hTu]
    simp only [mem_filter, Sym2.mem_iff, not_and, not_or]
    exact fun _ => ⟨hw.ne, hxv.symm⟩
  have := Finset.sum_lt_sum_of_subset hsub hmem hnot
    (w_pos hc (mem_filter.1 hmem).1) (fun e he _ => (w_pos hc (mem_filter.1 he).1).le)
  rw [hD u, hD v] at this
  exact lt_irrefl _ this

lemma center_cl {u v : V} (huv : H.Adj v u) (hu : H.degree u = 1) {e : Sym2 V}
    (he : e ∈ H.edgeFinset) (hv : v ∈ e) : cl H e = H.degree v + 1 := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have hvw : H.Adj v w := by simpa using he
  have hw := star_of_leaf hc hD huv hu hvw
  have : univ.filter (fun x => Tch H s(v, w) x) = insert v (H.neighborFinset v) := by
    ext x
    simp only [Tch, mem_filter, mem_univ, true_and, Sym2.mem_iff, exists_eq_or_imp,
      exists_eq_left, mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ((rfl | h) | (rfl | h))
      · exact Or.inl rfl
      · exact Or.inr h.symm
      · exact Or.inr hvw
      · exact Or.inl (leaf_nbr hw hvw.symm h.symm)
    · rintro (rfl | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h.symm)
  rw [cl, this, Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]

lemma center_D {u v : V} (huv : H.Adj v u) (hu : H.degree u = 1) :
    D = (H.degree v : ℝ) / ((Fintype.card V : ℝ) - ((H.degree v : ℝ) + 1)) := by
  rw [← hD u, TE_leaf huv hu]
  have : ∀ e ∈ H.edgeFinset.filter (fun e => v ∈ e),
      1 / ((Fintype.card V : ℝ) - cl H e)
        = 1 / ((Fintype.card V : ℝ) - ((H.degree v : ℝ) + 1)) := by
    intro e he
    rw [mem_filter] at he
    rw [center_cl hc hD huv hu he.1 he.2]; push_cast; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← degree_eq, nsmul_eq_mul]
  ring

lemma center_lt {u v : V} (huv : H.Adj v u) (hu : H.degree u = 1) :
    H.degree v + 1 < Fintype.card V := by
  have he : s(v, u) ∈ H.edgeFinset := by simpa using huv
  rw [← center_cl hc hD huv hu he (by simp)]
  exact hc _ he

lemma center_degree_eq {u v u' v' : V} (huv : H.Adj v u) (hu : H.degree u = 1)
    (huv' : H.Adj v' u') (hu' : H.degree u' = 1) : H.degree v = H.degree v' := by
  have h1 := center_D hc hD huv hu
  have h2 := center_D hc hD huv' hu'
  have l1 : (H.degree v : ℝ) + 1 < Fintype.card V := by exact_mod_cast center_lt hc hD huv hu
  have l2 : (H.degree v' : ℝ) + 1 < Fintype.card V := by exact_mod_cast center_lt hc hD huv' hu'
  rw [h1, div_eq_div_iff (by linarith) (by linarith)] at h2
  have l3 : (0 : ℝ) ≤ H.degree v := by positivity
  have h3 : ((H.degree v : ℝ) - H.degree v') * ((Fintype.card V : ℝ) - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact_mod_cast sub_eq_zero.1 h
  · linarith

/-- The combinatorial core: a graph `H` with fewer edges than vertices satisfying the uniformity
condition `hD` has exactly `l / (l + 1)` edges per vertex, for some `l`. -/
theorem core (hlt : H.edgeFinset.card < Fintype.card V) :
    ∃ l : ℕ, (H.edgeFinset.card : ℝ) * ((l : ℝ) + 1) = (l : ℝ) * Fintype.card V := by
  by_cases hiso : ∃ v, H.degree v = 0
  · obtain ⟨v, hv⟩ := hiso
    have hno : ∀ x, ¬ H.Adj v x := by
      intro x hx
      have := (H.degree_pos_iff_exists_adj v).2 ⟨x, hx⟩
      omega
    have hTE : TE H v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [TE, mem_filter] at he
      obtain ⟨he, x, hx, rfl | h⟩ := he
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
        exact hno y (by simpa using he)
      · exact hno _ h
    have hD0 : D = 0 := by rw [← hD v, hTE]; simp
    have hE : H.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e with
      | _ a b =>
        have hmem : s(a, b) ∈ TE H a := by
          simp only [TE, mem_filter]; exact ⟨he, a, by simp, Or.inl rfl⟩
        have : (0 : ℝ) < ∑ e ∈ TE H a, 1 / ((Fintype.card V : ℝ) - cl H e) :=
          Finset.sum_pos (fun e he => w_pos hc (mem_filter.1 he).1) ⟨_, hmem⟩
        rw [hD a, hD0] at this
        exact lt_irrefl _ this
    exact ⟨0, by rw [hE]; simp⟩
  push Not at hiso
  -- a leaf exists
  have hleaf : ∃ u, H.degree u = 1 := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ v ∈ (univ : Finset V), 2 ≤ H.degree v := fun v _ => by
      have := hiso v; have := hcon v; omega
    have h3 := Finset.sum_le_sum h2
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at h3
    simp at h3
    omega
  obtain ⟨u0, hu0⟩ := hleaf
  obtain ⟨v0, huv0⟩ := (H.degree_pos_iff_exists_adj u0).1 (by omega)
  have huv0' : H.Adj v0 u0 := huv0.symm
  set l := H.degree v0 with hl
  have hDl := center_D hc hD huv0' hu0
  have hln : ((l : ℝ) + 1) < Fintype.card V := by exact_mod_cast center_lt hc hD huv0' hu0
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : ℝ := (l : ℝ) + 1 with hs
  rw [← hl] at hDl
  have hl1 : 1 ≤ l := (H.degree_pos_iff_exists_adj v0).2 ⟨u0, huv0'⟩
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    rw [hs]; linarith
  -- the star part and the rest
  let P : Finset V := univ.filter (fun v => ∃ w, (w = v ∨ H.Adj v w) ∧ H.degree w = 1)
  let K : Finset V := univ.filter (fun v => ¬ ∃ w, (w = v ∨ H.Adj v w) ∧ H.degree w = 1)
  have hKc : Closed H K := by
    intro v hv v' hvv'
    simp only [K, mem_filter, mem_univ, true_and] at hv ⊢
    rintro ⟨w, rfl | hw, hw1⟩
    · exact hv ⟨w, Or.inr hvv', hw1⟩
    · exact hv ⟨v, Or.inl rfl, star_of_leaf hc hD hw hw1 hvv'.symm⟩
  have hPK : ∀ v, v ∈ P ↔ v ∉ K := by intro v; simp only [P, K, mem_filter, mem_univ, true_and, not_not]
  have hPc : Closed H P := by
    intro v hv v' hvv'
    rw [hPK] at hv ⊢
    exact fun h => hv (hKc _ h _ hvv'.symm)
  have hcard : (P.card : ℝ) + K.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun v => ∃ w, (w = v ∨ H.Adj v w) ∧ H.degree w = 1)
    rw [hn, ← Finset.card_univ, ← this]; push_cast; rfl
  have hEsplit : H.edgeFinset.card = (ES H P).card + (ES H K).card := by
    have hd : ES H K = H.edgeFinset.filter (fun e => ¬ ∀ v ∈ e, v ∈ P) := by
      unfold ES
      apply Finset.filter_congr
      intro e he
      induction e with
      | _ a b =>
        have hab : H.Adj a b := by simpa using he
        constructor
        · intro h h'
          exact (hPK a).1 (h' a (by simp)) (h a (by simp))
        · intro h
          have : a ∈ K := by
            by_contra haK
            apply h
            intro x hx
            have haP := (hPK a).2 haK
            rcases Sym2.mem_iff.1 hx with rfl | rfl
            · exact haP
            · exact hPc _ haP _ hab
          intro x hx
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact this
          · exact hKc _ this _ hab
    rw [hd, ES, Finset.card_filter_add_card_filter_not]
  have hPcl : ∀ e ∈ ES H P, (cl H e : ℝ) = s := by
    intro e he
    simp only [ES, mem_filter] at he
    obtain ⟨he, hall⟩ := he
    induction e with
    | _ a b =>
      have hab : H.Adj a b := by simpa using he
      have haP : a ∈ P := hall a (by simp)
      simp only [P, mem_filter, mem_univ, true_and] at haP
      obtain ⟨w, rfl | hw, hw1⟩ := haP
      · rw [center_cl hc hD hab.symm hw1 he (by simp),
          center_degree_eq hc hD hab.symm hw1 huv0' hu0]
        push_cast; rfl
      · rw [center_cl hc hD hw hw1 he (by simp),
          center_degree_eq hc hD hw hw1 huv0' hu0]
        push_cast; rfl
  have hEP : (P.card : ℝ) * l = (ES H P).card * s := by
    have h1 := double_count hPc (fun e => 1 / (n - cl H e))
    rw [Finset.sum_congr rfl (fun u _ => hD u), Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl (fun e he => by rw [hPcl e he]), Finset.sum_const, nsmul_eq_mul,
      hDl] at h1
    have h2 : n - s ≠ 0 := by linarith
    field_simp at h1
    linarith
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨l, ?_⟩
    have h1 : (ES H K).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [ES, mem_filter] at he
      induction e with
      | _ a b => simpa [hK0] using he.2 a (by simp)
    rw [hK0] at hcard
    rw [hEsplit, h1]
    simp only [card_empty, Nat.cast_zero, add_zero] at hcard ⊢
    rw [← hcard, ← hEP]; ring
  exfalso
  set p : ℝ := (P.card : ℝ) with hp
  set k : ℝ := (K.card : ℝ) with hk
  set m : ℝ := ((ES H K).card : ℝ) with hm
  have hp0 : 0 < p := by
    rw [hp]
    exact_mod_cast Finset.card_pos.2 ⟨u0, by
      simp only [P, mem_filter, mem_univ, true_and]; exact ⟨u0, Or.inl rfl, hu0⟩⟩
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast Finset.card_pos.2 hKne
  have hlt' : ((ES H P).card : ℝ) + m < p + k := by
    rw [hcard, hn, hm]; exact_mod_cast hEsplit ▸ hlt
  suffices hgoal : p ≤ (m - k) * s by
    have h1 : ((ES H P).card : ℝ) * s = p * s - p := by rw [← hEP, hs]; ring
    have h2 : (((ES H P).card : ℝ) + m) * s < (p + k) * s :=
      mul_lt_mul_of_pos_right hlt' (by linarith)
    nlinarith
  have hK2 : ∀ v ∈ K, 2 ≤ H.degree v := by
    intro v hv
    simp only [K, mem_filter, mem_univ, true_and] at hv
    push Not at hv
    have := hiso v; have := hv v (Or.inl rfl); omega
  have hsumdeg : ∑ v ∈ K, ((H.degree v : ℝ) - 2) = 2 * (m - k) := by
    have := sum_degree_closed hKc
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm, hk]
    have h : (∑ v ∈ K, (H.degree v : ℝ)) = 2 * ((ES H K).card : ℝ) := by exact_mod_cast this
    rw [h]; ring
  have hkm : k ≤ m := by
    have : 0 ≤ ∑ v ∈ K, ((H.degree v : ℝ) - 2) := Finset.sum_nonneg (fun v hv => by
      have : (2 : ℝ) ≤ H.degree v := by exact_mod_cast hK2 v hv
      linarith)
    linarith
  have htge : ∀ e ∈ H.edgeFinset, ∀ v ∈ e, v ∈ K → cl H e ≤ (TE H v).card := by
    intro e he v hve hv
    refine cl_le_card_TE he hve ?_
    rintro w (rfl | hw)
    · exact hK2 _ hv
    · exact hK2 _ (hKc _ hv _ hw)
  have hTEK : ∀ u ∈ K, ∀ e ∈ TE H u, e ∈ ES H K := by
    intro u hu e he
    simp only [TE, ES, mem_filter] at he ⊢
    exact ⟨he.1, tch_mem_of_closed hKc he.1 he.2 hu⟩
  have hclk : ∀ e ∈ ES H K, (cl H e : ℝ) ≤ k := by
    intro e he
    rw [hk, cl]
    norm_cast
    apply Finset.card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact mem_of_tch hKc hu (mem_filter.1 he).2
  have heq : ∀ u, ((TE H u).card : ℝ) - l
      = ∑ e ∈ TE H u, (s - cl H e) / (n - cl H e) := by
    intro u
    have h1 : ∀ e ∈ TE H u, (s - cl H e) / (n - cl H e)
        = 1 - (n - s) * (1 / (n - cl H e)) := by
      intro e he
      have : (cl H e : ℝ) < n := by rw [hn]; exact_mod_cast hc e (mem_filter.1 he).1
      have : n - cl H e ≠ 0 := by linarith
      field_simp
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hD u, hDl]
    have : n - s ≠ 0 := by linarith
    field_simp
    simp
  by_cases hbig : ∀ e ∈ ES H K, cl H e ≤ l + 1
  · -- Case A
    have hbig' : ∀ e ∈ ES H K, (cl H e : ℝ) ≤ s := by
      intro e he; rw [hs]; exact_mod_cast hbig e he
    have hts : ∀ u ∈ K, l + 1 ≤ (TE H u).card := by
      intro u hu
      have hnn : ∀ e ∈ TE H u, 0 ≤ (s - cl H e) / (n - cl H e) := by
        intro e he
        have h1 := hbig' e (hTEK u hu e he)
        exact div_nonneg (by linarith) (by linarith)
      have hge : (l : ℝ) ≤ (TE H u).card := by
        have := Finset.sum_nonneg hnn
        rw [← heq u] at this; linarith
      have hge' : l ≤ (TE H u).card := by exact_mod_cast hge
      rcases Nat.lt_or_ge l (TE H u).card with h | h
      · exact h
      · exfalso
        have hEq : ((TE H u).card : ℝ) - l = 0 := by
          have : (TE H u).card = l := le_antisymm h hge'
          rw [this]; ring
        rw [heq u, Finset.sum_eq_zero_iff_of_nonneg hnn] at hEq
        have hdu := hK2 u hu
        obtain ⟨x, hx⟩ := (H.degree_pos_iff_exists_adj u).1 (by omega)
        have hux : s(u, x) ∈ H.edgeFinset := by simpa using hx
        have hmem : s(u, x) ∈ TE H u := by
          simp only [TE, mem_filter]; exact ⟨hux, u, by simp, Or.inl rfl⟩
        have h0 := hEq _ hmem
        have h1 := hbig' _ (hTEK u hu _ hmem)
        have h2 : (cl H s(u, x) : ℝ) = s := by
          rcases div_eq_zero_iff.1 h0 with h' | h' <;> linarith
        have h3 : (cl H s(u, x) : ℝ) ≤ (TE H u).card := by
          exact_mod_cast htge _ hux u (by simp) hu
        have h4 : ((TE H u).card : ℝ) ≤ l := by exact_mod_cast h
        linarith
    set S1 : ℝ := ∑ e ∈ ES H K, (cl H e : ℝ) with hS1
    set S2 : ℝ := ∑ e ∈ ES H K, (cl H e : ℝ) ^ 2 with hS2
    have hS1t : ∑ u ∈ K, ((TE H u).card : ℝ) = S1 := by
      have := double_count hKc (fun _ => (1 : ℝ))
      simpa using this
    have hsm : s ≤ m := by
      obtain ⟨u, hu⟩ := hKne
      have h1 := hts u hu
      have h2 := Finset.card_le_card (hTEK u hu)
      rw [hs, hm]; exact_mod_cast h1.trans h2
    refine caseA (S1 := S1) (S2 := S2) hk0 (by linarith) hkm hsm ?_ ?_ ?_
    · rw [← hS1t, hk, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro u hu
      rw [hs]; exact_mod_cast hts u hu
    · rw [hS1, hS2, hm]
      exact sq_sum_le_card_mul_sum_sq
    · have h1 : ∑ u ∈ K, (((TE H u).card : ℝ) - l)
          ≤ ∑ u ∈ K, ∑ e ∈ TE H u, (s - cl H e) / p := by
        apply Finset.sum_le_sum
        intro u hu
        rw [heq u]
        apply Finset.sum_le_sum
        intro e he
        have h2 := hbig' e (hTEK u hu e he)
        have h3 := hclk e (hTEK u hu e he)
        exact div_le_div_of_nonneg_left (by linarith) hp0 (by linarith)
      rw [double_count hKc, Finset.sum_sub_distrib, hS1t, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ e ∈ ES H K, (cl H e : ℝ) * ((s - cl H e) / p) = (s * S1 - S2) / p := by
        rw [hS1, hS2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e _; ring
      rw [h2, le_div_iff₀ hp0] at h1
      have : S1 - k * s + k = S1 - k * l := by rw [hs]; ring
      rw [this]; linarith
  · -- Case B
    push Not at hbig
    obtain ⟨e, heK, hebig⟩ := hbig
    have heE := (mem_filter.1 heK).1
    have hall := (mem_filter.1 heK).2
    induction e with
    | _ v w =>
      have hvw : H.Adj v w := by simpa using heE
      have hvK : v ∈ K := hall v (by simp)
      have hwK : w ∈ K := hall w (by simp)
      have hX : s + 1 ≤ cl H s(v, w) := by rw [hs]; exact_mod_cast hebig
      have hT : (cl H s(v, w) : ℝ) ≤ (TE H v).card := by
        exact_mod_cast htge _ heE v (by simp) hvK
      have hmem : s(v, w) ∈ TE H v := by
        simp only [TE, mem_filter]; exact ⟨heE, v, by simp, Or.inl rfl⟩
      have hkX := hclk _ heK
      have hc3 : ∀ e ∈ ES H K, (3 : ℝ) ≤ cl H e := by
        intro e he
        have heE := (mem_filter.1 he).1
        have hall := (mem_filter.1 he).2
        induction e with
        | _ a b =>
          have hab : H.Adj a b := by simpa using heE
          have haK := hK2 a (hall a (by simp))
          have : insert a (H.neighborFinset a) ⊆ univ.filter (fun u => Tch H s(a, b) u) := by
            intro x hx
            simp only [mem_insert, SimpleGraph.mem_neighborFinset] at hx
            simp only [mem_filter, mem_univ, true_and]
            rcases hx with rfl | hx
            · exact ⟨x, by simp, Or.inl rfl⟩
            · exact ⟨a, by simp, Or.inr hx.symm⟩
          have h1 := Finset.card_le_card this
          rw [Finset.card_insert_of_notMem (by simp),
            SimpleGraph.card_neighborFinset_eq_degree] at h1
          have : 3 ≤ cl H s(a, b) := by unfold cl; omega
          exact_mod_cast this
      refine caseB (T := (TE H v).card) hs2 hp0 (by linarith) (by linarith) ?_ ?_
      · have hn3 : 0 < n - 3 := by linarith
        have h1 : ((TE H v).card : ℝ) - l ≤ ((TE H v).card - 1) * ((s - 3) / (n - 3)) := by
          rw [heq v, ← Finset.add_sum_erase _ _ hmem]
          have h2 : (s - (cl H s(v, w) : ℝ)) / (n - cl H s(v, w)) ≤ 0 := by
            have : (cl H s(v, w) : ℝ) < n := by rw [hn]; exact_mod_cast hc _ heE
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have h3 : ∑ e ∈ (TE H v).erase s(v, w), (s - (cl H e : ℝ)) / (n - cl H e)
              ≤ ∑ e ∈ (TE H v).erase s(v, w), (s - 3) / (n - 3) := by
            apply Finset.sum_le_sum
            intro e he
            have he' := Finset.mem_of_mem_erase he
            have h4 := hc3 e (hTEK v hvK e he')
            have h5 : (cl H e : ℝ) < n := by rw [hn]; exact_mod_cast hc e (mem_filter.1 he').1
            rw [div_le_div_iff₀ (by linarith) hn3]
            nlinarith
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hmem,
            Nat.cast_sub (Finset.card_pos.2 ⟨_, hmem⟩)] at h3
          push_cast at h3
          linarith
        rw [← mul_div_assoc, le_div_iff₀ hn3] at h1
        have e1 : ((TE H v).card : ℝ) - s + 1 = (TE H v).card - l := by rw [hs]; ring
        rw [e1, hcard]; exact h1
      · rw [← hsumdeg]
        have h1 : ∑ x ∈ ({v, w} : Finset V), ((H.degree x : ℝ) - 2)
            ≤ ∑ v ∈ K, ((H.degree v : ℝ) - 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hvK
            · rw [mem_singleton.1 hx]; exact hwK
          · intro x hx _
            have : (2 : ℝ) ≤ H.degree x := by exact_mod_cast hK2 x hx
            linarith
        rw [Finset.sum_pair hvw.ne] at h1
        have h2 : cl H s(v, w) ≤ H.degree v + H.degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
          intro x hx
          simp only [mem_filter, mem_univ, true_and, Tch, Sym2.mem_iff, exists_eq_or_imp,
            exists_eq_left] at hx
          simp only [mem_union, SimpleGraph.mem_neighborFinset]
          rcases hx with ((rfl | h) | (rfl | h))
          · exact Or.inr hvw.symm
          · exact Or.inl h.symm
          · exact Or.inl hvw
          · exact Or.inr h.symm
        have h3 : (cl H s(v, w) : ℝ) ≤ H.degree v + H.degree w := by exact_mod_cast h2
        linarith

end uniform

/-! ### From betweenness to the complement graph -/

open Boundless.Problems.Curated.BetweennessUniformGraphs

variable {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]

lemma sigma_pos (hG : G.Connected) (x y : Fin n) : 0 < numGeodesics G x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  exact Finset.card_pos.2 ⟨p, SimpleGraph.mem_finsetWalkLength_iff.2 hp⟩

/-- Each geodesic has at least `dist - 1` internal vertices. -/
lemma internal_card {x y : Fin n} (hxy : x ≠ y) {p : G.Walk x y} (hp : p.length = G.dist x y) :
    G.dist x y - 1 ≤ (univ.filter (fun u => u ∈ p.support ∧ u ≠ x ∧ u ≠ y)).card := by
  have hpath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  have h1 : p.support.toFinset.card = G.dist x y + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support, hp]
  have h2 : univ.filter (fun u => u ∈ p.support ∧ u ≠ x ∧ u ≠ y)
      = (p.support.toFinset.erase x).erase y := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, List.mem_toFinset]; tauto
  rw [h2, Finset.card_erase_of_mem, Finset.card_erase_of_mem, h1]
  · omega
  · simp
  · simp [hxy.symm]

lemma sum_through {x y : Fin n} (hG : G.Connected) (hxy : x ≠ y) :
    ((G.dist x y - 1 : ℕ) : ℝ) ≤
      ∑ u, (numGeodesicsThrough G x y u : ℝ) / (numGeodesics G x y : ℝ) := by
  have hpos : (0 : ℝ) < numGeodesics G x y := by exact_mod_cast sigma_pos hG x y
  rw [← Finset.sum_div, le_div_iff₀ hpos]
  have h1 : ∑ u, numGeodesicsThrough G x y u
      = ∑ p ∈ G.finsetWalkLength (G.dist x y) x y,
        (univ.filter (fun u => u ∈ p.support ∧ u ≠ x ∧ u ≠ y)).card := by
    unfold numGeodesicsThrough
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h2 : (G.dist x y - 1) * numGeodesics G x y ≤ ∑ u, numGeodesicsThrough G x y u := by
    rw [h1, numGeodesics, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    exact internal_card hxy (SimpleGraph.mem_finsetWalkLength_iff.1 hp)
  exact_mod_cast h2

/-- Ordered pairs `x < y` that are not adjacent. -/
noncomputable def NP (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (univ.filter (fun q : Fin n × Fin n => q.1 < q.2)).filter (fun q => ¬ G.Adj q.1 q.2)

lemma mem_NP {q : Fin n × Fin n} : q ∈ NP G ↔ q.1 < q.2 ∧ ¬ G.Adj q.1 q.2 := by
  simp [NP]

lemma through_adj {x y : Fin n} (h : G.Adj x y) (u : Fin n) : numGeodesicsThrough G x y u = 0 := by
  unfold numGeodesicsThrough
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_filter, SimpleGraph.mem_finsetWalkLength_iff, SimpleGraph.dist_eq_one_iff_adj.2 h] at hp
  obtain ⟨hp, hu, hx, hy⟩ := hp
  cases p with
  | nil => simp at hp
  | cons h' p' =>
    cases p' with
    | nil => simp at hu; tauto
    | cons h'' p'' => simp at hp

lemma betweenness_eq (u : Fin n) : betweenness G u
    = ∑ q ∈ NP G, (numGeodesicsThrough G q.1 q.2 u : ℝ) / (numGeodesics G q.1 q.2 : ℝ) := by
  unfold betweenness
  symm
  apply Finset.sum_subset
  · intro q hq
    simpa using (mem_NP.1 hq).1
  intro q hq hq'
  have h : G.Adj q.1 q.2 := by
    by_contra h
    exact hq' (mem_NP.2 ⟨by simpa using hq, h⟩)
  simp [through_adj h]

/-- Transfer of sums from nonadjacent ordered pairs to edges of the complement. -/
lemma sum_NP (hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y)
    (f : Sym2 (Fin n) → ℝ) :
    ∑ q ∈ NP G, f s(q.1, q.2) = ∑ e ∈ H.edgeFinset, f e := by
  apply Finset.sum_bij (fun q _ => s(q.1, q.2))
  · intro q hq
    rw [mem_NP] at hq
    simp [hH, hq.1.ne, hq.2]
  · intro q hq q' hq' h
    rw [mem_NP] at hq hq'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hq.1; rw [h1, h2] at this
      exact lt_asymm this hq'.1
  · intro e he
    induction e with
    | _ a b =>
      have hab : a ≠ b ∧ ¬ G.Adj a b := by simpa [hH] using he
      rcases lt_or_gt_of_ne hab.1 with h | h
      · exact ⟨(a, b), mem_NP.2 ⟨h, hab.2⟩, rfl⟩
      · exact ⟨(b, a), mem_NP.2 ⟨h, fun h' => hab.2 h'.symm⟩, Sym2.eq_swap⟩
  · intro q _; rfl

lemma card_NP (hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y) : (NP G).card = H.edgeFinset.card := by
  have := sum_NP hH (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

lemma two_le_dist (hG : G.Connected) {x y : Fin n} (hxy : x ≠ y) (h : ¬ G.Adj x y) :
    2 ≤ G.dist x y := by
  have h0 : G.dist x y ≠ 0 := fun h0 => hxy ((hG.dist_eq_zero_iff).1 h0)
  have h1 : G.dist x y ≠ 1 := fun h1 => h (SimpleGraph.dist_eq_one_iff_adj.1 h1)
  omega

/-- If two vertices are at distance at least three, the complement has at least `n - 1` edges. -/
lemma many_edges (hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y)
    {x y : Fin n} (hxy : 3 ≤ G.dist x y) : n ≤ H.edgeFinset.card + 1 := by
  have hne : x ≠ y := by rintro rfl; simp at hxy
  have hnadj : ¬ G.Adj x y := fun h => by
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at hxy; omega
  have hno : ∀ z, G.Adj x z → ¬ G.Adj z y := by
    intro z h1 h2
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    simp at this; omega
  have h : (univ.erase x).card ≤ H.edgeFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => if G.Adj x z then s(y, z) else s(x, z))
    · intro z hz
      have hz' : z ≠ x := by simpa using hz
      by_cases hc : G.Adj x z
      · have h1 : y ≠ z := by rintro rfl; exact hnadj hc
        simpa [hc, hH, h1] using fun h' => hno z hc (SimpleGraph.Adj.symm h')
      · simp [hc, hH, hz'.symm]
    · intro z hz z' hz' h
      have hz1 : z ≠ x := by simpa using hz
      have hz1' : z' ≠ x := by simpa using hz'
      by_cases hc : G.Adj x z <;> by_cases hc' : G.Adj x z' <;>
        simp only [hc, hc', ite_true, ite_false] at h <;>
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | exact h2
        | exact absurd h1.symm hz1'
        | exact absurd h2 hz1
        | exact h2.trans h1
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Distance two: geodesics correspond to common neighbours. -/
lemma geodesics_two {x y : Fin n} (h : G.dist x y = 2) :
    numGeodesics G x y = (univ.filter (fun z => G.Adj x z ∧ G.Adj z y)).card := by
  unfold numGeodesics
  rw [h]
  apply Finset.card_bij (fun p _ => p.snd)
  · intro p hp
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hp
    match p, hp with
    | .cons h1 (.cons h2 .nil), _ => simp [h1, h2]
  · intro p hp q hq hpq
    rw [SimpleGraph.mem_finsetWalkLength_iff] at hp hq
    match p, hp, q, hq, hpq with
    | .cons h1 (.cons h2 .nil), _, .cons h3 (.cons h4 .nil), _, hpq =>
      cases (show _ = _ from hpq); rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    exact ⟨.cons hz.1 (.cons hz.2 .nil), by simp [SimpleGraph.mem_finsetWalkLength_iff], by simp⟩

lemma through_two {x y : Fin n} (h : G.dist x y = 2) (u : Fin n) :
    numGeodesicsThrough G x y u = if G.Adj x u ∧ G.Adj u y then 1 else 0 := by
  unfold numGeodesicsThrough
  rw [h]
  split_ifs with hu
  · rw [Finset.card_eq_one]
    refine ⟨.cons hu.1 (.cons hu.2 .nil), ?_⟩
    ext p
    simp only [mem_filter, SimpleGraph.mem_finsetWalkLength_iff, mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2, h3⟩
      match p, hp with
      | .cons h4 (.cons h5 .nil), _ =>
        simp [h2, h3] at h1; subst h1; rfl
    · rintro rfl
      exact ⟨rfl, by simp, hu.1.ne', hu.2.ne⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
    obtain ⟨hp, h1, h2, h3⟩ := hp
    match p, hp with
    | .cons h4 (.cons h5 .nil), _ =>
      simp [h2, h3] at h1; subst h1; exact hu ⟨h4, h5⟩

lemma tch_compl (hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y)
    {x y u : Fin n} : ¬ Tch H s(x, y) u ↔ G.Adj x u ∧ G.Adj u y := by
  simp only [Tch, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, hH, not_or,
    not_and, not_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(h2 (Ne.symm h1)).symm, h4 (Ne.symm h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.ne, fun _ => h1.symm⟩, h2.ne', fun _ => h2⟩

theorem goal_true : Goal := by
  intro n G _ hG hU u hu
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin n), ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y :=
    ⟨Gᶜ, fun x y => SimpleGraph.compl_adj G x y⟩
  set α := betweenness G u with hα
  have hcardV : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast u.pos
  have hall : ∀ v, betweenness G v = α := fun v => hU v u
  have hsum : ∑ q ∈ NP G, ∑ v, (numGeodesicsThrough G q.1 q.2 v : ℝ) / (numGeodesics G q.1 q.2 : ℝ)
      = n * α := by
    rw [Finset.sum_comm, ← Finset.sum_congr rfl (fun v _ => betweenness_eq v),
      Finset.sum_congr rfl (fun v _ => hall v), Finset.sum_const, nsmul_eq_mul]
    simp
  have hge : ∀ q ∈ NP G, ((G.dist q.1 q.2 - 1 : ℕ) : ℝ) ≤
      ∑ v, (numGeodesicsThrough G q.1 q.2 v : ℝ) / (numGeodesics G q.1 q.2 : ℝ) :=
    fun q hq => sum_through hG (mem_NP.1 hq).1.ne
  have hlt : (n : ℝ) * α < n := by nlinarith
  have hnat : ∑ q ∈ NP G, (G.dist q.1 q.2 - 1) < n := by
    have := (Finset.sum_le_sum hge).trans_lt (hsum ▸ hlt)
    exact_mod_cast this
  have hone : ∀ q ∈ NP G, 1 ≤ G.dist q.1 q.2 - 1 := by
    intro q hq
    have := two_le_dist hG (mem_NP.1 hq).1.ne (mem_NP.1 hq).2
    omega
  have hEn : H.edgeFinset.card < n := by
    rw [← card_NP hH]
    calc (NP G).card = ∑ q ∈ NP G, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hone
      _ < n := hnat
  have hd2 : ∀ q ∈ NP G, G.dist q.1 q.2 = 2 := by
    intro q hq
    by_contra hne
    have h1 := hone q hq
    have h3 : 3 ≤ G.dist q.1 q.2 := by omega
    have h4 := many_edges hH h3
    rw [← card_NP hH] at h4
    have h5 : ∑ q ∈ NP G, 1 < ∑ q ∈ NP G, (G.dist q.1 q.2 - 1) :=
      Finset.sum_lt_sum hone ⟨q, hq, by omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h5
    omega
  -- the geodesic count in terms of the complement
  have hsig : ∀ q ∈ NP G, numGeodesics G q.1 q.2 + cl H s(q.1, q.2) = n := by
    intro q hq
    rw [geodesics_two (hd2 q hq), cl]
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => Tch H s(q.1, q.2) v)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : univ.filter (fun v => ¬ Tch H s(q.1, q.2) v)
        = univ.filter (fun z => G.Adj q.1 z ∧ G.Adj z q.2) :=
      Finset.filter_congr (fun v _ => tch_compl hH)
    rw [h2] at h1
    omega
  have hsig' : ∀ q ∈ NP G, (numGeodesics G q.1 q.2 : ℝ) = n - cl H s(q.1, q.2) := by
    intro q hq
    have : (numGeodesics G q.1 q.2 : ℝ) + cl H s(q.1, q.2) = n := by exact_mod_cast hsig q hq
    linarith
  have hB : ∀ v, betweenness G v = ∑ e ∈ H.edgeFinset,
      if Tch H e v then 0 else 1 / ((n : ℝ) - cl H e) := by
    intro v
    rw [betweenness_eq, ← sum_NP hH]
    apply Finset.sum_congr rfl
    intro q hq
    rw [through_two (hd2 q hq), hsig' q hq]
    by_cases ht : Tch H s(q.1, q.2) v
    · have : ¬ (G.Adj q.1 v ∧ G.Adj v q.2) := fun h => (tch_compl hH).2 h ht
      simp [ht, this]
    · have := (tch_compl hH).1 ht
      simp [ht, this]
  have hc : ∀ e ∈ H.edgeFinset, cl H e < Fintype.card (Fin n) := by
    intro e he
    rw [Fintype.card_fin]
    induction e with
    | _ a b =>
      have hab : a ≠ b ∧ ¬ G.Adj a b := by simpa [hH] using he
      rcases lt_or_gt_of_ne hab.1 with h | h
      · have h1 := hsig (a, b) (mem_NP.2 ⟨h, hab.2⟩)
        have h2 := sigma_pos hG a b
        simp only at h1; omega
      · have h1 := hsig (b, a) (mem_NP.2 ⟨h, fun h' => hab.2 h'.symm⟩)
        have h2 := sigma_pos hG b a
        rw [Sym2.eq_swap]
        simp only at h1; omega
  have hD : ∀ v, ∑ e ∈ TE H v, 1 / ((Fintype.card (Fin n) : ℝ) - cl H e)
      = (∑ e ∈ H.edgeFinset, 1 / ((n : ℝ) - cl H e)) - α := by
    intro v
    rw [← hall v, hB v, ← Finset.sum_sub_distrib, TE, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  obtain ⟨l, hl⟩ := core hc hD (by rwa [Fintype.card_fin])
  have hnα : (n : ℝ) * α = H.edgeFinset.card := by
    rw [← hsum, ← card_NP hH, Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hpos : (0 : ℝ) < numGeodesics G q.1 q.2 := by exact_mod_cast sigma_pos hG q.1 q.2
    rw [← Finset.sum_div, div_eq_iff hpos.ne', geodesics_two (hd2 q hq)]
    simp_rw [through_two (hd2 q hq)]
    rw [Finset.card_filter]
    push_cast
    simp
  refine ⟨l, ?_⟩
  have hl0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  rw [eq_div_iff hl0.ne']
  have : (n : ℝ) * (α * ((l : ℝ) + 1)) = n * l := by
    rw [← mul_assoc, hnα, hl, hcardV]; ring
  exact mul_left_cancel₀ hn0.ne' this

end BUGStars

theorem BR.solution : Boundless.Problems.Curated.BetweennessUniformGraphs.Goal :=
  BUGStars.goal_true

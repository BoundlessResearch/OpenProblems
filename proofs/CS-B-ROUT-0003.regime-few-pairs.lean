import Boundless.Problems.Curated.DistancePreserverConjecture
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace CSBROUT0003Proof

open SimpleGraph Finset

private def sym2Idx (n : ℕ) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b => min a.val b.val * n + max a.val b.val, by
    intro a b
    simp only [min_comm, max_comm]⟩ e

private lemma sym2Idx_lt {n : ℕ} (e : Sym2 (Fin n)) : sym2Idx n e < n * n := by
  induction e using Sym2.ind with
  | _ a b =>
    change min a.val b.val * n + max a.val b.val < n * n
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hn : 1 ≤ n := by omega
    have h1 : min a.val b.val ≤ n - 1 := by omega
    have h2 : max a.val b.val ≤ n - 1 := by omega
    have hn1 : (n - 1) + 1 = n := by omega
    have h3 : (n - 1) * ((n - 1) + 1) + (n - 1) < ((n - 1) + 1) * ((n - 1) + 1) := by nlinarith
    rw [hn1] at h3
    have h4 : min a.val b.val * n + max a.val b.val ≤ (n - 1) * n + (n - 1) := by nlinarith
    omega

private lemma sym2Idx_injective (n : ℕ) : Function.Injective (sym2Idx n) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      change min a.val b.val * n + max a.val b.val =
        min c.val d.val * n + max c.val d.val at h
      have hmn : max a.val b.val < n := max_lt a.isLt b.isLt
      have hmn2 : max c.val d.val < n := max_lt c.isLt d.isLt
      have hmax : max a.val b.val = max c.val d.val := by
        have hmod := congrArg (· % n) h
        simpa [Nat.mod_eq_of_lt hmn, Nat.mod_eq_of_lt hmn2] using hmod
      have hmin : min a.val b.val = min c.val d.val := by
        have hdiv := congrArg (· / n) h
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
        rw [Nat.add_comm (min a.val b.val * n), Nat.add_comm (min c.val d.val * n),
          Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
          Nat.div_eq_of_lt hmn, Nat.div_eq_of_lt hmn2] at hdiv
        omega
      have hab : (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) := by
        omega
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : a = c := Fin.ext h1
        have : b = d := Fin.ext h2
        subst_vars; rfl
      · have : a = d := Fin.ext h1
        have : b = c := Fin.ext h2
        subst_vars; exact Sym2.eq_swap

private lemma sum_two_pow_lt_of_lt (s : Finset ℕ) (m : ℕ) (hm : ∀ i ∈ s, i < m) :
    ∑ i ∈ s, 2 ^ i < 2 ^ m := by
  induction m generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
      have := hm i hi; omega)
    subst hs; simp
  | succ m ih =>
    by_cases hmem : m ∈ s
    · have hsub : ∀ i ∈ s.erase m, i < m := fun i hi => by
        have := Finset.mem_erase.mp hi
        have := hm i this.2
        omega
      have hlt := ih (s.erase m) hsub
      rw [← Finset.add_sum_erase s (fun i => 2 ^ i) hmem]
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    · have hsub : ∀ i ∈ s, i < m := fun i hi => by
        have := hm i hi
        have : i ≠ m := fun h => hmem (h ▸ hi)
        omega
      have hlt := ih s hsub
      have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega

private lemma sum_two_pow_inj (s₁ s₂ : Finset ℕ)
    (h : ∑ i ∈ s₁, 2 ^ i = ∑ i ∈ s₂, 2 ^ i) : s₁ = s₂ := by
  by_contra hne
  let a := s₁ \ s₂
  let b := s₂ \ s₁
  have hab : ∑ i ∈ a, 2 ^ i = ∑ i ∈ b, 2 ^ i := by
    have h1 : ∑ i ∈ s₁, 2 ^ i = ∑ i ∈ a, 2 ^ i + ∑ i ∈ s₁ ∩ s₂, 2 ^ i := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s₁) (s₂ := s₂))]
      have : s₁ \ (s₁ ∩ s₂) = a := by ext x; simp [a]
      rw [this]
    have h2 : ∑ i ∈ s₂, 2 ^ i = ∑ i ∈ b, 2 ^ i + ∑ i ∈ s₁ ∩ s₂, 2 ^ i := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s₁) (s₂ := s₂))]
      have : s₂ \ (s₁ ∩ s₂) = b := by ext x; simp [b]
      rw [this]
    omega
  have hne_ab : (a ∪ b).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    apply hne
    ext x
    have ha : x ∉ a := fun hx => by rw [hemp.1] at hx; exact Finset.notMem_empty x hx
    have hb : x ∉ b := fun hx => by rw [hemp.2] at hx; exact Finset.notMem_empty x hx
    simp only [a, b, Finset.mem_sdiff] at ha hb
    tauto
  let m := (a ∪ b).max' hne_ab
  have hm_mem : m ∈ a ∪ b := Finset.max'_mem _ hne_ab
  rcases Finset.mem_union.mp hm_mem with hma | hmb
  · have hlt : ∀ j ∈ b, j < m := fun j hj => by
      have hle : j ≤ m := Finset.le_max' (a ∪ b) j (Finset.mem_union_right a hj)
      have hjne : j ≠ m := fun heq => by
        subst heq
        have hma' := Finset.mem_sdiff.mp hma
        have hmb' := Finset.mem_sdiff.mp hj
        exact hma'.2 hmb'.1
      omega
    have hsum_b : ∑ j ∈ b, 2 ^ j < 2 ^ m := sum_two_pow_lt_of_lt b m hlt
    have hpow_a : 2 ^ m ≤ ∑ i ∈ a, 2 ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hma
    omega
  · have hlt : ∀ i ∈ a, i < m := fun i hi => by
      have hle : i ≤ m := Finset.le_max' (a ∪ b) i (Finset.mem_union_left b hi)
      have hine : i ≠ m := fun heq => by
        subst heq
        have hma' := Finset.mem_sdiff.mp hi
        have hmb' := Finset.mem_sdiff.mp hmb
        exact hmb'.2 hma'.1
      omega
    have hsum_a : ∑ i ∈ a, 2 ^ i < 2 ^ m := sum_two_pow_lt_of_lt a m hlt
    have hpow_b : 2 ^ m ≤ ∑ j ∈ b, 2 ^ j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmb
    omega

private def walkWeight {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) : ℕ :=
  (w.edges.map (fun e => 2 ^ sym2Idx n e)).sum

private def walkScore {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) : ℕ :=
  w.length * 2 ^ (n * n) + walkWeight w

private lemma walkWeight_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) : walkWeight w.reverse = walkWeight w := by
  simp [walkWeight, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

private lemma walkScore_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) : walkScore w.reverse = walkScore w := by
  simp [walkScore, SimpleGraph.Walk.length_reverse, walkWeight_reverse]

private lemma walkWeight_append {n : ℕ} {G : SimpleGraph (Fin n)} {u v z : Fin n}
    (w₁ : G.Walk u v) (w₂ : G.Walk v z) :
    walkWeight (w₁.append w₂) = walkWeight w₁ + walkWeight w₂ := by
  simp [walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

private lemma walkWeight_eq_sum_finset {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w : G.Walk u v} (hw : w.IsPath) :
    walkWeight w = ∑ i ∈ w.edges.toFinset.image (sym2Idx n), 2 ^ i := by
  have hnodup : w.edges.Nodup :=
    SimpleGraph.Walk.edges_nodup_of_support_nodup hw.support_nodup
  rw [walkWeight, ← List.sum_toFinset _ hnodup,
    Finset.sum_image (fun a _ b _ h => sym2Idx_injective n h)]

private lemma walkWeight_lt_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w : G.Walk u v} (hw : w.IsPath) : walkWeight w < 2 ^ (n * n) := by
  rw [walkWeight_eq_sum_finset hw]
  apply sum_two_pow_lt_of_lt
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨e, _, rfl⟩
  exact sym2Idx_lt e

private lemma walkWeight_inj_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w₁ w₂ : G.Walk u v} (h₁ : w₁.IsPath) (h₂ : w₂.IsPath)
    (heq : walkWeight w₁ = walkWeight w₂) :
    w₁.edges.toFinset = w₂.edges.toFinset := by
  rw [walkWeight_eq_sum_finset h₁, walkWeight_eq_sum_finset h₂] at heq
  have him := sum_two_pow_inj _ _ heq
  ext e
  constructor
  · intro he
    have : sym2Idx n e ∈ w₂.edges.toFinset.image (sym2Idx n) := by
      rw [← him]; exact Finset.mem_image_of_mem _ he
    rcases Finset.mem_image.mp this with ⟨e', he', heq'⟩
    exact (sym2Idx_injective n heq') ▸ he'
  · intro he
    have : sym2Idx n e ∈ w₁.edges.toFinset.image (sym2Idx n) := by
      rw [him]; exact Finset.mem_image_of_mem _ he
    rcases Finset.mem_image.mp this with ⟨e', he', heq'⟩
    exact (sym2Idx_injective n heq') ▸ he'

private def IsMinPath {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) : Prop :=
  w.IsPath ∧ ∀ w' : G.Walk u v, w'.IsPath → walkScore w ≤ walkScore w'

private lemma exists_minPath {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hr : G.Reachable u v) : ∃ w : G.Walk u v, IsMinPath w := by
  classical
  have hex : ∃ k : ℕ, ∃ w : G.Walk u v, w.IsPath ∧ walkScore w = k := by
    obtain ⟨w, hw⟩ := hr.exists_isPath
    exact ⟨walkScore w, w, hw, rfl⟩
  let k := Nat.find hex
  obtain ⟨w, hw, hwk⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hwk]
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

private lemma isMinPath_length_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w : G.Walk u v} (hw : IsMinPath w) : w.length = G.dist u v := by
  have hle : G.dist u v ≤ w.length := SimpleGraph.dist_le w
  have hr : G.Reachable u v := w.reachable
  obtain ⟨w₀, hw₀len⟩ := hr.exists_walk_length_eq_dist
  let w₁ := w₀.bypass
  have hw₁p : w₁.IsPath := w₀.bypass_isPath
  have hsc : walkScore w ≤ walkScore w₁ := hw.2 w₁ hw₁p
  have hw₁len : w₁.length ≤ G.dist u v := (w₀.length_bypass_le_length).trans hw₀len.le
  have hwt : walkWeight w₁ < 2 ^ (n * n) := walkWeight_lt_of_isPath hw₁p
  have hlen_le : w.length ≤ w₁.length := by
    by_contra hgt
    have h1 : w₁.length + 1 ≤ w.length := by omega
    have h2 : walkScore w₁ < w.length * 2 ^ (n * n) := by
      calc walkScore w₁ = w₁.length * 2 ^ (n * n) + walkWeight w₁ := rfl
        _ < w₁.length * 2 ^ (n * n) + 2 ^ (n * n) := Nat.add_lt_add_left hwt _
        _ = (w₁.length + 1) * 2 ^ (n * n) := by ring
        _ ≤ w.length * 2 ^ (n * n) := Nat.mul_le_mul_right _ h1
    have h3 : w.length * 2 ^ (n * n) ≤ walkScore w := Nat.le_add_right _ _
    omega
  omega

private lemma isMinPath_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w : G.Walk u v} (hw : IsMinPath w) : IsMinPath w.reverse := by
  refine ⟨hw.1.reverse, fun w' hw' => ?_⟩
  rw [walkScore_reverse]
  have h := hw.2 w'.reverse hw'.reverse
  rwa [walkScore_reverse] at h

private lemma isMinPath_takeUntil {n : ℕ} {G : SimpleGraph (Fin n)} {u v z : Fin n}
    {w : G.Walk u v} (hw : IsMinPath w) (hz : z ∈ w.support) :
    IsMinPath (w.takeUntil z hz) := by
  refine ⟨hw.1.takeUntil hz, fun p' hp' => ?_⟩
  by_contra hlt
  have hlt' : walkScore p' < walkScore (w.takeUntil z hz) := by omega
  let w' := p'.append (w.dropUntil z hz)
  have hspec : (w.takeUntil z hz).append (w.dropUntil z hz) = w := w.take_spec hz
  have hlen_w : w.length = (w.takeUntil z hz).length + (w.dropUntil z hz).length := by
    conv_lhs => rw [← hspec]
    exact SimpleGraph.Walk.length_append _ _
  have hwt_w : walkWeight w =
      walkWeight (w.takeUntil z hz) + walkWeight (w.dropUntil z hz) := by
    conv_lhs => rw [← hspec]
    exact walkWeight_append _ _
  have hsc_w' : walkScore w' < walkScore w := by
    have hl : w'.length = p'.length + (w.dropUntil z hz).length :=
      SimpleGraph.Walk.length_append _ _
    have hwt : walkWeight w' = walkWeight p' + walkWeight (w.dropUntil z hz) :=
      walkWeight_append _ _
    dsimp only [walkScore] at hlt' ⊢
    rw [hl, hwt, hlen_w, hwt_w]
    nlinarith
  let wb := w'.bypass
  have hbp : wb.IsPath := w'.bypass_isPath
  have hsc_wb : walkScore wb ≤ walkScore w' := by
    rcases Nat.lt_or_ge wb.length w'.length with hlen_lt | hlen_ge
    · have h1 : wb.length + 1 ≤ w'.length := by omega
      have hwt_wb : walkWeight wb < 2 ^ (n * n) := walkWeight_lt_of_isPath hbp
      exact le_of_lt (calc walkScore wb = wb.length * 2 ^ (n * n) + walkWeight wb := rfl
        _ < (wb.length + 1) * 2 ^ (n * n) := by linarith
        _ ≤ w'.length * 2 ^ (n * n) := Nat.mul_le_mul_right _ h1
        _ ≤ walkScore w' := Nat.le_add_right _ _)
    · have heq : wb = w' := (SimpleGraph.Walk.length_le_bypass_length_iff w').mp hlen_ge
      rw [heq]
  have hmin := hw.2 wb hbp
  omega

private lemma isMinPath_dropUntil {n : ℕ} {G : SimpleGraph (Fin n)} {u v z : Fin n}
    {w : G.Walk u v} (hw : IsMinPath w) (hz : z ∈ w.support) :
    IsMinPath (w.dropUntil z hz) := by
  refine ⟨hw.1.dropUntil hz, fun p' hp' => ?_⟩
  by_contra hlt
  have hlt' : walkScore p' < walkScore (w.dropUntil z hz) := by omega
  let w' := (w.takeUntil z hz).append p'
  have hspec : (w.takeUntil z hz).append (w.dropUntil z hz) = w := w.take_spec hz
  have hlen_w : w.length = (w.takeUntil z hz).length + (w.dropUntil z hz).length := by
    conv_lhs => rw [← hspec]
    exact SimpleGraph.Walk.length_append _ _
  have hwt_w : walkWeight w =
      walkWeight (w.takeUntil z hz) + walkWeight (w.dropUntil z hz) := by
    conv_lhs => rw [← hspec]
    exact walkWeight_append _ _
  have hsc_w' : walkScore w' < walkScore w := by
    have hl : w'.length = (w.takeUntil z hz).length + p'.length :=
      SimpleGraph.Walk.length_append _ _
    have hwt : walkWeight w' = walkWeight (w.takeUntil z hz) + walkWeight p' :=
      walkWeight_append _ _
    dsimp only [walkScore] at hlt' ⊢
    rw [hl, hwt, hlen_w, hwt_w]
    nlinarith
  let wb := w'.bypass
  have hbp : wb.IsPath := w'.bypass_isPath
  have hsc_wb : walkScore wb ≤ walkScore w' := by
    rcases Nat.lt_or_ge wb.length w'.length with hlen_lt | hlen_ge
    · have h1 : wb.length + 1 ≤ w'.length := by omega
      have hwt_wb : walkWeight wb < 2 ^ (n * n) := walkWeight_lt_of_isPath hbp
      exact le_of_lt (calc walkScore wb = wb.length * 2 ^ (n * n) + walkWeight wb := rfl
        _ < (wb.length + 1) * 2 ^ (n * n) := by linarith
        _ ≤ w'.length * 2 ^ (n * n) := Nat.mul_le_mul_right _ h1
        _ ≤ walkScore w' := Nat.le_add_right _ _)
    · have heq : wb = w' := (SimpleGraph.Walk.length_le_bypass_length_iff w').mp hlen_ge
      rw [heq]
  have hmin := hw.2 wb hbp
  omega

private lemma isMinPath_edges_eq {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {p₁ p₂ : G.Walk x y} (h₁ : IsMinPath p₁) (h₂ : IsMinPath p₂) :
    p₁.edges.toFinset = p₂.edges.toFinset := by
  have hsc : walkScore p₁ = walkScore p₂ := le_antisymm (h₁.2 p₂ h₂.1) (h₂.2 p₁ h₁.1)
  have hwt₁ : walkWeight p₁ < 2 ^ (n * n) := walkWeight_lt_of_isPath h₁.1
  have hwt₂ : walkWeight p₂ < 2 ^ (n * n) := walkWeight_lt_of_isPath h₂.1
  have hlen : p₁.length = p₂.length := by
    rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
    · have : walkScore p₁ < walkScore p₂ := by
        dsimp only [walkScore]
        have : p₁.length + 1 ≤ p₂.length := hlt
        nlinarith
      omega
    · exact heq
    · have : walkScore p₂ < walkScore p₁ := by
        dsimp only [walkScore]
        have : p₂.length + 1 ≤ p₁.length := hgt
        nlinarith
      omega
  have hwt : walkWeight p₁ = walkWeight p₂ := by
    dsimp only [walkScore] at hsc
    rw [hlen] at hsc
    omega
  exact walkWeight_inj_of_isPath h₁.1 h₂.1 hwt

private noncomputable def localEdges {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (z : Fin n) : Finset (Sym2 (Fin n)) :=
  w.edges.toFinset.filter (fun e => z ∈ e)

private lemma mem_edges_toFinset_mem_support {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v z : Fin n} {w : G.Walk u v} {e : Sym2 (Fin n)}
    (he : e ∈ w.edges) (hz : z ∈ e) : z ∈ w.support := by
  induction w with
  | nil => simp at he
  | cons hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hp
    · simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact SimpleGraph.Walk.start_mem_support _
      · simp [SimpleGraph.Walk.support_cons]
    · exact List.mem_cons_of_mem _ (ih hp)

private lemma localEdges_card_le_two {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {w : G.Walk u v} (hw : w.IsPath) (z : Fin n) :
    (localEdges w z).card ≤ 2 := by
  induction w with
  | nil => simp [localEdges]
  | @cons a b c hadj p ih =>
    have hp : p.IsPath := hw.of_cons
    have hnd : (SimpleGraph.Walk.cons hadj p).support.Nodup := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have ha_not_p : a ∉ p.support := hnd.1
    by_cases hza : z = a
    · subst hza
      have hnone : ∀ e ∈ p.edges, z ∉ e := fun e he hz =>
        ha_not_p (mem_edges_toFinset_mem_support he hz)
      have hfilt : localEdges (SimpleGraph.Walk.cons hadj p) z ⊆ {s(z, b)} := by
        intro e he
        simp only [localEdges, Finset.mem_filter, List.mem_toFinset,
          SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he.1 with rfl | hep
        · exact Finset.mem_singleton_self _
        · exact absurd he.2 (hnone e hep)
      exact (Finset.card_le_card hfilt).trans (by simp)
    · have ih' := ih hp
      by_cases hzb : z = b
      · subst hzb
        have hsub : localEdges (SimpleGraph.Walk.cons hadj p) z ⊆
            insert s(a, z) (localEdges p z) := by
          intro e he
          simp only [localEdges, Finset.mem_filter, List.mem_toFinset,
            SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he.1 with rfl | hep
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by simp [localEdges, hep, he.2])
        have hp_le : (localEdges p z).card ≤ 1 := by
          cases p with
          | nil => simp [localEdges]
          | @cons b' d' e' hadj2 p2 =>
            have hp2_nd : (SimpleGraph.Walk.cons hadj2 p2).support.Nodup := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp2_nd
            have hnone : ∀ e ∈ p2.edges, z ∉ e := fun e he hz =>
              hp2_nd.1 (mem_edges_toFinset_mem_support he hz)
            have hfilt2 : localEdges (SimpleGraph.Walk.cons hadj2 p2) z ⊆ {s(z, d')} := by
              intro e he
              simp only [localEdges, Finset.mem_filter, List.mem_toFinset,
                SimpleGraph.Walk.edges_cons, List.mem_cons] at he
              rcases he.1 with rfl | hep
              · exact Finset.mem_singleton_self _
              · exact absurd he.2 (hnone e hep)
            exact (Finset.card_le_card hfilt2).trans (by simp)
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      · have heq : localEdges (SimpleGraph.Walk.cons hadj p) z = localEdges p z := by
          ext e
          simp only [localEdges, Finset.mem_filter, List.mem_toFinset,
            SimpleGraph.Walk.edges_cons, List.mem_cons]
          constructor
          · rintro ⟨hmem, hze⟩
            rcases hmem with rfl | hp_e
            · simp only [Sym2.mem_iff] at hze
              rcases hze with rfl | rfl <;> contradiction
            · exact ⟨hp_e, hze⟩
          · rintro ⟨hp_e, hze⟩
            exact ⟨Or.inr hp_e, hze⟩
        rw [heq]
        exact ih'

private lemma localEdges_card_eq_two_of_strict_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y z : Fin n} {p : G.Walk x y} (hp : p.IsPath)
    (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    (localEdges p z).card = 2 := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzx
  | @cons a b c hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have hnd : (SimpleGraph.Walk.cons hadj q).support.Nodup := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hz_q : z ∈ q.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · exact absurd rfl hzx
      · exact hzq
    by_cases hzb : z = b
    · subst hzb
      cases q with
      | nil => exact absurd rfl hzy
      | @cons b' d' e' hadj2 q2 =>
        have hq2_nd : (SimpleGraph.Walk.cons hadj2 q2).support.Nodup := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hq2_nd
        have hmem1 : s(a, z) ∈ localEdges (SimpleGraph.Walk.cons hadj
            (SimpleGraph.Walk.cons hadj2 q2)) z := by
          simp [localEdges]
        have hmem2 : s(z, d') ∈ localEdges (SimpleGraph.Walk.cons hadj
            (SimpleGraph.Walk.cons hadj2 q2)) z := by
          simp [localEdges]
        have hne_ad : a ≠ d' := by
          intro heq
          subst heq
          apply hnd.1
          simp [SimpleGraph.Walk.support_cons]
        have hne_edges : s(a, z) ≠ s(z, d') := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hadj2.ne h2
          · exact hne_ad h1
        have hge2 : 2 ≤ (localEdges (SimpleGraph.Walk.cons hadj
            (SimpleGraph.Walk.cons hadj2 q2)) z).card := by
          have hsub : {s(a, z), s(z, d')} ⊆ localEdges (SimpleGraph.Walk.cons hadj
              (SimpleGraph.Walk.cons hadj2 q2)) z := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have hcard2 : ({s(a, z), s(z, d')} : Finset (Sym2 (Fin n))).card = 2 :=
            Finset.card_pair hne_edges
          rw [← hcard2]
          exact Finset.card_le_card hsub
        exact le_antisymm (localEdges_card_le_two hp z) hge2
    · have ih_eq := ih hq hz_q hzb hzy
      have heq : localEdges (SimpleGraph.Walk.cons hadj q) z = localEdges q z := by
        ext e
        simp only [localEdges, Finset.mem_filter, List.mem_toFinset,
          SimpleGraph.Walk.edges_cons, List.mem_cons]
        constructor
        · rintro ⟨hmem, hze⟩
          rcases hmem with rfl | hq_e
          · simp only [Sym2.mem_iff] at hze
            rcases hze with rfl | rfl <;> contradiction
          · exact ⟨hq_e, hze⟩
        · rintro ⟨hq_e, hze⟩
          exact ⟨Or.inr hq_e, hze⟩
      rw [heq]
      exact ih_eq

private lemma localEdges_eq_empty_of_not_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v z : Fin n} {w : G.Walk u v} (hz : z ∉ w.support) :
    localEdges w z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [localEdges, Finset.mem_filter, List.mem_toFinset] at he
  exact hz (mem_edges_toFinset_mem_support he.1 he.2)

private lemma localEdges_append {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v z : Fin n} (w₁ : G.Walk u v) (w₂ : G.Walk v z) (x : Fin n) :
    localEdges (w₁.append w₂) x = localEdges w₁ x ∪ localEdges w₂ x := by
  ext e
  simp [localEdges, SimpleGraph.Walk.edges_append, or_and_right]

private lemma mem_drop_iff_idxOf_ge {α : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {k : ℕ} (hk : k ≤ l.length) {a : α} (ha : a ∈ l) :
    a ∈ l.drop k ↔ k ≤ l.idxOf a := by
  constructor
  · intro hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_drop, hnd.idxOf_getElem]
    omega
  · intro hle
    have hidx_lt : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
    have hget : l[l.idxOf a] = a := List.getElem_idxOf hidx_lt
    have hsub_lt : l.idxOf a - k < (l.drop k).length := by
      rw [List.length_drop]; omega
    have hdrop_get : (l.drop k)[l.idxOf a - k] = l[l.idxOf a] := by
      simp [List.getElem_drop, Nat.add_sub_of_le hle]
    rw [hget] at hdrop_get
    rw [← hdrop_get]
    exact List.getElem_mem _

private lemma mem_support_takeUntil_iff_idxOf {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v x z : Fin n} {w : G.Walk u v}
    (hx : x ∈ w.support) (hz : z ∈ w.support) :
    z ∈ (w.takeUntil x hx).support ↔ w.support.idxOf z ≤ w.support.idxOf x := by
  rw [SimpleGraph.Walk.takeUntil_eq_take, SimpleGraph.Walk.support_copy,
    SimpleGraph.Walk.support_take, List.mem_take_iff_idxOf_lt hz]
  omega

private lemma mem_support_dropUntil_iff_idxOf {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v x z : Fin n} {w : G.Walk u v} (hw : w.IsPath)
    (hx : x ∈ w.support) (hz : z ∈ w.support) :
    z ∈ (w.dropUntil x hx).support ↔ w.support.idxOf x ≤ w.support.idxOf z := by
  rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.support_copy,
    SimpleGraph.Walk.drop_support_eq_support_drop_min]
  have hle_len : w.support.idxOf x ≤ w.length := by
    have := List.idxOf_lt_length_of_mem hx
    rw [SimpleGraph.Walk.length_support] at this
    omega
  rw [Nat.min_eq_left hle_len]
  have hle : w.support.idxOf x ≤ w.support.length := (List.idxOf_lt_length_of_mem hx).le
  exact mem_drop_iff_idxOf_ge hw.support_nodup hle hz

private lemma idxOf_drop_eq {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x z : α} (hz : z ∈ l) (hxz : l.idxOf x ≤ l.idxOf z) :
    (l.drop (l.idxOf x)).idxOf z = l.idxOf z - l.idxOf x := by
  have hz_lt : l.idxOf z < l.length := List.idxOf_lt_length_of_mem hz
  have hlen : l.idxOf z - l.idxOf x < (l.drop (l.idxOf x)).length := by
    rw [List.length_drop]
    omega
  have hnd_drop : (l.drop (l.idxOf x)).Nodup := hnd.sublist (List.drop_sublist _ _)
  have hadd : l.idxOf x + (l.idxOf z - l.idxOf x) = l.idxOf z := by omega
  have hget : (l.drop (l.idxOf x))[l.idxOf z - l.idxOf x] = z := by
    rw [List.getElem_drop]
    simp only [hadd, List.getElem_idxOf hz_lt]
  have hz_drop : z ∈ l.drop (l.idxOf x) := hget ▸ List.getElem_mem hlen
  have hz_drop_lt : (l.drop (l.idxOf x)).idxOf z < (l.drop (l.idxOf x)).length :=
    List.idxOf_lt_length_of_mem hz_drop
  have hget2 : (l.drop (l.idxOf x))[(l.drop (l.idxOf x)).idxOf z] =
      (l.drop (l.idxOf x))[l.idxOf z - l.idxOf x] := by
    rw [List.getElem_idxOf hz_drop_lt, hget]
  exact hnd_drop.getElem_inj_iff.mp hget2

private lemma localEdges_subpath_of_idx {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v x y z : Fin n} {w : G.Walk u v} (hw : IsMinPath w)
    (hx : x ∈ w.support) (hy : y ∈ w.support) (hz : z ∈ w.support)
    (hxz : w.support.idxOf x < w.support.idxOf z)
    (hzy : w.support.idxOf z < w.support.idxOf y) :
    ∃ (p : G.Walk x y), IsMinPath p ∧ p.edges.toFinset ⊆ w.edges.toFinset ∧
      localEdges w z = localEdges p z ∧ (localEdges p z).card = 2 := by
  let q := w.dropUntil x hx
  have hq : IsMinPath q := isMinPath_dropUntil hw hx
  have hy_q : y ∈ q.support :=
    (mem_support_dropUntil_iff_idxOf hw.1 hx hy).mpr (le_trans hxz.le hzy.le)
  let p := q.takeUntil y hy_q
  have hp : IsMinPath p := isMinPath_takeUntil hq hy_q
  have hsub1 : p.edges.toFinset ⊆ q.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    exact q.edges_takeUntil_subset_edges hy_q he
  have hsub2 : q.edges.toFinset ⊆ w.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    exact w.edges_dropUntil_subset_edges hx he
  have hspec_w : (w.takeUntil x hx).append q = w := w.take_spec hx
  have hspec_q : p.append (q.dropUntil y hy_q) = q := q.take_spec hy_q
  have hz_not_pref : z ∉ (w.takeUntil x hx).support := by
    rw [mem_support_takeUntil_iff_idxOf hx hz]
    omega
  have hz_q : z ∈ q.support :=
    (mem_support_dropUntil_iff_idxOf hw.1 hx hz).mpr hxz.le
  have hq_sup : q.support = w.support.drop (w.support.idxOf x) := by
    dsimp only [q]
    rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.drop_support_eq_support_drop_min]
    have hle_len : w.support.idxOf x ≤ w.length := by
      have := List.idxOf_lt_length_of_mem hx
      rw [SimpleGraph.Walk.length_support] at this
      omega
    rw [Nat.min_eq_left hle_len]
  have hz_not_suff : z ∉ (q.dropUntil y hy_q).support := by
    rw [mem_support_dropUntil_iff_idxOf hq.1 hy_q hz_q]
    have hq_eq_z : q.support.idxOf z = w.support.idxOf z - w.support.idxOf x := by
      rw [hq_sup]
      exact idxOf_drop_eq hw.1.support_nodup hz hxz.le
    have hq_eq_y : q.support.idxOf y = w.support.idxOf y - w.support.idxOf x := by
      rw [hq_sup]
      exact idxOf_drop_eq hw.1.support_nodup hy (le_trans hxz.le hzy.le)
    omega
  have hloc_w : localEdges w z = localEdges p z := by
    have h1 : localEdges w z = localEdges (w.takeUntil x hx) z ∪ localEdges q z := by
      conv_lhs => rw [← hspec_w]
      exact localEdges_append _ _ _
    have h2 : localEdges q z = localEdges p z ∪ localEdges (q.dropUntil y hy_q) z := by
      conv_lhs => rw [← hspec_q]
      exact localEdges_append _ _ _
    rw [h1, h2, localEdges_eq_empty_of_not_mem hz_not_pref,
      localEdges_eq_empty_of_not_mem hz_not_suff]
    simp
  have hz_p : z ∈ p.support := by
    by_contra hz_not_p
    have hmem : z ∈ (p.append (q.dropUntil y hy_q)).support := by
      rwa [hspec_q]
    rw [SimpleGraph.Walk.mem_support_append_iff] at hmem
    rcases hmem with h1 | h2
    · exact hz_not_p h1
    · exact hz_not_suff h2
  have hzx : z ≠ x := fun heq => by subst heq; omega
  have hzy' : z ≠ y := fun heq => by subst heq; omega
  refine ⟨p, hp, hsub1.trans hsub2, hloc_w, localEdges_card_eq_two_of_strict_mem hp.1 hz_p hzx hzy'⟩

private lemma idxOf_lt_of_sublist {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x y : α} {xs : List α} (hsub : List.Sublist (x :: xs) l) (hy : y ∈ xs) :
    l.idxOf x < l.idxOf y := by
  induction l generalizing x xs with
  | nil => simp at hsub
  | cons a t ih =>
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    rcases List.sublist_cons_iff.mp hsub with hleft | ⟨l', heq, hl'⟩
    · have hxa : a ≠ x := fun h => ha_not_t (h ▸ (List.Sublist.subset hleft) (by simp))
      have hya : a ≠ y := fun h =>
        ha_not_t (h ▸ (List.Sublist.subset hleft) (List.mem_cons_of_mem _ hy))
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya]
      exact Nat.succ_lt_succ (ih ht_nd hleft hy)
    · injection heq with hx_eq hl'_eq
      subst hx_eq hl'_eq
      have hy_t : y ∈ t := List.Sublist.subset hl' hy
      have hxy : x ≠ y := fun h => ha_not_t (h ▸ hy_t)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxy]
      omega

private lemma head_tail_mem {α : Type*} :
    ∀ (m : List α) (hm : m ≠ []) (y : α),
      y ∈ m → y ≠ m.head hm → m.head hm :: m.tail = m ∧ y ∈ m.tail
  | [], hm, _, _, _ => absurd rfl hm
  | _ :: _, _, _, hy, hne => ⟨rfl, (List.mem_cons.mp hy).resolve_left hne⟩

private lemma idxOf_filter_between {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (p : α → Bool) (hne : l.filter p ≠ [])
    (z : α) (hz : z ∈ l.filter p) (hzx : z ≠ (l.filter p).head hne)
    (hzy : z ≠ (l.filter p).getLast hne) :
    l.idxOf ((l.filter p).head hne) < l.idxOf z ∧
      l.idxOf z < l.idxOf ((l.filter p).getLast hne) := by
  induction l with
  | nil => simp at hne
  | cons a t ih =>
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    by_cases hpa : p a = true
    · have hfilt : (a :: t).filter p = a :: t.filter p := by simp [hpa]
      have hz' : z ∈ a :: t.filter p := hfilt ▸ hz
      have hhead : ((a :: t).filter p).head hne = a := by simp [hpa]
      have hz_ne_a : z ≠ a := by rwa [← hhead]
      have hz_tf : z ∈ t.filter p := (List.mem_cons.mp hz').resolve_left hz_ne_a
      have ht_ne : t.filter p ≠ [] := List.ne_nil_of_mem hz_tf
      have hlast : ((a :: t).filter p).getLast hne = (t.filter p).getLast ht_ne := by
        simp only [hfilt, List.getLast_cons ht_ne]
      have hzy' : z ≠ (t.filter p).getLast ht_ne := hlast ▸ hzy
      have hz_t : z ∈ t := (List.mem_filter.mp hz_tf).1
      have hy_t : (t.filter p).getLast ht_ne ∈ t :=
        (List.mem_filter.mp (List.getLast_mem ht_ne)).1
      have hza_sym : a ≠ z := hz_ne_a.symm
      have hya_sym : a ≠ (t.filter p).getLast ht_ne := fun h => ha_not_t (h ▸ hy_t)
      rw [hhead, hlast, List.idxOf_cons_self, List.idxOf_cons_ne _ hza_sym,
        List.idxOf_cons_ne _ hya_sym]
      constructor
      · omega
      · by_cases hzh : z = (t.filter p).head ht_ne
        · have hy_ne_head : (t.filter p).head ht_ne ≠ (t.filter p).getLast ht_ne :=
            hzh ▸ hzy'
          have ht_prop := head_tail_mem (t.filter p) ht_ne _
            (List.getLast_mem ht_ne) hy_ne_head.symm
          have hsub_t : List.Sublist (z :: (t.filter p).tail) t := by
            rw [hzh, ht_prop.1]
            exact List.filter_sublist
          have hidx_lt : t.idxOf z < t.idxOf ((t.filter p).getLast ht_ne) :=
            idxOf_lt_of_sublist ht_nd hsub_t ht_prop.2
          omega
        · have ⟨_, h2⟩ := ih ht_nd ht_ne (by simpa [hfilt] using hz_tf) hzh hzy'
          omega
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      have hfilt : (a :: t).filter p = t.filter p := by simp [hpa']
      have ht_ne : t.filter p ≠ [] := by rwa [← hfilt]
      have hhead : ((a :: t).filter p).head hne = (t.filter p).head ht_ne := by simp [hfilt]
      have hlast : ((a :: t).filter p).getLast hne = (t.filter p).getLast ht_ne := by simp [hfilt]
      have hz_tf : z ∈ t.filter p := hfilt ▸ hz
      have hx_t : (t.filter p).head ht_ne ∈ t := (List.mem_filter.mp (List.head_mem ht_ne)).1
      have hz_t : z ∈ t := (List.mem_filter.mp hz_tf).1
      have hy_t : (t.filter p).getLast ht_ne ∈ t :=
        (List.mem_filter.mp (List.getLast_mem ht_ne)).1
      have hxa : a ≠ (t.filter p).head ht_ne := fun h => ha_not_t (h ▸ hx_t)
      have hza : a ≠ z := fun h => ha_not_t (h ▸ hz_t)
      have hya : a ≠ (t.filter p).getLast ht_ne := fun h => ha_not_t (h ▸ hy_t)
      rw [hhead, hlast, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hza,
        List.idxOf_cons_ne _ hya]
      have ⟨h1, h2⟩ := ih ht_nd ht_ne hz_tf (hhead ▸ hzx) (hlast ▸ hzy)
      omega

private lemma minPaths_agree_except_two {n : ℕ} {G : SimpleGraph (Fin n)}
    {u₁ v₁ u₂ v₂ : Fin n} {w₁ : G.Walk u₁ v₁} {w₂ : G.Walk u₂ v₂}
    (hw₁ : IsMinPath w₁) (hw₂ : IsMinPath w₂) :
    ∃ a b : Fin n, ∀ z : Fin n, z ∈ w₁.support → z ∈ w₂.support →
      z ≠ a → z ≠ b → localEdges w₁ z = localEdges w₂ z := by
  let common := w₁.support.filter (fun z => decide (z ∈ w₂.support))
  by_cases hc : common = []
  · refine ⟨u₁, u₁, fun z hz1 hz2 _ _ => ?_⟩
    exfalso
    have : z ∈ common := List.mem_filter.mpr ⟨hz1, decide_eq_true hz2⟩
    rw [hc] at this
    exact List.not_mem_nil this
  · have hne : common ≠ [] := hc
    let x := common.head hne
    let y := common.getLast hne
    have hx_c : x ∈ common := List.head_mem hne
    have hy_c : y ∈ common := List.getLast_mem hne
    have hx₁ : x ∈ w₁.support := (List.mem_filter.mp hx_c).1
    have hx₂ : x ∈ w₂.support := of_decide_eq_true (List.mem_filter.mp hx_c).2
    have hy₁ : y ∈ w₁.support := (List.mem_filter.mp hy_c).1
    have hy₂ : y ∈ w₂.support := of_decide_eq_true (List.mem_filter.mp hy_c).2
    refine ⟨x, y, fun z hz₁ hz₂ hzx hzy => ?_⟩
    have hz_c : z ∈ common := List.mem_filter.mpr ⟨hz₁, decide_eq_true hz₂⟩
    have hbetween := idxOf_filter_between w₁.support hw₁.1.support_nodup
      (fun z => decide (z ∈ w₂.support)) hne z hz_c hzx hzy
    have hxz_w : w₁.support.idxOf x < w₁.support.idxOf z := hbetween.1
    have hzy_w : w₁.support.idxOf z < w₁.support.idxOf y := hbetween.2
    obtain ⟨p₁, hp₁, _, hloc₁, hcard₁⟩ :=
      localEdges_subpath_of_idx hw₁ hx₁ hy₁ hz₁ hxz_w hzy_w
    have hp₂_edges : p₁.edges.toFinset ⊆ w₂.edges.toFinset := by
      rcases le_or_gt (w₂.support.idxOf x) (w₂.support.idxOf y) with hxy2 | hyx2
      · let q₂ := w₂.dropUntil x hx₂
        have hq₂ : IsMinPath q₂ := isMinPath_dropUntil hw₂ hx₂
        have hy_q₂ : y ∈ q₂.support := (mem_support_dropUntil_iff_idxOf hw₂.1 hx₂ hy₂).mpr hxy2
        let p₂ := q₂.takeUntil y hy_q₂
        have hp₂ : IsMinPath p₂ := isMinPath_takeUntil hq₂ hy_q₂
        have heq_edges : p₁.edges.toFinset = p₂.edges.toFinset := isMinPath_edges_eq hp₁ hp₂
        rw [heq_edges]
        intro e he
        rw [List.mem_toFinset] at he ⊢
        exact w₂.edges_dropUntil_subset_edges hx₂ (q₂.edges_takeUntil_subset_edges hy_q₂ he)
      · let q₂ := w₂.dropUntil y hy₂
        have hq₂ : IsMinPath q₂ := isMinPath_dropUntil hw₂ hy₂
        have hx_q₂ : x ∈ q₂.support :=
          (mem_support_dropUntil_iff_idxOf hw₂.1 hy₂ hx₂).mpr hyx2.le
        let p₂ := (q₂.takeUntil x hx_q₂).reverse
        have hp₂ : IsMinPath p₂ := isMinPath_reverse (isMinPath_takeUntil hq₂ hx_q₂)
        have heq_edges : p₁.edges.toFinset = p₂.edges.toFinset := isMinPath_edges_eq hp₁ hp₂
        rw [heq_edges]
        intro e he
        rw [List.mem_toFinset] at he ⊢
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact w₂.edges_dropUntil_subset_edges hy₂ (q₂.edges_takeUntil_subset_edges hx_q₂ he)
    have hsub_loc : localEdges p₁ z ⊆ localEdges w₂ z := by
      intro e he
      simp only [localEdges, Finset.mem_filter] at he ⊢
      exact ⟨hp₂_edges he.1, he.2⟩
    have hcard₂ : (localEdges w₂ z).card ≤ 2 := localEdges_card_le_two hw₂.1 z
    have heq_loc : localEdges p₁ z = localEdges w₂ z :=
      Finset.eq_of_subset_of_card_le hsub_loc (by omega)
    rw [hloc₁, heq_loc]

private lemma fiber_card_le_sum_offDiag {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t)
    (k : ℕ) (hfib : ∀ b ∈ t, (s.filter (fun a => f a = b)).card ≤ k) :
    s.card ≤ k * t.card := by
  have hpart : s.card = ∑ b ∈ t, (s.filter (fun a => f a = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ha
        exact ⟨f a, hf a ha, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩
        exact ha
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
  rw [hpart]
  calc ∑ b ∈ t, (s.filter (fun a => f a = b)).card
      ≤ ∑ _b ∈ t, k := Finset.sum_le_sum (fun b hb => hfib b hb)
    _ = k * t.card := by simp [Nat.mul_comm]

private lemma deg_sq_le_four_mul_card_offDiag (d m : ℕ) (h : d ≤ 2 * m) :
    (d - 4) ^ 2 ≤ 4 * (m * (m - 1)) := by
  rcases le_or_gt d 4 with hle | hgt
  · have : d - 4 = 0 := by omega
    rw [this]; simp
  · have hm : 3 ≤ m := by omega
    have h1 : d - 4 ≤ 2 * (m - 2) := by omega
    have h2 : (d - 4) ^ 2 ≤ (2 * (m - 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 * (m - 2)) ^ 2 = 4 * ((m - 2) * (m - 2)) := by ring
    have h4 : (m - 2) * (m - 2) ≤ m * (m - 1) := by
      zify [show 2 ≤ m by omega, show 1 ≤ m by omega]
      nlinarith
    calc (d - 4) ^ 2 ≤ (2 * (m - 2)) ^ 2 := h2
      _ = 4 * ((m - 2) * (m - 2)) := h3
      _ ≤ 4 * (m * (m - 1)) := Nat.mul_le_mul_left 4 h4

theorem fewPairs_bound :
    Boundless.Problems.Curated.DistancePreserverConjecture.BoundFor 4 (fun n p => p ^ 2 ≤ n) := by
  classical
  intro n G P _ hp2
  let P' := P.filter (fun q => G.Reachable q.1 q.2)
  let pathOf : ∀ q ∈ P', G.Walk q.1 q.2 :=
    fun q hq => Classical.choose (exists_minPath (Finset.mem_filter.mp hq).2)
  have pathOf_min : ∀ q (hq : q ∈ P'), IsMinPath (pathOf q hq) :=
    fun q hq => Classical.choose_spec (exists_minPath (Finset.mem_filter.mp hq).2)
  let E : Finset (Sym2 (Fin n)) :=
    P'.attach.biUnion (fun p => (pathOf p.1 p.2).edges.toFinset)
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hE_in_G : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨p, _, hep⟩
    rw [List.mem_toFinset] at hep
    exact SimpleGraph.Walk.edges_subset_edgeSet _ hep
  have hE_not_diag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    have heG := hE_in_G e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at heG
      simpa [Sym2.mk_isDiag_iff] using heG.ne
  have hH_le_G : H ≤ G := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have he : s(u, v) ∈ G.edgeSet := hE_in_G s(u, v) huv.1
    exact G.mem_edgeSet.mp he
  have hH_edgeSet : H.edgeSet = (E : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, fun heq => hE_not_diag s(u, v) h (by simp [heq])⟩⟩
  have hH_edgeFinset : H.edgeFinset = E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hH_edgeSet, Finset.mem_coe]
  have hH_dist : ∀ q ∈ P, H.dist q.1 q.2 = G.dist q.1 q.2 := by
    intro q hq
    by_cases hr : G.Reachable q.1 q.2
    · have hq' : q ∈ P' := Finset.mem_filter.mpr ⟨hq, hr⟩
      let w := pathOf q hq'
      have hw_min : IsMinPath w := pathOf_min q hq'
      have hw_in_H : ∀ e ∈ w.edges, e ∈ H.edgeSet := by
        intro e he
        rw [hH_edgeSet, Finset.mem_coe]
        exact Finset.mem_biUnion.mpr ⟨⟨q, hq'⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr he⟩
      let wH : H.Walk q.1 q.2 := w.transfer H (fun e he => hw_in_H e he)
      have hH_le_dist : H.dist q.1 q.2 ≤ G.dist q.1 q.2 := by
        calc H.dist q.1 q.2 ≤ wH.length := SimpleGraph.dist_le wH
          _ = w.length := SimpleGraph.Walk.length_transfer _ _
          _ = G.dist q.1 q.2 := isMinPath_length_eq_dist hw_min
      have hG_le_dist : G.dist q.1 q.2 ≤ H.dist q.1 q.2 := by
        let hhom : H →g G := ⟨id, fun huv => hH_le_G huv⟩
        exact hhom.dist_le wH.reachable
      exact le_antisymm hH_le_dist hG_le_dist
    · have hrH : ¬ H.Reachable q.1 q.2 := fun h => hr (h.mono hH_le_G)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
        SimpleGraph.dist_eq_zero_of_not_reachable hrH]
  let Q : Fin n → Finset {q : Fin n × Fin n // q ∈ P'} :=
    fun v => P'.attach.filter (fun p => v ∈ (pathOf p.1 p.2).support)
  let M : Fin n → Finset (Finset (Sym2 (Fin n))) :=
    fun v => (Q v).image (fun p => localEdges (pathOf p.1 p.2) v)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ 2 * (M v).card := by
    intro v
    have hsub : H.incidenceFinset v ⊆ (M v).biUnion id := by
      intro e he
      rw [SimpleGraph.mem_incidenceFinset] at he
      rcases he with ⟨heE, hve⟩
      rw [hH_edgeSet, Finset.mem_coe] at heE
      rcases Finset.mem_biUnion.mp heE with ⟨p, _, hep⟩
      rw [List.mem_toFinset] at hep
      have hvp : v ∈ (pathOf p.1 p.2).support := mem_edges_toFinset_mem_support hep hve
      have hpQ : p ∈ Q v := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvp⟩
      refine Finset.mem_biUnion.mpr ⟨localEdges (pathOf p.1 p.2) v,
        Finset.mem_image_of_mem _ hpQ, ?_⟩
      simpa [localEdges] using ⟨hep, hve⟩
    have hcard_union : ((M v).biUnion id).card ≤ ∑ S ∈ M v, S.card :=
      Finset.card_biUnion_le
    have hcard_each : ∀ S ∈ M v, S.card ≤ 2 := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
      exact localEdges_card_le_two (pathOf_min p.1 p.2).1 v
    calc H.degree v = (H.incidenceFinset v).card :=
        (SimpleGraph.card_incidenceFinset_eq_degree _ _).symm
      _ ≤ ((M v).biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ S ∈ M v, S.card := hcard_union
      _ ≤ ∑ _S ∈ M v, 2 := Finset.sum_le_sum hcard_each
      _ = 2 * (M v).card := by simp [Nat.mul_comm]
  let wit : ∀ v (S : Finset (Sym2 (Fin n))), S ∈ M v → {q : Fin n × Fin n // q ∈ P'} :=
    fun v S hS => Classical.choose (Finset.mem_image.mp hS)
  have wit_mem : ∀ v S (hS : S ∈ M v), wit v S hS ∈ Q v :=
    fun v S hS => (Classical.choose_spec (Finset.mem_image.mp hS)).1
  have wit_eq : ∀ v S (hS : S ∈ M v),
      localEdges (pathOf (wit v S hS).1 (wit v S hS).2) v = S :=
    fun v S hS => (Classical.choose_spec (Finset.mem_image.mp hS)).2
  let T := (Finset.univ : Finset (Fin n)).sigma (fun v => (M v).offDiag)
  let pairSet := P'.attach.offDiag
  let mapT : {x // x ∈ T} → {q : Fin n × Fin n // q ∈ P'} × {q : Fin n × Fin n // q ∈ P'} :=
    fun ⟨⟨v, S₁, S₂⟩, hx⟩ =>
      have hx' := Finset.mem_sigma.mp hx
      have h1 : S₁ ∈ M v := (Finset.mem_offDiag.mp hx'.2).1
      have h2 : S₂ ∈ M v := (Finset.mem_offDiag.mp hx'.2).2.1
      (wit v S₁ h1, wit v S₂ h2)
  have hmap_mem : ∀ x ∈ T.attach, mapT x ∈ pairSet := by
    intro ⟨⟨v, S₁, S₂⟩, hx⟩ _
    have hx' := (Finset.mem_sigma.mp hx).2
    have h1 : S₁ ∈ M v := (Finset.mem_offDiag.mp hx').1
    have h2 : S₂ ∈ M v := (Finset.mem_offDiag.mp hx').2.1
    have hne : S₁ ≠ S₂ := (Finset.mem_offDiag.mp hx').2.2
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, ?_⟩
    intro heq
    apply hne
    have h1' : (mapT ⟨⟨v, S₁, S₂⟩, hx⟩).1 = wit v S₁ h1 := rfl
    have h2' : (mapT ⟨⟨v, S₁, S₂⟩, hx⟩).2 = wit v S₂ h2 := rfl
    have heq' : wit v S₁ h1 = wit v S₂ h2 := h1'.symm.trans (heq.trans h2')
    rw [← wit_eq v S₁ h1, ← wit_eq v S₂ h2, heq']
  have hfib_le : ∀ b ∈ pairSet, (T.attach.filter (fun x => mapT x = b)).card ≤ 2 := by
    intro ⟨p₁, p₂⟩ hb
    obtain ⟨a, b_v, hab⟩ :=
      minPaths_agree_except_two (pathOf_min p₁.1 p₁.2) (pathOf_min p₂.1 p₂.2)
    let proj : {x // x ∈ T} → Fin n := fun x => x.1.1
    have hinj : Set.InjOn proj (T.attach.filter (fun x => mapT x = (p₁, p₂))) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      rcases x with ⟨⟨vx, Sx1, Sx2⟩, hxx⟩
      rcases y with ⟨⟨vy, Sy1, Sy2⟩, hyy⟩
      dsimp only [proj] at hxy
      subst hxy
      have hx' := (Finset.mem_sigma.mp hxx).2
      have hy' := (Finset.mem_sigma.mp hyy).2
      have hx1 := (Finset.mem_offDiag.mp hx').1
      have hx2 := (Finset.mem_offDiag.mp hx').2.1
      have hy1 := (Finset.mem_offDiag.mp hy').1
      have hy2 := (Finset.mem_offDiag.mp hy').2.1
      have hmx1 : wit vx Sx1 hx1 = p₁ := (Prod.ext_iff.mp hx.2).1
      have hmx2 : wit vx Sx2 hx2 = p₂ := (Prod.ext_iff.mp hx.2).2
      have hmy1 : wit vx Sy1 hy1 = p₁ := (Prod.ext_iff.mp hy.2).1
      have hmy2 : wit vx Sy2 hy2 = p₂ := (Prod.ext_iff.mp hy.2).2
      have hS1 : Sx1 = Sy1 := by
        rw [← wit_eq vx Sx1 hx1, ← wit_eq vx Sy1 hy1, hmx1, hmy1]
      have hS2 : Sx2 = Sy2 := by
        rw [← wit_eq vx Sx2 hx2, ← wit_eq vx Sy2 hy2, hmx2, hmy2]
      subst hS1; subst hS2
      rfl
    have hsub_ab : (T.attach.filter (fun x => mapT x = (p₁, p₂))).image proj ⊆ {a, b_v} := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨⟨vx, Sx1, Sx2⟩, hxx⟩, hmem_filt, rfl⟩
      have hxx' := (Finset.mem_sigma.mp hxx).2
      have hx1 := (Finset.mem_offDiag.mp hxx').1
      have hx2 := (Finset.mem_offDiag.mp hxx').2.1
      have hne_S : Sx1 ≠ Sx2 := (Finset.mem_offDiag.mp hxx').2.2
      have hmap_eq := (Finset.mem_filter.mp hmem_filt).2
      have hm1 : wit vx Sx1 hx1 = p₁ := (Prod.ext_iff.mp hmap_eq).1
      have hm2 : wit vx Sx2 hx2 = p₂ := (Prod.ext_iff.mp hmap_eq).2
      have hv1 : vx ∈ (pathOf p₁.1 p₁.2).support := by
        have hmemQ := wit_mem vx Sx1 hx1
        rw [hm1] at hmemQ
        exact (Finset.mem_filter.mp hmemQ).2
      have hv2 : vx ∈ (pathOf p₂.1 p₂.2).support := by
        have hmemQ := wit_mem vx Sx2 hx2
        rw [hm2] at hmemQ
        exact (Finset.mem_filter.mp hmemQ).2
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have heq_loc := hab vx hv1 hv2 hnot.1 hnot.2
      apply hne_S
      rw [← wit_eq vx Sx1 hx1, ← wit_eq vx Sx2 hx2, hm1, hm2, heq_loc]
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub_ab).trans (Finset.card_le_two)
  have hT_le : T.card ≤ 2 * pairSet.card := by
    rw [← Finset.card_attach (s := T)]
    exact fiber_card_le_sum_offDiag T.attach pairSet mapT hmap_mem 2 hfib_le
  have hT_eq : T.card = ∑ v : Fin n, (M v).card * ((M v).card - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpair_le : pairSet.card ≤ P.card ^ 2 := by
    rw [Finset.offDiag_card, Finset.card_attach]
    have hsub_P : P'.card ≤ P.card := Finset.card_filter_le _ _
    calc P'.card * P'.card - P'.card ≤ P'.card * P'.card := Nat.sub_le _ _
      _ = P'.card ^ 2 := (sq _).symm
      _ ≤ P.card ^ 2 := Nat.pow_le_pow_left hsub_P 2
  have hdeg_sq_sum : ∑ v : Fin n, (H.degree v - 4) ^ 2 ≤ 8 * P.card ^ 2 := by
    calc ∑ v : Fin n, (H.degree v - 4) ^ 2
        ≤ ∑ v : Fin n, 4 * ((M v).card * ((M v).card - 1)) :=
          Finset.sum_le_sum (fun v _ => deg_sq_le_four_mul_card_offDiag _ _ (hdeg_le v))
      _ = 4 * ∑ v : Fin n, (M v).card * ((M v).card - 1) := (Finset.mul_sum _ _ _).symm
      _ = 4 * T.card := by rw [hT_eq]
      _ ≤ 4 * (2 * pairSet.card) := Nat.mul_le_mul_left 4 hT_le
      _ ≤ 4 * (2 * P.card ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 hpair_le)
      _ = 8 * P.card ^ 2 := by ring
  have hcs : (∑ v : Fin n, (H.degree v - 4)) ^ 2 ≤ (3 * n) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun v => H.degree v - 4) (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    calc (∑ v : Fin n, (H.degree v - 4)) ^ 2
        ≤ (∑ v : Fin n, (H.degree v - 4) ^ 2) * n := h1
      _ ≤ (8 * P.card ^ 2) * n := Nat.mul_le_mul_right n hdeg_sq_sum
      _ ≤ (8 * n) * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 8 hp2)
      _ ≤ 9 * n * n := by nlinarith
      _ = (3 * n) ^ 2 := by ring
  have hsum_deg4 : ∑ v : Fin n, (H.degree v - 4) ≤ 3 * n := by
    by_contra hgt
    have h1 : 3 * n + 1 ≤ ∑ v : Fin n, (H.degree v - 4) := by omega
    have h2 : (3 * n + 1) ^ 2 ≤ (∑ v : Fin n, (H.degree v - 4)) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    nlinarith
  have hsum_deg : ∑ v : Fin n, H.degree v ≤ 7 * n := by
    have hpt : ∀ v : Fin n, H.degree v ≤ (H.degree v - 4) + 4 := fun v => by omega
    calc ∑ v : Fin n, H.degree v
        ≤ ∑ v : Fin n, ((H.degree v - 4) + 4) := Finset.sum_le_sum (fun v _ => hpt v)
      _ = (∑ v : Fin n, (H.degree v - 4)) + ∑ _v : Fin n, 4 := Finset.sum_add_distrib
      _ ≤ 3 * n + 4 * n := by simp [Nat.mul_comm]; omega
      _ = 7 * n := by ring
  have hE_card : E.card ≤ 4 * n := by
    have htwice : 2 * H.edgeFinset.card = ∑ v : Fin n, H.degree v := by
      convert H.sum_degrees_eq_twice_card_edges.symm
    rw [hH_edgeFinset] at htwice
    omega
  refine ⟨H, hH_le_G, hH_dist, ?_⟩
  have hncard : H.edgeSet.ncard = E.card := by
    rw [hH_edgeSet, Set.ncard_coe_finset]
  rw [hncard]
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (P.card : ℝ) ^ ((2 : ℝ) / 3) := by
    positivity
  have hcast : (E.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hE_card
  nlinarith

end CSBROUT0003Proof

theorem BR.solution :
    Boundless.Problems.Curated.DistancePreserverConjecture.FewPairs :=
  ⟨4, CSBROUT0003Proof.fewPairs_bound⟩

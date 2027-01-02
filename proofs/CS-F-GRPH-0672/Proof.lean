import Boundless.Problems.Curated.SizeIndependentFaultTolerantReachabilitySubg
import Mathlib

namespace BRScratch
open Boundless.Problems.Curated.TC1383

/-- edge set (ordered pairs `a < b`) of a graph -/
def ES {n : Nat} (H : Graph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ H p.1 p.2 = true)

theorem edgeCount_eq {n : Nat} (H : Graph n) : edgeCount H = (ES H).card := by
  let L : List (Fin n × Fin n) := (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => decide (u.val < v.val) && H u v)).map (fun v => (u, v)))
  have hlen : edgeCount H = L.length := by
    unfold edgeCount
    simp only [L, List.length_flatMap, List.length_map]
  have hnd : L.Nodup := by
    simp only [L]
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · exact List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ((List.nodup_finRange n).filter _)
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
      intro a b _ _ hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp hq
      simp only [List.mem_map] at hp hq
      obtain ⟨x, _, rfl⟩ := hp
      obtain ⟨y, _, hy⟩ := hq
      exact hab (Prod.mk.inj hy).1.symm
  have hset : L.toFinset = ES H := by
    ext ⟨a, b⟩
    simp only [L, ES, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true,
      decide_eq_true_eq, Fin.lt_def]
    constructor <;> intro h <;> aesop
  rw [hlen, ← hset, List.toFinset_card_of_nodup hnd]


theorem reach_mono {n : Nat} {G F G' F' : Graph n} {u v : Fin n}
    (h : ReachAvoidingEdges G F u v)
    (hm : ∀ a b, G a b = true → F a b = false → G' a b = true ∧ F' a b = false) :
    ReachAvoidingEdges G' F' u v := by
  induction h with
  | refl u => exact .refl u
  | step u v w h1 h2 _ ih => exact .step u v w (hm u v h1 h2).1 (hm u v h1 h2).2 ih

def IsWalk {n : Nat} (G : Graph n) (u v : Fin n) (m : Nat) (w : Nat → Fin n) : Prop :=
  w 0 = u ∧ w m = v ∧ ∀ i < m, G (w i) (w (i+1)) = true

theorem reach_walk {n : Nat} {G F : Graph n} {u v : Fin n}
    (h : ReachAvoidingEdges G F u v) : ∃ m w, IsWalk G u v m w := by
  induction h with
  | refl u => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | step u v w h1 _ _ ih =>
    obtain ⟨m, f, h0, hm, hs⟩ := ih
    refine ⟨m+1, fun t => if t = 0 then u else f (t-1), by simp, by simp [hm], ?_⟩
    intro i hi
    rcases i with _ | i
    · simp [h0, h1]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hs i (by omega)

theorem shortcut_eq {n : Nat} {G : Graph n} {u v : Fin n} {m : Nat} {w : Nat → Fin n}
    (hw : IsWalk G u v m w) {i j : Nat} (hij : i < j) (hj : j ≤ m) (he : w i = w j) :
    IsWalk G u v (m - (j - i)) (fun t => if t ≤ i then w t else w (t + (j - i))) := by
  obtain ⟨h0, hm, hs⟩ := hw
  refine ⟨by simp [h0], ?_, ?_⟩
  · by_cases hc : m - (j - i) ≤ i
    · simp only [hc, ↓reduceIte]
      have e1 : m - (j-i) = i := by omega
      have e2 : j = m := by omega
      rw [e1, he, e2, hm]
    · simp only [hc, ↓reduceIte]
      have : m - (j - i) + (j - i) = m := by omega
      rw [this, hm]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · have h2 : t ≤ i := by omega
      simp only [h1, h2, ↓reduceIte]; exact hs t (by omega)
    · by_cases h2 : t ≤ i
      · have ht' : t = i := by omega
        subst ht'
        simp only [h1, h2, ↓reduceIte, ↓reduceIte]
        rw [he]
        have : t + 1 + (j - t) = j + 1 := by omega
        rw [this]; exact hs j (by omega)
      · simp only [h1, h2, ↓reduceIte]
        have : t + 1 + (j - i) = t + (j - i) + 1 := by omega
        rw [this]; exact hs _ (by omega)

theorem shortcut_adj {n : Nat} {G : Graph n} {u v : Fin n} {m : Nat} {w : Nat → Fin n}
    (hw : IsWalk G u v m w) {i j : Nat} (hij : i + 1 < j) (hj : j ≤ m)
    (he : G (w i) (w j) = true) :
    IsWalk G u v (m - (j - i - 1)) (fun t => if t ≤ i then w t else w (t + (j - i - 1))) := by
  obtain ⟨h0, hm, hs⟩ := hw
  refine ⟨by simp [h0], ?_, ?_⟩
  · have hc : ¬ m - (j - i - 1) ≤ i := by omega
    simp only [hc, ↓reduceIte]
    have : m - (j - i - 1) + (j - i - 1) = m := by omega
    rw [this, hm]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · have h2 : t ≤ i := by omega
      simp only [h1, h2, ↓reduceIte]; exact hs t (by omega)
    · by_cases h2 : t ≤ i
      · have ht' : t = i := by omega
        subst ht'
        simp only [h1, h2, ↓reduceIte, ↓reduceIte]
        have : t + 1 + (j - t - 1) = j := by omega
        rw [this]; exact he
      · simp only [h1, h2, ↓reduceIte]
        have : t + 1 + (j - i - 1) = t + (j - i - 1) + 1 := by omega
        rw [this]; exact hs _ (by omega)

theorem short_walk {n : Nat} {G : Graph n} (hG : Simple G) {α : Nat}
    (hα : ¬ HasInducedPath G α) {u v : Fin n}
    (h : ∃ m w, IsWalk G u v m w) : ∃ m w, IsWalk G u v m w ∧ m < α := by
  classical
  obtain ⟨w, hw⟩ := Nat.find_spec h
  have hmin : ∀ m' < Nat.find h, ¬ ∃ w, IsWalk G u v m' w := fun m' hm' => Nat.find_min h hm'
  refine ⟨Nat.find h, w, hw, ?_⟩
  by_contra hcon'
  have hcon : α ≤ Nat.find h := Nat.le_of_not_lt hcon'
  apply hα
  have hinj : ∀ i j, i < j → j ≤ Nat.find h → w i ≠ w j := by
    intro i j hij hj he
    exact hmin _ (by omega) ⟨_, shortcut_eq hw hij hj he⟩
  have hchord : ∀ i j, i + 1 < j → j ≤ Nat.find h → G (w i) (w j) = false := by
    intro i j hij hj
    by_contra hc
    exact hmin _ (by omega) ⟨_, shortcut_adj hw hij hj (by simpa using hc)⟩
  refine ⟨fun i => w i.val, ?_, ?_⟩
  · intro i j hne he
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
    · exact hinj _ _ h1 (by omega) he
    · exact hinj _ _ h1 (by omega) he.symm
  · intro i j
    constructor
    · intro hg
      by_contra hn
      rcases lt_trichotomy i.val j.val with h1 | h1 | h1
      · have := hchord i.val j.val (by omega) (by omega)
        rw [this] at hg; exact absurd hg (by simp)
      · have : i = j := Fin.ext h1
        subst this
        rw [hG.1] at hg; exact absurd hg (by simp)
      · have := hchord j.val i.val (by omega) (by omega)
        rw [hG.2, this] at hg; exact absurd hg (by simp)
    · rintro (h1 | h1)
      · have := hw.2.2 i.val (by omega)
        simp only
        rw [← h1]; exact this
      · have := hw.2.2 j.val (by omega)
        simp only
        rw [hG.2, ← h1]; exact this

def toG {n : Nat} (E : Finset (Fin n × Fin n)) : Graph n :=
  fun a b => decide ((a, b) ∈ E ∨ (b, a) ∈ E)

theorem walk_edges {n : Nat} {G : Graph n} {u v : Fin n} {m : Nat} {w : Nat → Fin n}
    (hw : IsWalk G u v m w) :
    (∀ p ∈ (Finset.range m).image (fun i => (w i, w (i+1))), G p.1 p.2 = true) ∧
    ((Finset.range m).image (fun i => (w i, w (i+1)))).card ≤ m ∧
    ReachAvoidingEdges (toG ((Finset.range m).image (fun i => (w i, w (i+1)))))
      (fun _ _ => false) u v := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hw.2.2 i hi
  · exact Finset.card_image_le.trans (by simp)
  · have key : ∀ d t, t + d = m → ReachAvoidingEdges
        (toG ((Finset.range m).image (fun i => (w i, w (i+1))))) (fun _ _ => false) (w t) v := by
      intro d
      induction d with
      | zero =>
        intro t ht
        rw [show t = m by omega, hw.2.1]
        exact .refl _
      | succ d ih =>
        intro t ht
        refine .step _ (w (t+1)) _ ?_ rfl (ih (t+1) (by omega))
        simp only [toG, decide_eq_true_eq]
        left
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨t, by omega, rfl⟩
    have := key m 0 (by omega)
    rwa [hw.1] at this

/-- Lemma SP. -/
theorem short_path {n : Nat} {G : Graph n} (hG : Simple G) {α : Nat}
    (hα : ¬ HasInducedPath G α) {u v : Fin n} {F : Graph n}
    (h : ReachAvoidingEdges G F u v) :
    ∃ P : Finset (Fin n × Fin n), (∀ p ∈ P, G p.1 p.2 = true) ∧ P.card ≤ α ∧
      ReachAvoidingEdges (toG P) (fun _ _ => false) u v := by
  obtain ⟨m, w, hw, hm⟩ := short_walk hG hα (reach_walk h)
  obtain ⟨h1, h2, h3⟩ := walk_edges hw
  exact ⟨_, h1, by omega, h3⟩

def delE {n : Nat} (G : Graph n) (a b : Fin n) : Graph n :=
  fun x y => G x y && !(decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))

theorem simple_delE {n : Nat} {G : Graph n} (hG : Simple G) (a b : Fin n) :
    Simple (delE G a b) := by
  refine ⟨fun v => by simp [delE, hG.1], fun x y => ?_⟩
  simp only [delE]
  rw [hG.2 x y]
  have : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by tauto
  simp only [this]

theorem delE_free {n : Nat} {G : Graph n} {α : Nat} (hα : ¬ HasInducedPath G α) (a b : Fin n) :
    ¬ HasInducedPath (delE G a b) (α + α) := by
  rintro ⟨q, hinj, hind⟩
  apply hα
  by_cases hfirst : (∃ i : Fin (α+α), i.val < α ∧ q i = a) ∧ (∃ i : Fin (α+α), i.val < α ∧ q i = b)
  · obtain ⟨⟨ia, hia, hqa⟩, _⟩ := hfirst
    have hna : ∀ k : Fin α, q ⟨k.val + α, by omega⟩ ≠ a := by
      intro k hk
      rw [← hqa] at hk
      refine hinj _ _ ?_ hk
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    refine ⟨fun i => q ⟨i.val + α, by omega⟩, ?_, ?_⟩
    · intro i j hne h
      apply hinj _ _ _ h
      intro h'
      apply hne
      have := congrArg Fin.val h'
      simp at this
      exact Fin.ext this
    · intro i j
      have key := hind ⟨i.val + α, by omega⟩ ⟨j.val + α, by omega⟩
      have hG : delE G a b (q ⟨i.val + α, by omega⟩) (q ⟨j.val + α, by omega⟩)
          = G (q ⟨i.val + α, by omega⟩) (q ⟨j.val + α, by omega⟩) := by
        simp [delE, hna i, hna j]
      simp only
      rw [← hG, key]
      simp only
      constructor <;> intro h <;> omega
  · refine ⟨fun i => q ⟨i.val, by omega⟩, ?_, ?_⟩
    · intro i j hne h
      apply hinj _ _ _ h
      intro h'
      apply hne
      have := congrArg Fin.val h'
      simp at this
      exact Fin.ext this
    · intro i j
      have key := hind ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      have hG : delE G a b (q ⟨i.val, by omega⟩) (q ⟨j.val, by omega⟩)
          = G (q ⟨i.val, by omega⟩) (q ⟨j.val, by omega⟩) := by
        simp only [delE]
        have : ¬ ((q ⟨i.val, by omega⟩ = a ∧ q ⟨j.val, by omega⟩ = b) ∨
            (q ⟨i.val, by omega⟩ = b ∧ q ⟨j.val, by omega⟩ = a)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hfirst ⟨⟨⟨i.val, by omega⟩, i.isLt, h1⟩, ⟨⟨j.val, by omega⟩, j.isLt, h2⟩⟩
          · exact hfirst ⟨⟨⟨j.val, by omega⟩, j.isLt, h2⟩, ⟨⟨i.val, by omega⟩, i.isLt, h1⟩⟩
        simp [this]
      simp only
      rw [← hG, key]


theorem base_set {n : Nat} {G : Graph n} (hG : Simple G) {α : Nat}
    (hα : ¬ HasInducedPath G α) (S : Fin n → Bool) :
    ∃ E0 : Finset (Fin n × Fin n), (∀ p ∈ E0, G p.1 p.2 = true) ∧
      E0.card ≤ (Finset.univ.filter (fun x => S x = true)).card *
        (Finset.univ.filter (fun x => S x = true)).card * α ∧
      ∀ u v, S u = true → S v = true → ReachAvoidingEdges G (fun _ _ => false) u v →
        ReachAvoidingEdges (toG E0) (fun _ _ => false) u v := by
  classical
  let T := Finset.univ.filter (fun x => S x = true)
  let P : Fin n × Fin n → Finset (Fin n × Fin n) := fun q =>
    if h : ReachAvoidingEdges G (fun _ _ => false) q.1 q.2 then
      Classical.choose (short_path hG hα h) else ∅
  have hP : ∀ q, (∀ p ∈ P q, G p.1 p.2 = true) ∧ (P q).card ≤ α := by
    intro q
    by_cases h : ReachAvoidingEdges G (fun _ _ => false) q.1 q.2
    · have := Classical.choose_spec (short_path hG hα h)
      simp only [P, h, ↓reduceDIte]
      exact ⟨this.1, this.2.1⟩
    · simp only [P, h, ↓reduceDIte]
      simp
  have hPr : ∀ u v, ReachAvoidingEdges G (fun _ _ => false) u v →
      ReachAvoidingEdges (toG (P (u, v))) (fun _ _ => false) u v := by
    intro u v h
    have hspec := Classical.choose_spec (short_path hG hα h)
    have e : P (u, v) = Classical.choose (short_path hG hα h) := by simp only [P, h, ↓reduceDIte]
    rw [e]
    exact hspec.2.2
  refine ⟨(T ×ˢ T).biUnion P, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨q, _, hq⟩ := hp
    exact (hP q).1 p hq
  · calc ((T ×ˢ T).biUnion P).card ≤ ∑ q ∈ T ×ˢ T, (P q).card := Finset.card_biUnion_le
      _ ≤ ∑ q ∈ T ×ˢ T, α := Finset.sum_le_sum (fun q _ => (hP q).2)
      _ = T.card * T.card * α := by simp [Finset.card_product]
  · intro u v hu hv h
    have hsub : P (u, v) ⊆ (T ×ˢ T).biUnion P :=
      Finset.subset_biUnion_of_mem P (by simp [T, hu, hv])
    refine reach_mono (hPr u v h) ?_
    intro a b hab _
    refine ⟨?_, rfl⟩
    simp only [toG, decide_eq_true_eq] at hab ⊢
    rcases hab with h1 | h1
    · exact Or.inl (hsub h1)
    · exact Or.inr (hsub h1)

def gB : Nat → Nat → Nat → Nat
  | α, 0, s => s * s * α
  | α, k+1, s => s * s * α + s * s * α * gB (α + α) k s

theorem delE_true {n : Nat} {G : Graph n} {a b x y : Fin n} (h : delE G a b x y = true) :
    G x y = true ∧ ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  simp only [delE, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h

theorem edge_count_lt {n : Nat} {F : Graph n} (hF : Simple F) {a b : Fin n}
    (hab : F a b = true) : edgeCount (delE F a b) < edgeCount F := by
  rw [edgeCount_eq, edgeCount_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · have hne : a ≠ b := by
      intro h; subst h; rw [hF.1] at hab; exact absurd hab (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(a, b), ?_, ?_⟩
      · simp [ES, h, hab]
      · simp [ES, delE]
    · refine ⟨(b, a), ?_, ?_⟩
      · simp [ES, h, hF.2 b a, hab]
      · simp [ES, delE]
  · intro p hp
    simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and, delE, Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

theorem case_miss {n : Nat} {G : Graph n} {S : Fin n → Bool} {E0 E : Finset (Fin n × Fin n)}
    (hsub : E0 ⊆ E)
    (hE0 : ∀ u v, S u = true → S v = true → ReachAvoidingEdges G (fun _ _ => false) u v →
        ReachAvoidingEdges (toG E0) (fun _ _ => false) u v)
    {F : Graph n} (hF : Simple F) (hmiss : ∀ p ∈ E0, F p.1 p.2 = false) {u v : Fin n}
    (hu : S u = true) (hv : S v = true) (h : ReachAvoidingEdges G F u v) :
    ReachAvoidingEdges (toG E) F u v := by
  have h0 : ReachAvoidingEdges G (fun _ _ => false) u v :=
    reach_mono h (fun a b h1 _ => ⟨h1, rfl⟩)
  refine reach_mono (hE0 u v hu hv h0) ?_
  intro a b hab _
  simp only [toG, decide_eq_true_eq] at hab
  constructor
  · simp only [toG, decide_eq_true_eq]
    rcases hab with h1 | h1
    · exact Or.inl (hsub h1)
    · exact Or.inr (hsub h1)
  · rcases hab with h1 | h1
    · exact hmiss _ h1
    · rw [hF.2]; exact hmiss _ h1

theorem case_hit {n : Nat} {G : Graph n} {S : Fin n → Bool} {Ee E : Finset (Fin n × Fin n)}
    (hsub : Ee ⊆ E) {a b : Fin n} {F : Graph n}
    (hEee : ∀ p ∈ Ee, delE G a b p.1 p.2 = true)
    (hEe : ∀ u v, S u = true → S v = true →
      ReachAvoidingEdges (delE G a b) (delE F a b) u v →
      ReachAvoidingEdges (toG Ee) (delE F a b) u v)
    (hF : Simple F) (hab : F a b = true) {u v : Fin n}
    (hu : S u = true) (hv : S v = true) (h : ReachAvoidingEdges G F u v) :
    ReachAvoidingEdges (toG E) F u v := by
  have h1 : ReachAvoidingEdges (delE G a b) (delE F a b) u v := by
    refine reach_mono h ?_
    intro x y hxy hFxy
    have hn : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hab] at hFxy; exact absurd hFxy (by simp)
      · rw [hF.2, hab] at hFxy; exact absurd hFxy (by simp)
    constructor
    · simp [delE, hxy, hn]
    · simp [delE, hFxy]
  refine reach_mono (hEe u v hu hv h1) ?_
  intro x y hxy hFxy
  simp only [toG, decide_eq_true_eq] at hxy
  have hn : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rcases hxy with h2 | h2
    · exact (delE_true (hEee _ h2)).2
    · have := (delE_true (hEee _ h2)).2
      intro hc; apply this; tauto
  constructor
  · simp only [toG, decide_eq_true_eq]
    rcases hxy with h2 | h2
    · exact Or.inl (hsub h2)
    · exact Or.inr (hsub h2)
  · simpa [delE, hn] using hFxy

theorem main (k : Nat) : ∀ (α n : Nat) (G : Graph n) (S : Fin n → Bool), Simple G →
    ¬ HasInducedPath G α →
    ∃ E : Finset (Fin n × Fin n), (∀ p ∈ E, G p.1 p.2 = true) ∧
      E.card ≤ gB α k (Finset.univ.filter (fun x => S x = true)).card ∧
      ∀ F : Graph n, Simple F → edgeCount F ≤ k → ∀ u v, S u = true → S v = true →
        ReachAvoidingEdges G F u v → ReachAvoidingEdges (toG E) F u v := by
  induction k with
  | zero =>
    intro α n G S hG hα
    obtain ⟨E0, hE0e, hE0c, hE0⟩ := base_set hG hα S
    refine ⟨E0, hE0e, by simpa [gB] using hE0c, ?_⟩
    intro F hF hk u v hu hv h
    by_cases hhit : ∃ p ∈ E0, F p.1 p.2 = true
    · obtain ⟨p, _, hFp'⟩ := hhit
      have := edge_count_lt hF hFp'
      omega
    · have hmiss : ∀ p ∈ E0, F p.1 p.2 = false := by
        intro p hp
        cases hc : F p.1 p.2
        · rfl
        · exact absurd ⟨p, hp, hc⟩ hhit
      exact case_miss (subset_refl _) hE0 hF hmiss hu hv h
  | succ k ih =>
    intro α n G S hG hα
    obtain ⟨E0, hE0e, hE0c, hE0⟩ := base_set hG hα S
    have hsub := fun p : Fin n × Fin n =>
      ih (α + α) n (delE G p.1 p.2) S (simple_delE hG _ _) (delE_free hα _ _)
    choose Ee hEee hEec hEe using hsub
    refine ⟨E0 ∪ E0.biUnion Ee, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hE0e p h
      · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.1 h
        exact (delE_true (hEee q p hq)).1
    · have h2 : (E0.biUnion Ee).card ≤ E0.card *
          gB (α + α) k (Finset.univ.filter (fun x => S x = true)).card :=
        Finset.card_biUnion_le_card_mul E0 Ee _ (fun p _ => hEec p)
      have h3 := Nat.mul_le_mul_right
        (gB (α + α) k (Finset.univ.filter (fun x => S x = true)).card) hE0c
      have h1 := Finset.card_union_le E0 (E0.biUnion Ee)
      simp only [gB]
      omega
    · intro F hF hk u v hu hv h
      by_cases hhit : ∃ p ∈ E0, F p.1 p.2 = true
      · obtain ⟨p, hp, hFp'⟩ := hhit
        have hlt := edge_count_lt hF hFp'
        have hsubE : Ee p ⊆ E0 ∪ E0.biUnion Ee :=
          (Finset.subset_biUnion_of_mem Ee hp).trans Finset.subset_union_right
        exact case_hit hsubE (hEee p)
          (hEe p (delE F p.1 p.2) (simple_delE hF _ _) (by omega)) hF hFp' hu hv h
      · have hmiss : ∀ p ∈ E0, F p.1 p.2 = false := by
          intro p hp
          cases hc : F p.1 p.2
          · rfl
          · exact absurd ⟨p, hp, hc⟩ hhit
        exact case_miss Finset.subset_union_left hE0 hF hmiss hu hv h

theorem vertCard_eq {n : Nat} (S : Fin n → Bool) :
    vertCard S = (Finset.univ.filter (fun x => S x = true)).card := by
  unfold vertCard
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext x
  simp

theorem edgeCount_toG_le {n : Nat} (E : Finset (Fin n × Fin n)) :
    edgeCount (toG E) ≤ E.card := by
  rw [edgeCount_eq]
  have hsub : ES (toG E) ⊆ E.image (fun p => (min p.1 p.2, max p.1 p.2)) := by
    rintro ⟨a, b⟩ hp
    simp only [ES, toG, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
    rw [Finset.mem_image]
    rcases hp with ⟨hlt, h | h⟩
    · exact ⟨(a, b), h, by simp [min_eq_left hlt.le, max_eq_right hlt.le]⟩
    · exact ⟨(b, a), h, by simp [min_eq_right hlt.le, max_eq_left hlt.le]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end BRScratch

open Boundless.Problems.Curated.TC1383 in
theorem BR.solution : tc1383_ftr_size_independent_p_alpha_free := by
  intro alpha _
  refine ⟨BRScratch.gB alpha, ?_⟩
  intro n k G S hG hα
  obtain ⟨E, hEe, hEc, hE⟩ := BRScratch.main k alpha n G S hG hα
  refine ⟨BRScratch.toG E, ⟨?_, ⟨fun v => ?_, fun u v => ?_⟩, hE⟩, ?_⟩
  · intro u v huv
    simp only [BRScratch.toG, decide_eq_true_eq] at huv
    rcases huv with h | h
    · exact hEe _ h
    · rw [hG.2]; exact hEe _ h
  · simp only [BRScratch.toG, or_self, decide_eq_false_iff_not]
    intro h
    exact absurd (hEe _ h) (by simp [hG.1])
  · exact (decide_eq_decide).2 or_comm
  · rw [BRScratch.vertCard_eq]
    exact (BRScratch.edgeCount_toG_le E).trans hEc

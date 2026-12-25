import Boundless.Problems.Reserve.UnitDistanceOrder

namespace UnitDistanceUpperProof

open Classical Finset

private abbrev Pt := ℝ × ℝ

private def distSq (p q : Pt) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private noncomputable def uArc (c : Pt) (x : ℝ) : ℝ :=
  c.2 + Real.sqrt (1 - (x - c.1) ^ 2)

private lemma continuous_uArc (c : Pt) : Continuous (uArc c) := by
  unfold uArc
  fun_prop

private lemma sqrt_one_sub_sq_strictConcave {a b l : ℝ}
    (ha1 : -1 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hl0 : 0 < l) (hl1 : l < 1) :
    l * Real.sqrt (1 - a ^ 2) + (1 - l) * Real.sqrt (1 - b ^ 2) <
      Real.sqrt (1 - (l * a + (1 - l) * b) ^ 2) := by
  have ha_sq : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hb_sq : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1m : 0 < 1 - l := by linarith
  have hprod_lt : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) < 1 - a * b := by
    have hnn : 0 ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by positivity
    have hrhs : 0 ≤ 1 - a * b := by nlinarith
    have hsq : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) ^ 2 < (1 - a * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_sq, Real.sq_sqrt hb_sq]
      nlinarith
    nlinarith [sq_nonneg (1 - a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2))]
  have hlhs_nn : 0 ≤ l * Real.sqrt (1 - a ^ 2) + (1 - l) * Real.sqrt (1 - b ^ 2) := by positivity
  have h2l : 0 < 2 * l * (1 - l) := by positivity
  have hmul_lt : 2 * l * (1 - l) * (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) <
      2 * l * (1 - l) * (1 - a * b) := mul_lt_mul_of_pos_left hprod_lt h2l
  have hsq_lt : (l * Real.sqrt (1 - a ^ 2) + (1 - l) * Real.sqrt (1 - b ^ 2)) ^ 2 <
      1 - (l * a + (1 - l) * b) ^ 2 := by
    have h1 : (l * Real.sqrt (1 - a ^ 2) + (1 - l) * Real.sqrt (1 - b ^ 2)) ^ 2 =
        l ^ 2 * (1 - a ^ 2) + (1 - l) ^ 2 * (1 - b ^ 2) +
          2 * l * (1 - l) * (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) := by
      ring_nf
      rw [Real.sq_sqrt ha_sq, Real.sq_sqrt hb_sq]
      ring
    have h2 : 1 - (l * a + (1 - l) * b) ^ 2 =
        l ^ 2 * (1 - a ^ 2) + (1 - l) ^ 2 * (1 - b ^ 2) + 2 * l * (1 - l) * (1 - a * b) := by
      ring
    linarith
  have hroot : Real.sqrt ((l * Real.sqrt (1 - a ^ 2) + (1 - l) * Real.sqrt (1 - b ^ 2)) ^ 2) <
      Real.sqrt (1 - (l * a + (1 - l) * b) ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rwa [Real.sqrt_sq hlhs_nn] at hroot

private lemma upper_semicircle_diff_strictAnti {a₁ b₁ x₁ x₂ : ℝ}
    (hab : a₁ < b₁) (hx : x₁ < x₂)
    (ha2 : x₂ - a₁ ≤ 1) (hb1 : -1 ≤ x₁ - b₁) :
    Real.sqrt (1 - (x₂ - a₁) ^ 2) - Real.sqrt (1 - (x₂ - b₁) ^ 2) <
      Real.sqrt (1 - (x₁ - a₁) ^ 2) - Real.sqrt (1 - (x₁ - b₁) ^ 2) := by
  let u₁ := x₁ - b₁
  let v₁ := x₁ - a₁
  let u₂ := x₂ - b₁
  let v₂ := x₂ - a₁
  let h := b₁ - a₁
  let d := x₂ - x₁
  have hh : 0 < h := by linarith
  have hd : 0 < d := by linarith
  let θ := h / (h + d)
  have hθ0 : 0 < θ := div_pos hh (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have huv : u₁ < v₂ := by dsimp [u₁, v₂]; linarith
  have hv1_eq : v₁ = (1 - θ) * u₁ + θ * v₂ := by
    dsimp [u₁, v₁, v₂, θ, h, d]
    field_simp [show b₁ - a₁ + (x₂ - x₁) ≠ 0 by linarith]
    ring
  have hu2_eq : u₂ = θ * u₁ + (1 - θ) * v₂ := by
    dsimp [u₁, u₂, v₂, θ, h, d]
    field_simp [show b₁ - a₁ + (x₂ - x₁) ≠ 0 by linarith]
    ring
  have h1 := sqrt_one_sub_sq_strictConcave hb1 huv ha2 (show 0 < 1 - θ by linarith)
    (show 1 - θ < 1 by linarith)
  have h2 := sqrt_one_sub_sq_strictConcave hb1 huv ha2 hθ0 hθ1
  rw [show 1 - (1 - θ) = θ by ring, ← hv1_eq] at h1
  rw [← hu2_eq] at h2
  dsimp [u₁, v₁, u₂, v₂] at h1 h2
  linarith

private lemma upper_semicircle_at_most_one_inter {c₁ c₂ : Pt} (hne : c₁ ≠ c₂)
    {x₁ x₂ : ℝ}
    (h1a : -1 ≤ x₁ - c₁.1) (h1b : x₁ - c₁.1 ≤ 1)
    (h2a : -1 ≤ x₂ - c₁.1) (h2b : x₂ - c₁.1 ≤ 1)
    (h3a : -1 ≤ x₁ - c₂.1) (h3b : x₁ - c₂.1 ≤ 1)
    (h4a : -1 ≤ x₂ - c₂.1) (h4b : x₂ - c₂.1 ≤ 1)
    (heq1 : uArc c₁ x₁ = uArc c₂ x₁) (heq2 : uArc c₁ x₂ = uArc c₂ x₂) : x₁ = x₂ := by
  by_contra hne_x
  rcases lt_or_gt_of_ne hne_x with hx | hx
  · rcases lt_trichotomy c₁.1 c₂.1 with hc | hc | hc
    · have hlt := upper_semicircle_diff_strictAnti hc hx h2b h3a
      unfold uArc at heq1 heq2
      linarith
    · have hc2 : c₁.2 ≠ c₂.2 := fun h2 => hne (Prod.ext hc h2)
      unfold uArc at heq1
      rw [hc] at heq1
      exact hc2 (by linarith)
    · have hlt := upper_semicircle_diff_strictAnti hc hx h4b h1a
      unfold uArc at heq1 heq2
      linarith
  · rcases lt_trichotomy c₁.1 c₂.1 with hc | hc | hc
    · have hlt := upper_semicircle_diff_strictAnti hc hx h1b h4a
      unfold uArc at heq1 heq2
      linarith
    · have hc2 : c₁.2 ≠ c₂.2 := fun h2 => hne (Prod.ext hc h2)
      unfold uArc at heq1
      rw [hc] at heq1
      exact hc2 (by linarith)
    · have hlt := upper_semicircle_diff_strictAnti hc hx h3b h2a
      unfold uArc at heq1 heq2
      linarith

private lemma uArc_eq_of_unit_upper {c p : Pt} (hd : distSq c p = 1) (hy : c.2 < p.2) :
    -1 ≤ p.1 - c.1 ∧ p.1 - c.1 ≤ 1 ∧ uArc c p.1 = p.2 := by
  unfold distSq at hd
  have hsq : (p.2 - c.2) ^ 2 = 1 - (p.1 - c.1) ^ 2 := by nlinarith
  have h1 : (p.1 - c.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.2 - c.2)]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold uArc
  rw [← hsq, Real.sqrt_sq (by linarith)]
  ring

private lemma finite_quad_roots {a b c : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ({t : ℝ | a * t ^ 2 + b * t + c = 0}).Finite := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by tauto
      have : {t : ℝ | 0 * t ^ 2 + 0 * t + c = 0} = ∅ := by ext t; simp [hc]
      rw [this]; exact Set.finite_empty
    · have hsub : {t : ℝ | 0 * t ^ 2 + b * t + c = 0} ⊆ {-c / b} := by
        intro t ht
        change 0 * t ^ 2 + b * t + c = 0 at ht
        simp only [Set.mem_singleton_iff]
        field_simp [hb]
        linarith
      exact (Set.finite_singleton _).subset hsub
  · let r1 := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    let r2 := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    have hsub : {t : ℝ | a * t ^ 2 + b * t + c = 0} ⊆ {r1, r2} := by
      intro t ht
      change a * t ^ 2 + b * t + c = 0 at ht
      have hdisc : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by
        have hmul : 4 * a * (a * t ^ 2 + b * t + c) = 0 := by rw [ht, mul_zero]
        linarith [show (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) =
          4 * a * (a * t ^ 2 + b * t + c) by ring]
      have hnn : 0 ≤ b ^ 2 - 4 * a * c := by rw [← hdisc]; exact sq_nonneg _
      have hsq : (2 * a * t + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
        rw [Real.sq_sqrt hnn, hdisc]
      have hor := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hor with h | h
      · left; dsimp [r1]; field_simp [ha]; linarith
      · right; dsimp [r2]; field_simp [ha]; linarith
    exact ((Set.finite_singleton r2).insert r1).subset hsub

private lemma exists_good_rotation {n : ℕ} (P : Fin n → Pt) (hinj : Function.Injective P) :
    ∃ (c s : ℝ), c ^ 2 + s ^ 2 = 1 ∧
      let Q : Fin n → Pt := fun i => (c * (P i).1 - s * (P i).2, s * (P i).1 + c * (P i).2)
      (∀ i j, i ≠ j → (Q i).1 ≠ (Q j).1) ∧ (∀ i j, i ≠ j → (Q i).2 ≠ (Q j).2) := by
  let badX (p : Fin n × Fin n) : Set ℝ :=
    {t : ℝ | (1 - t ^ 2) * ((P p.1).1 - (P p.2).1) - 2 * t * ((P p.1).2 - (P p.2).2) = 0}
  let badY (p : Fin n × Fin n) : Set ℝ :=
    {t : ℝ | 2 * t * ((P p.1).1 - (P p.2).1) + (1 - t ^ 2) * ((P p.1).2 - (P p.2).2) = 0}
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hfin_all : (⋃ p ∈ pairs, badX p ∪ badY p).Finite := by
    refine Set.Finite.biUnion pairs.finite_toSet (fun p hp => ?_)
    have hne_idx : p.1 ≠ p.2 := (mem_filter.1 hp).2
    have hne_pt : P p.1 ≠ P p.2 := fun h => hne_idx (hinj h)
    have hne_d : (P p.1).1 - (P p.2).1 ≠ 0 ∨ (P p.1).2 - (P p.2).2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_pt (Prod.ext (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2))
    refine Set.Finite.union ?_ ?_
    · have heq : badX p = {t : ℝ | (-((P p.1).1 - (P p.2).1)) * t ^ 2 +
          (-2 * ((P p.1).2 - (P p.2).2)) * t + ((P p.1).1 - (P p.2).1) = 0} := by
        ext t
        change (1 - t ^ 2) * ((P p.1).1 - (P p.2).1) - 2 * t * ((P p.1).2 - (P p.2).2) = 0 ↔
          (-((P p.1).1 - (P p.2).1)) * t ^ 2 + (-2 * ((P p.1).2 - (P p.2).2)) * t +
            ((P p.1).1 - (P p.2).1) = 0
        constructor <;> intro h <;> linarith
      rw [heq]
      refine finite_quad_roots ?_
      rcases hne_d with h1 | h2
      · exact Or.inl (neg_ne_zero.2 h1)
      · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) h2))
    · have heq : badY p = {t : ℝ | (-((P p.1).2 - (P p.2).2)) * t ^ 2 +
          (2 * ((P p.1).1 - (P p.2).1)) * t + ((P p.1).2 - (P p.2).2) = 0} := by
        ext t
        change 2 * t * ((P p.1).1 - (P p.2).1) + (1 - t ^ 2) * ((P p.1).2 - (P p.2).2) = 0 ↔
          (-((P p.1).2 - (P p.2).2)) * t ^ 2 + (2 * ((P p.1).1 - (P p.2).1)) * t +
            ((P p.1).2 - (P p.2).2) = 0
        constructor <;> intro h <;> linarith
      rw [heq]
      refine finite_quad_roots ?_
      rcases hne_d with h1 | h2
      · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) h1))
      · exact Or.inl (neg_ne_zero.2 h2)
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin_all).nonempty
  have ht_not : t ∉ ⋃ p ∈ pairs, badX p ∪ badY p := ht.2
  let d := 1 + t ^ 2
  have hd : 0 < d := by positivity
  let c := (1 - t ^ 2) / d
  let s := 2 * t / d
  refine ⟨c, s, ?_, ?_, ?_⟩
  · dsimp [c, s, d]
    field_simp [ne_of_gt hd]
    ring
  · intro i j hij heq
    have hmem : (i, j) ∈ pairs := mem_filter.2 ⟨mem_univ _, hij⟩
    have hnot : t ∉ badX (i, j) := fun h => ht_not (Set.mem_biUnion hmem (Or.inl h))
    apply hnot
    change (1 - t ^ 2) * ((P i).1 - (P j).1) - 2 * t * ((P i).2 - (P j).2) = 0
    have hsub0 : (c * (P i).1 - s * (P i).2) - (c * (P j).1 - s * (P j).2) = 0 :=
      sub_eq_zero.2 heq
    have hmul : d * ((c * (P i).1 - s * (P i).2) - (c * (P j).1 - s * (P j).2)) = 0 := by
      rw [hsub0, mul_zero]
    have hsimp : d * ((c * (P i).1 - s * (P i).2) - (c * (P j).1 - s * (P j).2)) =
        (1 - t ^ 2) * ((P i).1 - (P j).1) - 2 * t * ((P i).2 - (P j).2) := by
      dsimp [c, s, d]
      field_simp [ne_of_gt hd]
      ring
    linarith
  · intro i j hij heq
    have hmem : (i, j) ∈ pairs := mem_filter.2 ⟨mem_univ _, hij⟩
    have hnot : t ∉ badY (i, j) := fun h => ht_not (Set.mem_biUnion hmem (Or.inr h))
    apply hnot
    change 2 * t * ((P i).1 - (P j).1) + (1 - t ^ 2) * ((P i).2 - (P j).2) = 0
    have hsub0 : (s * (P i).1 + c * (P i).2) - (s * (P j).1 + c * (P j).2) = 0 :=
      sub_eq_zero.2 heq
    have hmul : d * ((s * (P i).1 + c * (P i).2) - (s * (P j).1 + c * (P j).2)) = 0 := by
      rw [hsub0, mul_zero]
    have hsimp : d * ((s * (P i).1 + c * (P i).2) - (s * (P j).1 + c * (P j).2)) =
        2 * t * ((P i).1 - (P j).1) + (1 - t ^ 2) * ((P i).2 - (P j).2) := by
      dsimp [c, s, d]
      field_simp [ne_of_gt hd]
      ring
    linarith

private structure XDrawing (n : ℕ) where
  pts : Fin n → Pt
  hx : StrictMono (fun i => (pts i).1)
  E : Finset (Fin n × Fin n)
  hE : ∀ e ∈ E, e.1 < e.2
  curve : Fin n × Fin n → ℝ → ℝ
  hcont : ∀ e ∈ E, Continuous (curve e)
  hleft : ∀ e ∈ E, curve e (pts e.1).1 = (pts e.1).2
  hright : ∀ e ∈ E, curve e (pts e.2).1 = (pts e.2).2
  hnohit : ∀ e ∈ E, ∀ k : Fin n, e.1 < k → k < e.2 → curve e (pts k).1 ≠ (pts k).2

private def Crosses {n : ℕ} (D : XDrawing n) (e₁ e₂ : Fin n × Fin n) : Prop :=
  ∃ x : ℝ, max (D.pts e₁.1).1 (D.pts e₂.1).1 < x ∧
    x < min (D.pts e₁.2).1 (D.pts e₂.2).1 ∧ D.curve e₁ x = D.curve e₂ x

private lemma no_sign_flip {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ g x)
    (hfa : f a < g a) : f b ≤ g b := by
  by_contra hgb
  push Not at hgb
  have hcont : ContinuousOn (fun x => f x - g x) (Set.Icc a b) := (hf.sub hg).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (f a - g a) (f b - g b) := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont h0
  have hxa : x ≠ a := fun h => by subst h; linarith
  have hxb : x ≠ b := fun h => by subst h; linarith
  exact hne x ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩ (sub_eq_zero.1 hfx)

private lemma strict_order_preserve {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ g x)
    (hne_b : f b ≠ g b) (hfa : f a < g a) : f b < g b :=
  lt_of_le_of_ne (no_sign_flip hf hg hab hne hfa) hne_b

private noncomputable def actSet {n : ℕ} (D : XDrawing n) (r : Fin (n + 1)) :
    Finset (Fin n × Fin n) :=
  D.E.filter (fun e => e.1.val < r.val ∧ r.val ≤ e.2.val)

private noncomputable def slabMid {n : ℕ} (D : XDrawing n) (r : Fin (n + 1)) : ℝ :=
  if h : 0 < r.val ∧ r.val < n then
    ((D.pts ⟨r.val - 1, by omega⟩).1 + (D.pts ⟨r.val, h.2⟩).1) / 2
  else 0

private noncomputable def slabRank {n : ℕ} (D : XDrawing n) (r : Fin (n + 1))
    (e : Fin n × Fin n) : ℕ :=
  ((actSet D r).filter (fun e' => D.curve e' (slabMid D r) < D.curve e (slabMid D r))).card

private noncomputable def kOf {n : ℕ} (D : XDrawing n) (i : Fin n) : ℕ :=
  ((actSet D i.castSucc).filter (fun e => D.curve e (D.pts i).1 < (D.pts i).2)).card

private noncomputable def aOf {n : ℕ} (D : XDrawing n) (i : Fin n) : ℕ :=
  ((actSet D i.castSucc).filter (fun e => e.2 = i)).card

private noncomputable def bOf {n : ℕ} (D : XDrawing n) (i : Fin n) : ℕ :=
  ((actSet D i.succ).filter (fun e => e.1 = i)).card

private def StepAdj {n : ℕ} (D : XDrawing n) (g₁ g₂ : Fin (n + 1) × ℕ) : Prop :=
  ∃ i : Fin n, g₁.1 = i.castSucc ∧ g₂.1 = i.succ ∧
    g₁.2 ≤ (actSet D i.castSucc).card ∧ g₂.2 ≤ (actSet D i.succ).card ∧
    ((g₁.2 ≤ kOf D i ∧ g₂.2 = g₁.2) ∨
     (∃ t : ℕ, g₁.2 = kOf D i + aOf D i + t ∧ g₂.2 = kOf D i + bOf D i + t))

private def PrefixRel {n : ℕ} (D : XDrawing n) (R : ℕ) :
    Fin (n + 1) × ℕ → Fin (n + 1) × ℕ → Prop :=
  Relation.EqvGen (fun g₁ g₂ => StepAdj D g₁ g₂ ∧ g₂.1.val ≤ R)

private def FaceRel {n : ℕ} (D : XDrawing n) :
    Fin (n + 1) × ℕ → Fin (n + 1) × ℕ → Prop :=
  Relation.EqvGen (StepAdj D)

private noncomputable def validGaps {n : ℕ} (D : XDrawing n) : Finset (Fin (n + 1) × ℕ) :=
  (Finset.univ : Finset (Fin (n + 1))).biUnion
    (fun r => (Finset.range ((actSet D r).card + 1)).image (fun j => (r, j)))

private lemma mem_validGaps {n : ℕ} (D : XDrawing n) {g : Fin (n + 1) × ℕ} :
    g ∈ validGaps D ↔ g.2 ≤ (actSet D g.1).card := by
  simp only [validGaps, mem_biUnion, mem_univ, true_and, mem_image, mem_range]
  constructor
  · rintro ⟨r, j, hj, hreq⟩
    have h1 := congrArg Prod.fst hreq
    have h2 := congrArg Prod.snd hreq
    subst h1; dsimp at h2; omega
  · intro hle
    exact ⟨g.1, g.2, Nat.lt_succ_of_le hle, rfl⟩

private lemma actSet_zero {n : ℕ} (D : XDrawing n) : actSet D 0 = ∅ := by
  ext e; simp [actSet]

private lemma actSet_last {n : ℕ} (D : XDrawing n) : actSet D (Fin.last n) = ∅ := by
  ext e
  simp only [actSet, mem_filter, Fin.val_last, notMem_empty, iff_false, not_and]
  intro _ _ h2
  exact absurd h2 (not_le_of_gt e.2.isLt)

private lemma pass_iff {n : ℕ} (D : XDrawing n) (i : Fin n) (e : Fin n × Fin n) :
    (e ∈ actSet D i.castSucc ∧ e.2 ≠ i) ↔ (e ∈ actSet D i.succ ∧ e.1 ≠ i) := by
  simp only [actSet, mem_filter, Fin.val_castSucc, Fin.val_succ, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨⟨he, h1, h2⟩, hne⟩; exact ⟨⟨he, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨he, h1, h2⟩, hne⟩; exact ⟨⟨he, by omega, by omega⟩, by omega⟩

private lemma card_trans {n : ℕ} (D : XDrawing n) (i : Fin n) :
    (actSet D i.succ).card + aOf D i = (actSet D i.castSucc).card + bOf D i := by
  have hL := Finset.card_filter_add_card_filter_not (s := actSet D i.castSucc) (fun e => e.2 = i)
  have hR := Finset.card_filter_add_card_filter_not (s := actSet D i.succ) (fun e => e.1 = i)
  have heq : (actSet D i.castSucc).filter (fun e => ¬ e.2 = i) =
      (actSet D i.succ).filter (fun e => ¬ e.1 = i) := by
    ext e; simp only [mem_filter]; exact pass_iff D i e
  have hcard_eq := congrArg Finset.card heq
  dsimp [aOf, bOf] at hL hR ⊢
  omega

private lemma kOf_add_aOf_le {n : ℕ} (D : XDrawing n) (i : Fin n) :
    kOf D i + aOf D i ≤ (actSet D i.castSucc).card := by
  have hdisj : Disjoint
      ((actSet D i.castSucc).filter (fun e => D.curve e (D.pts i).1 < (D.pts i).2))
      ((actSet D i.castSucc).filter (fun e => e.2 = i)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := mem_filter.1 h1
    have h2' := mem_filter.1 h2
    have hright := D.hright e (mem_filter.1 h1'.1).1
    rw [h2'.2] at hright
    linarith [h1'.2]
  dsimp [kOf, aOf]
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (filter_subset _ _) (filter_subset _ _))

private lemma kOf_add_bOf_le {n : ℕ} (D : XDrawing n) (i : Fin n) :
    kOf D i + bOf D i ≤ (actSet D i.succ).card := by
  have h1 := card_trans D i
  have h2 := kOf_add_aOf_le D i
  omega

private lemma compCount_step {n : ℕ} (D : XDrawing n) (i : Fin n) :
    let gapLe (R : ℕ) := (validGaps D).filter (fun g => g.1.val ≤ R)
    let cc (R : ℕ) := (gapLe R).image (Quot.mk (PrefixRel D R))
    ((cc i.val).card : ℤ) + (bOf D i : ℤ) - 1 ≤ ((cc (i.val + 1)).card : ℤ) := by
  intro gapLe cc
  by_cases hb : 0 < bOf D i
  · let f : Fin (n + 1) × ℕ → Quot (PrefixRel D i.val) ⊕ Fin (bOf D i - 1) := fun g =>
      if g.1.val ≤ i.val then
        Sum.inl (Quot.mk (PrefixRel D i.val) g)
      else if g.1 = i.succ then
        if g.2 ≤ kOf D i then
          Sum.inl (Quot.mk (PrefixRel D i.val) (i.castSucc, g.2))
        else if kOf D i + bOf D i ≤ g.2 then
          Sum.inl (Quot.mk (PrefixRel D i.val) (i.castSucc, g.2 - bOf D i + aOf D i))
        else if hlt : g.2 - kOf D i - 1 < bOf D i - 1 then
          Sum.inr ⟨g.2 - kOf D i - 1, hlt⟩
        else
          Sum.inl (Quot.mk (PrefixRel D i.val) (0, 0))
      else
        Sum.inl (Quot.mk (PrefixRel D i.val) (0, 0))
    have hf_resp : ∀ g₁ g₂, (StepAdj D g₁ g₂ ∧ g₂.1.val ≤ i.val + 1) → f g₁ = f g₂ := by
      rintro g₁ g₂ ⟨⟨j, hj1, hj2, _, _, hcase⟩, hg2le⟩
      by_cases hj : j = i
      · subst hj
        have hg1le : g₁.1.val ≤ j.val := by rw [hj1]; exact le_refl _
        have hj2nle : ¬ j.succ.val ≤ j.val := by simp
        simp only [f, hg1le, hj2, hj2nle, ↓reduceIte]
        rcases hcase with ⟨hlo, heq⟩ | ⟨t, ht1, ht2⟩
        · have hle2 : g₂.2 ≤ kOf D j := by omega
          simp only [hle2, ↓reduceIte]
          congr 2; exact Prod.ext hj1 heq.symm
        · have hnlo : ¬ g₂.2 ≤ kOf D j := by omega
          have hhi : kOf D j + bOf D j ≤ g₂.2 := by omega
          simp only [hnlo, hhi, ↓reduceIte]
          congr 2; exact Prod.ext hj1 (by omega)
      · have hjlt : j.val < i.val := by
          have : j.val + 1 ≤ i.val + 1 := by rw [hj2] at hg2le; simpa using hg2le
          have : j.val ≠ i.val := fun h => hj (Fin.ext h)
          omega
        have hg1le : g₁.1.val ≤ i.val := by rw [hj1]; simp; omega
        have hg2le' : g₂.1.val ≤ i.val := by rw [hj2]; simp; omega
        simp only [f, hg1le, hg2le', ↓reduceIte]
        congr 1
        exact Quot.sound (Relation.EqvGen.rel _ _ ⟨⟨j, hj1, hj2, ‹_›, ‹_›, hcase⟩, hg2le'⟩)
    let fQ : Quot (PrefixRel D (i.val + 1)) → Quot (PrefixRel D i.val) ⊕ Fin (bOf D i - 1) :=
      Quot.lift f (fun a b h => by
        induction h with
        | rel x y hxy => exact hf_resp x y hxy
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    let S1 : Finset (Quot (PrefixRel D i.val) ⊕ Fin (bOf D i - 1)) :=
      (cc i.val).image Sum.inl
    let S2 : Finset (Quot (PrefixRel D i.val) ⊕ Fin (bOf D i - 1)) :=
      (Finset.univ : Finset (Fin (bOf D i - 1))).image Sum.inr
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.1 hx1
      obtain ⟨_, _, h⟩ := mem_image.1 hx2
      cases h
    have hsub : S1 ∪ S2 ⊆ (cc (i.val + 1)).image fQ := by
      intro x hx
      rcases mem_union.1 hx with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 h1
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hq
        have hg' := mem_filter.1 hg
        have hg1 : g ∈ gapLe (i.val + 1) := mem_filter.2 ⟨hg'.1, by omega⟩
        refine mem_image.2 ⟨Quot.mk _ g, mem_image.2 ⟨g, hg1, rfl⟩, ?_⟩
        simp only [fQ, f, hg'.2, ↓reduceIte]
      · obtain ⟨m, _, rfl⟩ := mem_image.1 h2
        let g : Fin (n + 1) × ℕ := (i.succ, kOf D i + 1 + m.val)
        have hg_v : g ∈ validGaps D :=
          (mem_validGaps D).2 (by dsimp [g]; have := kOf_add_bOf_le D i; omega)
        have hg1 : g ∈ gapLe (i.val + 1) := mem_filter.2 ⟨hg_v, by simp [g]⟩
        refine mem_image.2 ⟨Quot.mk _ g, mem_image.2 ⟨g, hg1, rfl⟩, ?_⟩
        have hnle : ¬ i.succ.val ≤ i.val := by simp
        have hnlo : ¬ (kOf D i + 1 + m.val) ≤ kOf D i := by omega
        have hnhi : ¬ kOf D i + bOf D i ≤ kOf D i + 1 + m.val := by omega
        have hlt : kOf D i + 1 + m.val - kOf D i - 1 < bOf D i - 1 := by omega
        simp only [fQ, f, g, hnle, hnlo, hnhi, hlt, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    have hcard_le : (S1 ∪ S2).card ≤ (cc (i.val + 1)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  · have hb0 : bOf D i = 0 := by omega
    let c0 : Quot (PrefixRel D i.val) := Quot.mk (PrefixRel D i.val) (i.castSucc, kOf D i)
    let c1 : Quot (PrefixRel D i.val) := Quot.mk (PrefixRel D i.val) (i.castSucc, kOf D i + aOf D i)
    let merge (q : Quot (PrefixRel D i.val)) : Quot (PrefixRel D i.val) :=
      if q = c1 then c0 else q
    let f : Fin (n + 1) × ℕ → Quot (PrefixRel D i.val) := fun g =>
      if g.1.val ≤ i.val then
        merge (Quot.mk (PrefixRel D i.val) g)
      else if g.1 = i.succ then
        if g.2 ≤ kOf D i then
          merge (Quot.mk (PrefixRel D i.val) (i.castSucc, g.2))
        else
          merge (Quot.mk (PrefixRel D i.val) (i.castSucc, g.2 + aOf D i))
      else c0
    have hf_resp : ∀ g₁ g₂, (StepAdj D g₁ g₂ ∧ g₂.1.val ≤ i.val + 1) → f g₁ = f g₂ := by
      rintro g₁ g₂ ⟨⟨j, hj1, hj2, _, _, hcase⟩, hg2le⟩
      by_cases hj : j = i
      · subst hj
        have hg1le : g₁.1.val ≤ j.val := by rw [hj1]; exact le_refl _
        have hj2nle : ¬ j.succ.val ≤ j.val := by simp
        simp only [f, hg1le, hj2, hj2nle, ↓reduceIte]
        rcases hcase with ⟨hlo, heq⟩ | ⟨t, ht1, ht2⟩
        · have hle2 : g₂.2 ≤ kOf D j := by omega
          simp only [hle2, ↓reduceIte]
          congr 2; exact Prod.ext hj1 heq.symm
        · by_cases ht0 : t = 0
          · subst ht0
            have hle2 : g₂.2 ≤ kOf D j := by omega
            simp only [hle2, ↓reduceIte]
            have hg1_eq : g₁ = (j.castSucc, kOf D j + aOf D j) := Prod.ext hj1 ht1
            have hg2_eq : (j.castSucc, g₂.2) = (j.castSucc, kOf D j) := Prod.ext rfl (by omega)
            rw [hg1_eq, hg2_eq]
            change merge c1 = merge c0
            simp only [merge, ↓reduceIte, ite_self]
          · have hnle2 : ¬ g₂.2 ≤ kOf D j := by omega
            simp only [hnle2, ↓reduceIte]
            congr 2; exact Prod.ext hj1 (by omega)
      · have hjlt : j.val < i.val := by
          have : j.val + 1 ≤ i.val + 1 := by rw [hj2] at hg2le; simpa using hg2le
          have : j.val ≠ i.val := fun h => hj (Fin.ext h)
          omega
        have hg1le : g₁.1.val ≤ i.val := by rw [hj1]; simp; omega
        have hg2le' : g₂.1.val ≤ i.val := by rw [hj2]; simp; omega
        simp only [f, hg1le, hg2le', ↓reduceIte]
        congr 1
        exact Quot.sound (Relation.EqvGen.rel _ _ ⟨⟨j, hj1, hj2, ‹_›, ‹_›, hcase⟩, hg2le'⟩)
    let fQ : Quot (PrefixRel D (i.val + 1)) → Quot (PrefixRel D i.val) :=
      Quot.lift f (fun a b h => by
        induction h with
        | rel x y hxy => exact hf_resp x y hxy
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    have hsub : (cc i.val).erase c1 ⊆ (cc (i.val + 1)).image fQ := by
      intro q hq
      have hne1 : q ≠ c1 := (mem_erase.1 hq).1
      obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_erase.1 hq).2
      have hg' := mem_filter.1 hg
      have hg1 : g ∈ gapLe (i.val + 1) := mem_filter.2 ⟨hg'.1, by omega⟩
      refine mem_image.2 ⟨Quot.mk _ g, mem_image.2 ⟨g, hg1, rfl⟩, ?_⟩
      simp only [fQ, f, hg'.2, ↓reduceIte, merge, hne1]
    have hcard_le : ((cc i.val).erase c1).card ≤ (cc (i.val + 1)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have herase := Finset.pred_card_le_card_erase (s := cc i.val) (a := c1)
    omega

private lemma euler_bound_crossing_free {n : ℕ} (D : XDrawing n)
    (hcf : ∀ e₁ ∈ D.E, ∀ e₂ ∈ D.E, e₁ ≠ e₂ → ¬ Crosses D e₁ e₂) :
    D.E.card ≤ 3 * n := by
  have hmid_bounds : ∀ (r : Fin (n + 1)) (e : Fin n × Fin n), e ∈ actSet D r →
      (D.pts e.1).1 < slabMid D r ∧ slabMid D r < (D.pts e.2).1 := by
    intro r e he
    have he' := mem_filter.1 he
    have h1 : 0 < r.val := lt_of_le_of_lt (Nat.zero_le _) he'.2.1
    have h2 : r.val < n := lt_of_le_of_lt he'.2.2 e.2.isLt
    have hdef : slabMid D r =
        ((D.pts ⟨r.val - 1, by omega⟩).1 + (D.pts ⟨r.val, h2⟩).1) / 2 :=
      dite_eq_left ⟨h1, h2⟩
    rw [hdef]
    have hlt_adj : (D.pts ⟨r.val - 1, by omega⟩).1 < (D.pts ⟨r.val, h2⟩).1 :=
      D.hx (Fin.lt_def.2 (by dsimp; omega))
    have hle1 : (D.pts e.1).1 ≤ (D.pts ⟨r.val - 1, by omega⟩).1 :=
      D.hx.monotone (Fin.le_def.2 (by dsimp; omega))
    have hle2 : (D.pts ⟨r.val, h2⟩).1 ≤ (D.pts e.2).1 :=
      D.hx.monotone (Fin.le_def.2 (by dsimp; omega))
    constructor <;> linarith
  have hmid_inj : ∀ (r : Fin (n + 1)) (e₁ e₂ : Fin n × Fin n),
      e₁ ∈ actSet D r → e₂ ∈ actSet D r → e₁ ≠ e₂ →
      D.curve e₁ (slabMid D r) ≠ D.curve e₂ (slabMid D r) := by
    intro r e₁ e₂ h1 h2 hne heq
    have hb1 := hmid_bounds r e₁ h1
    have hb2 := hmid_bounds r e₂ h2
    exact hcf e₁ (mem_filter.1 h1).1 e₂ (mem_filter.1 h2).1 hne
      ⟨slabMid D r, max_lt hb1.1 hb2.1, lt_min hb1.2 hb2.2, heq⟩
  have hrank_lt : ∀ (r : Fin (n + 1)) (e : Fin n × Fin n), e ∈ actSet D r →
      slabRank D r e < (actSet D r).card := by
    intro r e he
    refine Finset.card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (mem_filter.1 (hsub he)).2
  have hrank_lt_iff : ∀ (r : Fin (n + 1)) {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ actSet D r → e₂ ∈ actSet D r →
      (slabRank D r e₁ < slabRank D r e₂ ↔
        D.curve e₁ (slabMid D r) < D.curve e₂ (slabMid D r)) := by
    intro r e₁ e₂ h1 h2
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : (actSet D r).filter
          (fun x => D.curve x (slabMid D r) < D.curve e₂ (slabMid D r)) ⊆
          (actSet D r).filter
          (fun x => D.curve x (slabMid D r) < D.curve e₁ (slabMid D r)) := by
        intro x hx; have hx' := mem_filter.1 hx
        exact mem_filter.2 ⟨hx'.1, lt_of_lt_of_le hx'.2 hge⟩
      exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
    · intro hlt
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · have hx' := mem_filter.1 hx
        exact mem_filter.2 ⟨hx'.1, lt_trans hx'.2 hlt⟩
      · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨h1, hlt⟩))).2
  have hrank_inj : ∀ (r : Fin (n + 1)) {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ actSet D r → e₂ ∈ actSet D r → slabRank D r e₁ = slabRank D r e₂ → e₁ = e₂ := by
    intro r e₁ e₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne (hmid_inj r e₁ e₂ h1 h2 hne) with h | h
    · exact ne_of_lt ((hrank_lt_iff r h1 h2).2 h) heq
    · exact ne_of_gt ((hrank_lt_iff r h2 h1).2 h) heq
  have hrank_surj : ∀ (r : Fin (n + 1)) (j : ℕ), j < (actSet D r).card →
      ∃ e ∈ actSet D r, slabRank D r e = j := by
    intro r j hj
    let img := (actSet D r).image (slabRank D r)
    have hsub : img ⊆ Finset.range (actSet D r).card := by
      intro x hx; obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hrank_lt r e he)
    have hcard : img.card = (actSet D r).card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hrank_inj r ha hb hab)
    have heq : img = Finset.range (actSet D r).card :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    exact mem_image.1 (show j ∈ img by rw [heq]; exact mem_range.2 hj)
  have hmid_le_pt : ∀ (i : Fin n) (e : Fin n × Fin n), e ∈ actSet D i.castSucc →
      slabMid D i.castSucc < (D.pts i).1 := by
    intro i e he
    have he' := mem_filter.1 he
    have h1 : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) he'.2.1
    have hdef : slabMid D i.castSucc =
        ((D.pts ⟨i.val - 1, by omega⟩).1 + (D.pts i).1) / 2 :=
      dite_eq_left ⟨h1, i.isLt⟩
    rw [hdef]
    have hlt : (D.pts ⟨i.val - 1, by omega⟩).1 < (D.pts i).1 :=
      D.hx (Fin.lt_def.2 (by dsimp; omega))
    linarith
  have hpt_le_mid : ∀ (i : Fin n) (e : Fin n × Fin n), e ∈ actSet D i.succ →
      (D.pts i).1 < slabMid D i.succ := by
    intro i e he
    have he' := mem_filter.1 he
    have h2 : i.val + 1 < n := lt_of_le_of_lt he'.2.2 e.2.isLt
    have hdef : slabMid D i.succ =
        ((D.pts i).1 + (D.pts ⟨i.val + 1, h2⟩).1) / 2 :=
      dite_eq_left ⟨Nat.succ_pos _, h2⟩
    rw [hdef]
    have hlt : (D.pts i).1 < (D.pts ⟨i.val + 1, h2⟩).1 :=
      D.hx (Fin.lt_def.2 (by dsimp; omega))
    linarith
  have horder_left : ∀ (i : Fin n) {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ actSet D i.castSucc → e₂ ∈ actSet D i.castSucc →
      D.curve e₁ (D.pts i).1 < D.curve e₂ (D.pts i).1 →
      D.curve e₁ (slabMid D i.castSucc) < D.curve e₂ (slabMid D i.castSucc) := by
    intro i e₁ e₂ h1 h2 hlt
    have hne : e₁ ≠ e₂ := fun h => by subst h; exact lt_irrefl _ hlt
    have hmid_lt := hmid_le_pt i e₁ h1
    have hb1 := hmid_bounds i.castSucc e₁ h1
    have hb2 := hmid_bounds i.castSucc e₂ h2
    have hno : ∀ x ∈ Set.Ioo (slabMid D i.castSucc) (D.pts i).1,
        D.curve e₁ x ≠ D.curve e₂ x := by
      intro x hx heq
      have h1' := mem_filter.1 h1
      have h2' := mem_filter.1 h2
      have hle1 : (D.pts i).1 ≤ (D.pts e₁.2).1 :=
        D.hx.monotone (Fin.le_def.2 h1'.2.2)
      have hle2 : (D.pts i).1 ≤ (D.pts e₂.2).1 :=
        D.hx.monotone (Fin.le_def.2 h2'.2.2)
      exact hcf e₁ h1'.1 e₂ h2'.1 hne
        ⟨x, max_lt (lt_trans hb1.1 hx.1) (lt_trans hb2.1 hx.1),
          lt_min (lt_of_lt_of_le hx.2 hle1) (lt_of_lt_of_le hx.2 hle2), heq⟩
    rcases lt_or_gt_of_ne (hmid_inj i.castSucc e₁ e₂ h1 h2 hne) with h | h
    · exact h
    · have hle := no_sign_flip (D.hcont e₂ (mem_filter.1 h2).1)
        (D.hcont e₁ (mem_filter.1 h1).1) (le_of_lt hmid_lt)
        (fun x hx heq => hno x hx heq.symm) h
      linarith
  have horder_right : ∀ (i : Fin n) {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ actSet D i.succ → e₂ ∈ actSet D i.succ →
      D.curve e₁ (D.pts i).1 < D.curve e₂ (D.pts i).1 →
      D.curve e₁ (slabMid D i.succ) < D.curve e₂ (slabMid D i.succ) := by
    intro i e₁ e₂ h1 h2 hlt
    have hne : e₁ ≠ e₂ := fun h => by subst h; exact lt_irrefl _ hlt
    have hmid_gt := hpt_le_mid i e₁ h1
    have hb1 := hmid_bounds i.succ e₁ h1
    have hb2 := hmid_bounds i.succ e₂ h2
    have hno : ∀ x ∈ Set.Ioo (D.pts i).1 (slabMid D i.succ),
        D.curve e₁ x ≠ D.curve e₂ x := by
      intro x hx heq
      have h1' := mem_filter.1 h1
      have h2' := mem_filter.1 h2
      have hle1 : (D.pts e₁.1).1 ≤ (D.pts i).1 :=
        D.hx.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 h1'.2.1))
      have hle2 : (D.pts e₂.1).1 ≤ (D.pts i).1 :=
        D.hx.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 h2'.2.1))
      exact hcf e₁ h1'.1 e₂ h2'.1 hne
        ⟨x, max_lt (lt_of_le_of_lt hle1 hx.1) (lt_of_le_of_lt hle2 hx.1),
          lt_min (lt_trans hx.2 hb1.2) (lt_trans hx.2 hb2.2), heq⟩
    exact strict_order_preserve (D.hcont e₁ (mem_filter.1 h1).1)
      (D.hcont e₂ (mem_filter.1 h2).1) (le_of_lt hmid_gt) hno
      (hmid_inj i.succ e₁ e₂ h1 h2 hne) hlt
  have hpt_ne_of_pass : ∀ (i : Fin n) {e : Fin n × Fin n},
      e ∈ actSet D i.castSucc → e.2 ≠ i → D.curve e (D.pts i).1 ≠ (D.pts i).2 := by
    intro i e he hne
    have he' := mem_filter.1 he
    exact D.hnohit e he'.1 i (Fin.lt_def.2 he'.2.1)
      (lt_of_le_of_ne (Fin.le_def.2 he'.2.2) hne.symm)
  have hpt_ne_of_passR : ∀ (i : Fin n) {e : Fin n × Fin n},
      e ∈ actSet D i.succ → e.1 ≠ i → D.curve e (D.pts i).1 ≠ (D.pts i).2 := by
    intro i e he hne
    have he' := mem_filter.1 he
    exact D.hnohit e he'.1 i
      (lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 he'.2.1)) hne)
      (Fin.lt_def.2 (Nat.lt_of_succ_le he'.2.2))
  have hk_eq_right : ∀ i : Fin n,
      kOf D i = ((actSet D i.succ).filter (fun e => D.curve e (D.pts i).1 < (D.pts i).2)).card := by
    intro i
    dsimp [kOf]
    congr 1; ext e; simp only [mem_filter]
    constructor
    · rintro ⟨he, hlt⟩
      have hne : e.2 ≠ i := fun h => by
        have hr := D.hright e (mem_filter.1 he).1; rw [h] at hr; linarith
      exact ⟨((pass_iff D i e).1 ⟨he, hne⟩).1, hlt⟩
    · rintro ⟨he, hlt⟩
      have hne : e.1 ≠ i := fun h => by
        have hl := D.hleft e (mem_filter.1 he).1; rw [h] at hl; linarith
      exact ⟨((pass_iff D i e).2 ⟨he, hne⟩).1, hlt⟩
  have hrank_end : ∀ (i : Fin n) {e : Fin n × Fin n}, e ∈ actSet D i.castSucc → e.2 = i →
      kOf D i ≤ slabRank D i.castSucc e ∧ slabRank D i.castSucc e < kOf D i + aOf D i := by
    intro i e he h2
    have hval : D.curve e (D.pts i).1 = (D.pts i).2 := by
      have hr := D.hright e (mem_filter.1 he).1; rwa [h2] at hr
    constructor
    · refine Finset.card_le_card (fun x hx => ?_)
      have hx' := mem_filter.1 hx
      exact mem_filter.2 ⟨hx'.1, horder_left i hx'.1 he (by rw [hval]; exact hx'.2)⟩
    · have hsub : (actSet D i.castSucc).filter
          (fun x => D.curve x (slabMid D i.castSucc) < D.curve e (slabMid D i.castSucc)) ⊂
          ((actSet D i.castSucc).filter (fun x => D.curve x (D.pts i).1 < (D.pts i).2)) ∪
          ((actSet D i.castSucc).filter (fun x => x.2 = i)) := by
        refine ⟨fun x hx => ?_, fun hsup => ?_⟩
        · have hx' := mem_filter.1 hx
          by_cases hx2 : x.2 = i
          · exact mem_union_right _ (mem_filter.2 ⟨hx'.1, hx2⟩)
          · apply mem_union_left
            refine mem_filter.2 ⟨hx'.1, ?_⟩
            rcases lt_or_gt_of_ne (hpt_ne_of_pass i hx'.1 hx2) with hlt | hgt
            · exact hlt
            · have := horder_left i he hx'.1 (by rw [hval]; exact hgt); linarith [hx'.2]
        · exact lt_irrefl _ (mem_filter.1 (hsup (mem_union_right _ (mem_filter.2 ⟨he, h2⟩)))).2
      have hdisj : Disjoint
          ((actSet D i.castSucc).filter (fun x => D.curve x (D.pts i).1 < (D.pts i).2))
          ((actSet D i.castSucc).filter (fun x => x.2 = i)) := by
        rw [Finset.disjoint_left]; intro x h1 h2'
        have hr := D.hright x (mem_filter.1 (mem_filter.1 h1).1).1
        rw [(mem_filter.1 h2').2] at hr; linarith [(mem_filter.1 h1).2]
      have hlt := Finset.card_lt_card hsub
      rwa [Finset.card_union_of_disjoint hdisj] at hlt
  have hrank_below : ∀ (i : Fin n) {e : Fin n × Fin n}, e ∈ actSet D i.castSucc →
      D.curve e (D.pts i).1 < (D.pts i).2 →
      slabRank D i.castSucc e < kOf D i ∧ slabRank D i.succ e = slabRank D i.castSucc e := by
    intro i e he hlt
    have hne : e.2 ≠ i := fun h => by
      have hr := D.hright e (mem_filter.1 he).1; rw [h] at hr; linarith
    have heR : e ∈ actSet D i.succ := ((pass_iff D i e).1 ⟨he, hne⟩).1
    have hsetL : (actSet D i.castSucc).filter
          (fun x => D.curve x (slabMid D i.castSucc) < D.curve e (slabMid D i.castSucc)) =
        (actSet D i.castSucc).filter (fun x => D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxm⟩
        refine ⟨hx, ?_⟩
        by_cases hxe : x = e
        · subst hxe; exact absurd hxm (lt_irrefl _)
        · have hne_pt : D.curve x (D.pts i).1 ≠ D.curve e (D.pts i).1 := by
            by_cases hx2 : x.2 = i
            · have hr := D.hright x (mem_filter.1 hx).1; rw [hx2] at hr; linarith
            · intro heq
              have hx' := mem_filter.1 hx
              have he' := mem_filter.1 he
              exact hcf x hx'.1 e he'.1 hxe
                ⟨(D.pts i).1,
                  max_lt (D.hx (Fin.lt_def.2 hx'.2.1)) (D.hx (Fin.lt_def.2 he'.2.1)),
                  lt_min (D.hx (lt_of_le_of_ne (Fin.le_def.2 hx'.2.2) (Ne.symm hx2)))
                    (D.hx (lt_of_le_of_ne (Fin.le_def.2 he'.2.2) hne.symm)), heq⟩
          rcases lt_or_gt_of_ne hne_pt with h | h
          · exact h
          · have := horder_left i he hx h; linarith
      · rintro ⟨hx, hxp⟩; exact ⟨hx, horder_left i hx he hxp⟩
    have hsetR : (actSet D i.succ).filter
          (fun x => D.curve x (slabMid D i.succ) < D.curve e (slabMid D i.succ)) =
        (actSet D i.succ).filter (fun x => D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxm⟩
        refine ⟨hx, ?_⟩
        by_cases hxe : x = e
        · subst hxe; exact absurd hxm (lt_irrefl _)
        · have hne_pt : D.curve x (D.pts i).1 ≠ D.curve e (D.pts i).1 := by
            by_cases hx1 : x.1 = i
            · have hl := D.hleft x (mem_filter.1 hx).1; rw [hx1] at hl; linarith
            · intro heq
              have hx' := mem_filter.1 hx
              have he' := mem_filter.1 he
              exact hcf x hx'.1 e he'.1 hxe
                ⟨(D.pts i).1,
                  max_lt (D.hx (lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 hx'.2.1)) hx1))
                    (D.hx (Fin.lt_def.2 he'.2.1)),
                  lt_min (D.hx (Fin.lt_def.2 (Nat.lt_of_succ_le hx'.2.2)))
                    (D.hx (lt_of_le_of_ne (Fin.le_def.2 he'.2.2) hne.symm)), heq⟩
          rcases lt_or_gt_of_ne hne_pt with h | h
          · exact h
          · have := horder_right i heR hx h; linarith
      · rintro ⟨hx, hxp⟩; exact ⟨hx, horder_right i hx heR hxp⟩
    constructor
    · dsimp [slabRank, kOf]; rw [hsetL]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsup => ?_⟩
      · have hx' := mem_filter.1 hx; exact mem_filter.2 ⟨hx'.1, lt_trans hx'.2 hlt⟩
      · exact lt_irrefl _ (mem_filter.1 (hsup (mem_filter.2 ⟨he, hlt⟩))).2
    · dsimp [slabRank]; rw [hsetL, hsetR]; congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxp⟩
        have hx1 : x.1 ≠ i := fun h => by
          have hl := D.hleft x (mem_filter.1 hx).1; rw [h] at hl; linarith
        exact ⟨((pass_iff D i x).2 ⟨hx, hx1⟩).1, hxp⟩
      · rintro ⟨hx, hxp⟩
        have hx2 : x.2 ≠ i := fun h => by
          have hr := D.hright x (mem_filter.1 hx).1; rw [h] at hr; linarith
        exact ⟨((pass_iff D i x).1 ⟨hx, hx2⟩).1, hxp⟩
  have hrank_above : ∀ (i : Fin n) {e : Fin n × Fin n}, e ∈ actSet D i.castSucc →
      (D.pts i).2 < D.curve e (D.pts i).1 →
      kOf D i + aOf D i ≤ slabRank D i.castSucc e ∧
      slabRank D i.succ e + aOf D i = slabRank D i.castSucc e + bOf D i := by
    intro i e he hgt
    have hne : e.2 ≠ i := fun h => by
      have hr := D.hright e (mem_filter.1 he).1; rw [h] at hr; linarith
    have heR : e ∈ actSet D i.succ := ((pass_iff D i e).1 ⟨he, hne⟩).1
    have hsetL : (actSet D i.castSucc).filter
          (fun x => D.curve x (slabMid D i.castSucc) < D.curve e (slabMid D i.castSucc)) =
        (actSet D i.castSucc).filter (fun x => D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxm⟩
        refine ⟨hx, ?_⟩
        by_cases hxe : x = e
        · subst hxe; exact absurd hxm (lt_irrefl _)
        · have hne_pt : D.curve x (D.pts i).1 ≠ D.curve e (D.pts i).1 := by
            by_cases hx2 : x.2 = i
            · have hr := D.hright x (mem_filter.1 hx).1; rw [hx2] at hr; linarith
            · intro heq
              have hx' := mem_filter.1 hx
              have he' := mem_filter.1 he
              exact hcf x hx'.1 e he'.1 hxe
                ⟨(D.pts i).1,
                  max_lt (D.hx (Fin.lt_def.2 hx'.2.1)) (D.hx (Fin.lt_def.2 he'.2.1)),
                  lt_min (D.hx (lt_of_le_of_ne (Fin.le_def.2 hx'.2.2) (Ne.symm hx2)))
                    (D.hx (lt_of_le_of_ne (Fin.le_def.2 he'.2.2) hne.symm)), heq⟩
          rcases lt_or_gt_of_ne hne_pt with h | h
          · exact h
          · have := horder_left i he hx h; linarith
      · rintro ⟨hx, hxp⟩; exact ⟨hx, horder_left i hx he hxp⟩
    have hsetR : (actSet D i.succ).filter
          (fun x => D.curve x (slabMid D i.succ) < D.curve e (slabMid D i.succ)) =
        (actSet D i.succ).filter (fun x => D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hxm⟩
        refine ⟨hx, ?_⟩
        by_cases hxe : x = e
        · subst hxe; exact absurd hxm (lt_irrefl _)
        · have hne_pt : D.curve x (D.pts i).1 ≠ D.curve e (D.pts i).1 := by
            by_cases hx1 : x.1 = i
            · have hl := D.hleft x (mem_filter.1 hx).1; rw [hx1] at hl; linarith
            · intro heq
              have hx' := mem_filter.1 hx
              have he' := mem_filter.1 he
              exact hcf x hx'.1 e he'.1 hxe
                ⟨(D.pts i).1,
                  max_lt (D.hx (lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 hx'.2.1)) hx1))
                    (D.hx (Fin.lt_def.2 he'.2.1)),
                  lt_min (D.hx (Fin.lt_def.2 (Nat.lt_of_succ_le hx'.2.2)))
                    (D.hx (lt_of_le_of_ne (Fin.le_def.2 he'.2.2) hne.symm)), heq⟩
          rcases lt_or_gt_of_ne hne_pt with h | h
          · exact h
          · have := horder_right i heR hx h; linarith
      · rintro ⟨hx, hxp⟩; exact ⟨hx, horder_right i hx heR hxp⟩
    have hsplitL : slabRank D i.castSucc e =
        ((actSet D i.castSucc).filter
          (fun x => x.2 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1)).card +
        aOf D i := by
      dsimp [slabRank, aOf]; rw [hsetL]
      have hdisj : Disjoint
          ((actSet D i.castSucc).filter
            (fun x => x.2 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1))
          ((actSet D i.castSucc).filter (fun x => x.2 = i)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).2
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x
      simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨hx, hxp⟩
        by_cases hx2 : x.2 = i
        · exact Or.inr ⟨hx, hx2⟩
        · exact Or.inl ⟨hx, hx2, hxp⟩
      · rintro (⟨hx, _, hxp⟩ | ⟨hx, hx2⟩)
        · exact ⟨hx, hxp⟩
        · have hr := D.hright x (mem_filter.1 hx).1; rw [hx2] at hr; exact ⟨hx, by linarith⟩
    have hsplitR : slabRank D i.succ e =
        ((actSet D i.succ).filter
          (fun x => x.1 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1)).card +
        bOf D i := by
      dsimp [slabRank, bOf]; rw [hsetR]
      have hdisj : Disjoint
          ((actSet D i.succ).filter
            (fun x => x.1 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1))
          ((actSet D i.succ).filter (fun x => x.1 = i)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).2
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x
      simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨hx, hxp⟩
        by_cases hx1 : x.1 = i
        · exact Or.inr ⟨hx, hx1⟩
        · exact Or.inl ⟨hx, hx1, hxp⟩
      · rintro (⟨hx, _, hxp⟩ | ⟨hx, hx1⟩)
        · exact ⟨hx, hxp⟩
        · have hl := D.hleft x (mem_filter.1 hx).1; rw [hx1] at hl; exact ⟨hx, by linarith⟩
    have heq_pass :
        (actSet D i.castSucc).filter
          (fun x => x.2 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1) =
        (actSet D i.succ).filter
          (fun x => x.1 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hx2, hxp⟩; have hp := (pass_iff D i x).1 ⟨hx, hx2⟩; exact ⟨hp.1, hp.2, hxp⟩
      · rintro ⟨hx, hx1, hxp⟩; have hp := (pass_iff D i x).2 ⟨hx, hx1⟩; exact ⟨hp.1, hp.2, hxp⟩
    constructor
    · rw [hsplitL]
      have hsub : (actSet D i.castSucc).filter (fun x => D.curve x (D.pts i).1 < (D.pts i).2) ⊆
          (actSet D i.castSucc).filter
            (fun x => x.2 ≠ i ∧ D.curve x (D.pts i).1 < D.curve e (D.pts i).1) := by
        intro x hx; have hx' := mem_filter.1 hx
        have hx2 : x.2 ≠ i := fun h => by
          have hr := D.hright x (mem_filter.1 hx'.1).1; rw [h] at hr; linarith [hx'.2]
        exact mem_filter.2 ⟨hx'.1, hx2, lt_trans hx'.2 hgt⟩
      exact Nat.add_le_add_right (Finset.card_le_card hsub) _
    · rw [hsplitL, hsplitR, heq_pass]; omega
  let gapLe (R : ℕ) := (validGaps D).filter (fun g => g.1.val ≤ R)
  let cc (R : ℕ) := (gapLe R).image (Quot.mk (PrefixRel D R))
  have hcc0 : (cc 0).card = 1 := by
    have h0 : gapLe 0 = {(0, 0)} := by
      ext ⟨r, j⟩
      simp only [gapLe, mem_filter, mem_validGaps, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hj, hr⟩
        have hr0 : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
        rw [hr0, actSet_zero, card_empty] at hj
        exact ⟨hr0, Nat.eq_zero_of_le_zero hj⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, le_refl _⟩
    dsimp [cc]; rw [h0, image_singleton, card_singleton]
  have hcc_ind : ∀ m : ℕ, m ≤ n →
      (1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), ((bOf D i : ℤ) - 1) ≤
        ((cc m).card : ℤ) := by
    intro m hm
    induction m with
    | zero => simp [hcc0]
    | succ k ih =>
      let ik : Fin n := ⟨k, hm⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, ik]; omega
      have hnot : ik ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp [ik]
      rw [hfilt, Finset.sum_insert hnot]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := compCount_step D ik
      linarith
  have hFace_eq : ∀ g₁ g₂, FaceRel D g₁ g₂ ↔ PrefixRel D n g₁ g₂ := by
    intro g₁ g₂
    have hpred : (fun a b => StepAdj D a b ∧ b.1.val ≤ n) = StepAdj D := by
      ext a b; simp only [and_iff_left_iff_imp]; intro _; exact Nat.lt_succ_iff.1 b.1.isLt
    dsimp [FaceRel, PrefixRel]; rw [hpred]
  let Fset := (validGaps D).image (Quot.mk (FaceRel D))
  have hF_eq : Fset.card = (cc n).card := by
    have hgn : gapLe n = validGaps D := by
      ext g; simp only [gapLe, mem_filter, and_iff_left_iff_imp]
      intro _; exact Nat.lt_succ_iff.1 g.1.isLt
    dsimp [cc, Fset]; rw [hgn]
    let e : Quot (FaceRel D) ≃ Quot (PrefixRel D n) :=
      { toFun := Quot.lift (Quot.mk (PrefixRel D n))
          (fun a b h => Quot.sound ((hFace_eq a b).1 h))
        invFun := Quot.lift (Quot.mk (FaceRel D))
          (fun a b h => Quot.sound ((hFace_eq a b).2 h))
        left_inv := fun q => Quot.inductionOn q (fun _ => rfl)
        right_inv := fun q => Quot.inductionOn q (fun _ => rfl) }
    rw [← Finset.card_image_of_injective _ e.injective, Finset.image_image]; rfl
  have hsum_b : ∑ i : Fin n, bOf D i = D.E.card := by
    have hbi : ∀ i : Fin n, (actSet D i.succ).filter (fun e => e.1 = i) =
        D.E.filter (fun e => e.1 = i) := by
      intro i; ext e; simp only [actSet, mem_filter]
      constructor
      · rintro ⟨⟨he, _, _⟩, h1⟩; exact ⟨he, h1⟩
      · rintro ⟨he, h1⟩
        have hlt := D.hE e he
        exact ⟨⟨he, by rw [h1]; simp, by rw [← h1]; exact Fin.lt_def.1 hlt⟩, h1⟩
    have : ∑ i : Fin n, bOf D i = ∑ i : Fin n, (D.E.filter (fun e => e.1 = i)).card :=
      Finset.sum_congr rfl (fun i _ => by dsimp [bOf]; rw [hbi i])
    rw [this, ← Finset.card_biUnion]
    · congr 1; ext e; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨e.1, he, rfl⟩⟩
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      exact hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hF_lower : (1 : ℤ) + (D.E.card : ℤ) - (n : ℤ) ≤ (Fset.card : ℤ) := by
    have h := hcc_ind n (le_refl n)
    have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Nat.cast_sum, hsum_b, ← hF_eq] at h
    omega
  let fOut : Quot (FaceRel D) := Quot.mk (FaceRel D) (0, 0)
  let sideFace (p : (Fin n × Fin n) × Bool) : Quot (FaceRel D) :=
    if p.2 then
      Quot.mk (FaceRel D) (p.1.1.succ, slabRank D p.1.1.succ p.1 + 1)
    else
      Quot.mk (FaceRel D) (p.1.1.succ, slabRank D p.1.1.succ p.1)
  have hedge_act : ∀ {e : Fin n × Fin n}, e ∈ D.E → ∀ r : Fin (n + 1),
      e.1.val < r.val → r.val ≤ e.2.val → e ∈ actSet D r :=
    fun he _ h1 h2 => mem_filter.2 ⟨he, h1, h2⟩
  have hside_const : ∀ {e : Fin n × Fin n} (he : e ∈ D.E) (r : Fin (n + 1)),
      e.1.val < r.val → r.val ≤ e.2.val →
      Quot.mk (FaceRel D) (r, slabRank D r e) = sideFace (e, false) ∧
      Quot.mk (FaceRel D) (r, slabRank D r e + 1) = sideFace (e, true) := by
    intro e he ⟨r, hr⟩ h1 h2
    change e.1.val < r at h1
    change r ≤ e.2.val at h2
    induction r with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = e.1.val
      · have hreq : (⟨m + 1, hr⟩ : Fin (n + 1)) = e.1.succ := Fin.ext (by simp [hm])
        rw [hreq]; simp [sideFace]
      · have h1m : e.1.val < m := by omega
        have h2m : m ≤ e.2.val := by omega
        have hmn : m < n := by omega
        let im : Fin n := ⟨m, hmn⟩
        have hih := ih (by omega) h1m h2m
        have haL : e ∈ actSet D im.castSucc := hedge_act he im.castSucc h1m h2m
        have haR : e ∈ actSet D im.succ := hedge_act he im.succ h1 h2
        have hltL := hrank_lt im.castSucc e haL
        have hltR := hrank_lt im.succ e haR
        have hne2 : e.2 ≠ im := fun h => by
          have : e.2.val = m := congrArg Fin.val h; omega
        have hcast_eq : (⟨m, by omega⟩ : Fin (n + 1)) = im.castSucc := rfl
        have hsucc_eq : (⟨m + 1, hr⟩ : Fin (n + 1)) = im.succ := rfl
        rw [hcast_eq] at hih
        rw [hsucc_eq]
        rcases lt_or_gt_of_ne (hpt_ne_of_pass im haL hne2) with hlo | hhi
        · obtain ⟨hrlt, hreq⟩ := hrank_below im haL hlo
          have hs0 : StepAdj D (im.castSucc, slabRank D im.castSucc e)
              (im.succ, slabRank D im.succ e) :=
            ⟨im, rfl, rfl, le_of_lt hltL, le_of_lt hltR, Or.inl ⟨le_of_lt hrlt, hreq⟩⟩
          have hs1 : StepAdj D (im.castSucc, slabRank D im.castSucc e + 1)
              (im.succ, slabRank D im.succ e + 1) :=
            ⟨im, rfl, rfl, hltL, hltR, Or.inl ⟨hrlt, by omega⟩⟩
          exact ⟨(Quot.sound (Relation.EqvGen.rel _ _ hs0)).symm.trans hih.1,
                 (Quot.sound (Relation.EqvGen.rel _ _ hs1)).symm.trans hih.2⟩
        · obtain ⟨hrge, hreq⟩ := hrank_above im haL hhi
          have hs0 : StepAdj D (im.castSucc, slabRank D im.castSucc e)
              (im.succ, slabRank D im.succ e) :=
            ⟨im, rfl, rfl, le_of_lt hltL, le_of_lt hltR,
              Or.inr ⟨slabRank D im.castSucc e - kOf D im - aOf D im, by omega, by omega⟩⟩
          have hs1 : StepAdj D (im.castSucc, slabRank D im.castSucc e + 1)
              (im.succ, slabRank D im.succ e + 1) :=
            ⟨im, rfl, rfl, hltL, hltR,
              Or.inr ⟨slabRank D im.castSucc e + 1 - kOf D im - aOf D im, by omega, by omega⟩⟩
          exact ⟨(Quot.sound (Relation.EqvGen.rel _ _ hs0)).symm.trans hih.1,
                 (Quot.sound (Relation.EqvGen.rel _ _ hs1)).symm.trans hih.2⟩
  have hface_ge3 : ∀ f ∈ Fset.erase fOut,
      3 ≤ ((D.E ×ˢ (Finset.univ : Finset Bool)).filter (fun p => sideFace p = f)).card := by
    intro f hf
    have hf_ne : f ≠ fOut := (mem_erase.1 hf).1
    obtain ⟨g_any, hg_any_v, hg_any⟩ := mem_image.1 (mem_erase.1 hf).2
    let fGaps := (validGaps D).filter (fun g => Quot.mk (FaceRel D) g = f)
    have hfGaps_ne : fGaps.Nonempty := ⟨g_any, mem_filter.2 ⟨hg_any_v, hg_any⟩⟩
    obtain ⟨g0, hg0_mem, hg0_min⟩ := Finset.exists_min_image fGaps (fun g => g.1.val) hfGaps_ne
    have hg0_v : g0.2 ≤ (actSet D g0.1).card := (mem_validGaps D).1 (mem_filter.1 hg0_mem).1
    have hg0_eq : Quot.mk (FaceRel D) g0 = f := (mem_filter.1 hg0_mem).2
    have hg0_pos : 0 < g0.1.val := by
      by_contra h0
      have hr0 : g0.1 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hj0 : g0.2 = 0 := by rw [hr0, actSet_zero, card_empty] at hg0_v; omega
      have hg0_eq0 : g0 = (0, 0) := Prod.ext hr0 hj0
      exact hf_ne (hg0_eq.symm.trans (by rw [hg0_eq0]))
    let i : Fin n := ⟨g0.1.val - 1, by have := g0.1.isLt; omega⟩
    have hg0_r : g0.1 = i.succ := Fin.ext (by rw [Fin.val_succ]; dsimp [i]; omega)
    have hg0_leR : g0.2 ≤ (actSet D i.succ).card := by rwa [← hg0_r]
    have hg0_mid : kOf D i < g0.2 ∧ g0.2 < kOf D i + bOf D i := by
      constructor
      · by_contra hle; push Not at hle
        let gprev : Fin (n + 1) × ℕ := (i.castSucc, g0.2)
        have hpv : gprev.2 ≤ (actSet D i.castSucc).card := by
          dsimp [gprev]; have := kOf_add_aOf_le D i; omega
        have hstep : StepAdj D gprev g0 :=
          ⟨i, rfl, hg0_r, hpv, hg0_leR, Or.inl ⟨hle, rfl⟩⟩
        have hmem : gprev ∈ fGaps := mem_filter.2 ⟨(mem_validGaps D).2 hpv,
          (Quot.sound (Relation.EqvGen.rel _ _ hstep)).trans hg0_eq⟩
        have hmin := hg0_min gprev hmem
        simp only [gprev, Fin.val_castSucc, i] at hmin; omega
      · by_contra hge; push Not at hge
        let t := g0.2 - kOf D i - bOf D i
        let gprev : Fin (n + 1) × ℕ := (i.castSucc, kOf D i + aOf D i + t)
        have hpv : gprev.2 ≤ (actSet D i.castSucc).card := by
          dsimp [gprev, t]; have := card_trans D i; omega
        have hstep : StepAdj D gprev g0 :=
          ⟨i, rfl, hg0_r, hpv, hg0_leR, Or.inr ⟨t, rfl, by omega⟩⟩
        have hmem : gprev ∈ fGaps := mem_filter.2 ⟨(mem_validGaps D).2 hpv,
          (Quot.sound (Relation.EqvGen.rel _ _ hstep)).trans hg0_eq⟩
        have hmin := hg0_min gprev hmem
        simp only [gprev, Fin.val_castSucc, i] at hmin; omega
    have hj_lt : g0.2 < (actSet D i.succ).card := by have := kOf_add_bOf_le D i; omega
    obtain ⟨e₁, he₁_act, he₁_rk⟩ := hrank_surj i.succ (g0.2 - 1) (by omega)
    obtain ⟨e₂, he₂_act, he₂_rk⟩ := hrank_surj i.succ g0.2 hj_lt
    have he₁_E : e₁ ∈ D.E := (mem_filter.1 he₁_act).1
    have he₂_E : e₂ ∈ D.E := (mem_filter.1 he₂_act).1
    have he₁_start : e₁.1 = i := by
      by_contra hne
      have he₁L := ((pass_iff D i e₁).2 ⟨he₁_act, hne⟩).1
      rcases lt_or_gt_of_ne (hpt_ne_of_passR i he₁_act hne) with hlo | hhi
      · have := hrank_below i he₁L hlo; omega
      · have := hrank_above i he₁L hhi; omega
    have he₂_start : e₂.1 = i := by
      by_contra hne
      have he₂L := ((pass_iff D i e₂).2 ⟨he₂_act, hne⟩).1
      rcases lt_or_gt_of_ne (hpt_ne_of_passR i he₂_act hne) with hlo | hhi
      · have := hrank_below i he₂L hlo; omega
      · have := hrank_above i he₂L hhi; omega
    have he12_ne : e₁ ≠ e₂ := fun h => by subst h; omega
    have he12_end_ne : e₁.2 ≠ e₂.2 :=
      fun h => he12_ne (Prod.ext (he₁_start.trans he₂_start.symm) h)
    have hsf1 : sideFace (e₁, true) = f := by
      have hsc := (hside_const he₁_E i.succ (mem_filter.1 he₁_act).2.1
        (mem_filter.1 he₁_act).2.2).2
      rw [← hsc, ← hg0_eq]; congr 1; exact Prod.ext hg0_r.symm (by omega)
    have hsf2 : sideFace (e₂, false) = f := by
      have hsc := (hside_const he₂_E i.succ (mem_filter.1 he₂_act).2.1
        (mem_filter.1 he₂_act).2.2).1
      rw [← hsc, ← hg0_eq]; congr 1; exact Prod.ext hg0_r.symm he₂_rk
    have hneed3 : ∃ p₃ ∈ D.E ×ˢ (Finset.univ : Finset Bool),
        p₃ ≠ (e₁, true) ∧ p₃ ≠ (e₂, false) ∧ sideFace p₃ = f := by
      rcases lt_or_gt_of_ne he12_end_ne with hlt | hgt
      · let m := e₁.2
        have he₁_actM : e₁ ∈ actSet D m.castSucc :=
          hedge_act he₁_E m.castSucc (Fin.lt_def.1 (D.hE e₁ he₁_E)) (le_refl _)
        have hlt1M := hrank_lt m.castSucc e₁ he₁_actM
        have hsc1 := (hside_const he₁_E m.castSucc (Fin.lt_def.1 (D.hE e₁ he₁_E)) (le_refl _)).2
        have hgapM : Quot.mk (FaceRel D) (m.castSucc, slabRank D m.castSucc e₁ + 1) = f :=
          hsc1.trans hsf1
        obtain ⟨hrge, hrlt⟩ := hrank_end m he₁_actM rfl
        by_cases hsub : slabRank D m.castSucc e₁ + 1 < kOf D m + aOf D m
        · obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.castSucc (slabRank D m.castSucc e₁ + 1)
            (lt_of_lt_of_le hsub (kOf_add_aOf_le D m))
          have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
          have he₃_end : e₃.2 = m := by
            by_contra hne
            rcases lt_or_gt_of_ne (hpt_ne_of_pass m he₃_act hne) with hlo | hhi
            · have := (hrank_below m he₃_act hlo).1; omega
            · have := (hrank_above m he₃_act hhi).1; omega
          have hsf3 : sideFace (e₃, false) = f := by
            have hsc3 := (hside_const he₃_E m.castSucc (mem_filter.1 he₃_act).2.1
              (mem_filter.1 he₃_act).2.2).1
            rw [← hsc3, ← hgapM]; congr 1; exact Prod.ext rfl he₃_rk
          refine ⟨(e₃, false), mem_product.2 ⟨he₃_E, mem_univ _⟩, by simp, ?_, hsf3⟩
          intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.2) h
          simp only at h'; rw [he₃_end] at h'; exact ne_of_lt hlt h'
        · have htop_rk : slabRank D m.castSucc e₁ + 1 = kOf D m + aOf D m := by omega
          by_cases hbm : 0 < bOf D m
          · obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.succ (kOf D m + bOf D m - 1)
              (by have := kOf_add_bOf_le D m; omega)
            have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
            have he₃_start : e₃.1 = m := by
              by_contra hne
              have he₃L := ((pass_iff D m e₃).2 ⟨he₃_act, hne⟩).1
              rcases lt_or_gt_of_ne (hpt_ne_of_passR m he₃_act hne) with hlo | hhi
              · have := hrank_below m he₃L hlo; omega
              · have := hrank_above m he₃L hhi; omega
            have hstep : StepAdj D (m.castSucc, slabRank D m.castSucc e₁ + 1)
                (m.succ, slabRank D m.succ e₃ + 1) :=
              ⟨m, rfl, rfl, hlt1M, hrank_lt m.succ e₃ he₃_act, Or.inr ⟨0, by omega, by omega⟩⟩
            have hsf3 : sideFace (e₃, true) = f := by
              have hsc3 := (hside_const he₃_E m.succ (mem_filter.1 he₃_act).2.1
                (mem_filter.1 he₃_act).2.2).2
              exact hsc3.symm.trans ((Quot.sound (Relation.EqvGen.rel _ _ hstep)).symm.trans hgapM)
            refine ⟨(e₃, true), mem_product.2 ⟨he₃_E, mem_univ _⟩, ?_, by simp, hsf3⟩
            intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.1) h
            simp only at h'; rw [he₃_start] at h'; exact ne_of_gt (D.hE e₁ he₁_E) h'
          · have hbm0 : bOf D m = 0 := by omega
            have ham : 0 < aOf D m := by omega
            obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.castSucc (kOf D m)
              (by have := kOf_add_aOf_le D m; omega)
            have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
            have he₃_end : e₃.2 = m := by
              by_contra hne
              rcases lt_or_gt_of_ne (hpt_ne_of_pass m he₃_act hne) with hlo | hhi
              · have := (hrank_below m he₃_act hlo).1; omega
              · have := (hrank_above m he₃_act hhi).1; omega
            have hkm_leR : kOf D m ≤ (actSet D m.succ).card := by
              have := kOf_add_bOf_le D m; omega
            have hs1 : StepAdj D (m.castSucc, slabRank D m.castSucc e₁ + 1) (m.succ, kOf D m) :=
              ⟨m, rfl, rfl, hlt1M, hkm_leR, Or.inr ⟨0, by omega, by omega⟩⟩
            have hs2 : StepAdj D (m.castSucc, slabRank D m.castSucc e₃) (m.succ, kOf D m) :=
              ⟨m, rfl, rfl, le_of_lt (hrank_lt m.castSucc e₃ he₃_act), hkm_leR,
                Or.inl ⟨by omega, by omega⟩⟩
            have hsf3 : sideFace (e₃, false) = f := by
              have hsc3 := (hside_const he₃_E m.castSucc (mem_filter.1 he₃_act).2.1
                (mem_filter.1 he₃_act).2.2).1
              exact hsc3.symm.trans ((Quot.sound (Relation.EqvGen.rel _ _ hs2)).trans
                ((Quot.sound (Relation.EqvGen.rel _ _ hs1)).symm.trans hgapM))
            refine ⟨(e₃, false), mem_product.2 ⟨he₃_E, mem_univ _⟩, by simp, ?_, hsf3⟩
            intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.2) h
            simp only at h'; rw [he₃_end] at h'; exact ne_of_lt hlt h'
      · let m := e₂.2
        have he₂_actM : e₂ ∈ actSet D m.castSucc :=
          hedge_act he₂_E m.castSucc (Fin.lt_def.1 (D.hE e₂ he₂_E)) (le_refl _)
        have hlt2M := hrank_lt m.castSucc e₂ he₂_actM
        have hsc2 := (hside_const he₂_E m.castSucc (Fin.lt_def.1 (D.hE e₂ he₂_E)) (le_refl _)).1
        have hgapM : Quot.mk (FaceRel D) (m.castSucc, slabRank D m.castSucc e₂) = f :=
          hsc2.trans hsf2
        obtain ⟨hrge, hrlt⟩ := hrank_end m he₂_actM rfl
        by_cases hsub : kOf D m < slabRank D m.castSucc e₂
        · obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.castSucc (slabRank D m.castSucc e₂ - 1)
            (lt_trans (by omega) hlt2M)
          have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
          have he₃_end : e₃.2 = m := by
            by_contra hne
            rcases lt_or_gt_of_ne (hpt_ne_of_pass m he₃_act hne) with hlo | hhi
            · have := (hrank_below m he₃_act hlo).1; omega
            · have := (hrank_above m he₃_act hhi).1; omega
          have hsf3 : sideFace (e₃, true) = f := by
            have hsc3 := (hside_const he₃_E m.castSucc (mem_filter.1 he₃_act).2.1
              (mem_filter.1 he₃_act).2.2).2
            rw [← hsc3, ← hgapM]; congr 1; exact Prod.ext rfl (by omega)
          refine ⟨(e₃, true), mem_product.2 ⟨he₃_E, mem_univ _⟩, ?_, by simp, hsf3⟩
          intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.2) h
          simp only at h'; rw [he₃_end] at h'; exact ne_of_lt hgt h'
        · have hbot_rk : slabRank D m.castSucc e₂ = kOf D m := by omega
          by_cases hbm : 0 < bOf D m
          · obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.succ (kOf D m)
              (by have := kOf_add_bOf_le D m; omega)
            have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
            have he₃_start : e₃.1 = m := by
              by_contra hne
              have he₃L := ((pass_iff D m e₃).2 ⟨he₃_act, hne⟩).1
              rcases lt_or_gt_of_ne (hpt_ne_of_passR m he₃_act hne) with hlo | hhi
              · have := hrank_below m he₃L hlo; omega
              · have := hrank_above m he₃L hhi; omega
            have hstep : StepAdj D (m.castSucc, slabRank D m.castSucc e₂)
                (m.succ, slabRank D m.succ e₃) :=
              ⟨m, rfl, rfl, le_of_lt hlt2M, le_of_lt (hrank_lt m.succ e₃ he₃_act),
                Or.inl ⟨by omega, by omega⟩⟩
            have hsf3 : sideFace (e₃, false) = f := by
              have hsc3 := (hside_const he₃_E m.succ (mem_filter.1 he₃_act).2.1
                (mem_filter.1 he₃_act).2.2).1
              exact hsc3.symm.trans ((Quot.sound (Relation.EqvGen.rel _ _ hstep)).symm.trans hgapM)
            refine ⟨(e₃, false), mem_product.2 ⟨he₃_E, mem_univ _⟩, by simp, ?_, hsf3⟩
            intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.1) h
            simp only at h'; rw [he₃_start] at h'; exact ne_of_gt (D.hE e₂ he₂_E) h'
          · have hbm0 : bOf D m = 0 := by omega
            have ham : 0 < aOf D m := by omega
            obtain ⟨e₃, he₃_act, he₃_rk⟩ := hrank_surj m.castSucc (kOf D m + aOf D m - 1)
              (by have := kOf_add_aOf_le D m; omega)
            have he₃_E : e₃ ∈ D.E := (mem_filter.1 he₃_act).1
            have he₃_end : e₃.2 = m := by
              by_contra hne
              rcases lt_or_gt_of_ne (hpt_ne_of_pass m he₃_act hne) with hlo | hhi
              · have := (hrank_below m he₃_act hlo).1; omega
              · have := (hrank_above m he₃_act hhi).1; omega
            have hkm_leR : kOf D m ≤ (actSet D m.succ).card := by
              have := kOf_add_bOf_le D m; omega
            have hs1 : StepAdj D (m.castSucc, slabRank D m.castSucc e₂) (m.succ, kOf D m) :=
              ⟨m, rfl, rfl, le_of_lt hlt2M, hkm_leR, Or.inl ⟨by omega, by omega⟩⟩
            have hs2 : StepAdj D (m.castSucc, slabRank D m.castSucc e₃ + 1) (m.succ, kOf D m) :=
              ⟨m, rfl, rfl, hrank_lt m.castSucc e₃ he₃_act, hkm_leR,
                Or.inr ⟨0, by omega, by omega⟩⟩
            have hsf3 : sideFace (e₃, true) = f := by
              have hsc3 := (hside_const he₃_E m.castSucc (mem_filter.1 he₃_act).2.1
                (mem_filter.1 he₃_act).2.2).2
              exact hsc3.symm.trans ((Quot.sound (Relation.EqvGen.rel _ _ hs2)).trans
                ((Quot.sound (Relation.EqvGen.rel _ _ hs1)).symm.trans hgapM))
            refine ⟨(e₃, true), mem_product.2 ⟨he₃_E, mem_univ _⟩, ?_, by simp, hsf3⟩
            intro h; have h' := congrArg (fun p : (Fin n × Fin n) × Bool => p.1.2) h
            simp only at h'; rw [he₃_end] at h'; exact ne_of_lt hgt h'
    obtain ⟨p₃, hp₃_mem, hp3_1, hp3_2, hp3_f⟩ := hneed3
    let T : Finset ((Fin n × Fin n) × Bool) := {(e₁, true), (e₂, false), p₃}
    have hT_sub : T ⊆ (D.E ×ˢ (Finset.univ : Finset Bool)).filter (fun p => sideFace p = f) := by
      intro p hp
      simp only [T, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_filter.2 ⟨mem_product.2 ⟨he₁_E, mem_univ _⟩, hsf1⟩
      · exact mem_filter.2 ⟨mem_product.2 ⟨he₂_E, mem_univ _⟩, hsf2⟩
      · exact mem_filter.2 ⟨hp₃_mem, hp3_f⟩
    have hT_card : T.card = 3 := by
      dsimp [T]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hp3_2.symm]
      · simp [hp3_1.symm]
    exact hT_card ▸ Finset.card_le_card hT_sub
  have hfOut_mem : fOut ∈ Fset :=
    mem_image.2 ⟨(0, 0), (mem_validGaps D).2 (Nat.zero_le _), rfl⟩
  have hsum3 : 3 * (Fset.card - 1) ≤ 2 * D.E.card := by
    have h1 : 3 * (Fset.erase fOut).card ≤
        ∑ f ∈ Fset.erase fOut,
          ((D.E ×ˢ (Finset.univ : Finset Bool)).filter (fun p => sideFace p = f)).card := by
      calc 3 * (Fset.erase fOut).card = ∑ _ ∈ Fset.erase fOut, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun f hf => hface_ge3 f hf)
    have h2 : ∑ f ∈ Fset.erase fOut,
          ((D.E ×ˢ (Finset.univ : Finset Bool)).filter (fun p => sideFace p = f)).card ≤
        (D.E ×ˢ (Finset.univ : Finset Bool)).card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.2 (fun _ _ => filter_subset _ _))
      · intro a _ b _ hab
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        exact hab ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)
    rw [Finset.card_erase_of_mem hfOut_mem] at h1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at h2
    exact le_trans h1 h2
  have hF_pos : 1 ≤ Fset.card := Finset.card_pos.2 ⟨fOut, hfOut_mem⟩
  omega

private lemma card_maps_eq_zero_on {n q : ℕ} (hq : 0 < q) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun s : Fin n → Fin q => ∀ v ∈ S, s v = ⟨0, hq⟩)).card =
      q ^ (n - S.card) := by
  let z : Fin q := ⟨0, hq⟩
  let A := {s : Fin n → Fin q // ∀ v ∈ S, s v = z}
  let B := {v : Fin n // v ∉ S} → Fin q
  let e : A ≃ B :=
    { toFun := fun s v => s.1 v.1
      invFun := fun f => ⟨fun v => if hv : v ∈ S then z else f ⟨v, hv⟩,
        fun v hv => dite_eq_left hv⟩
      left_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ S
        · simp [hv, hs v hv]
        · simp [hv]
      right_inv := fun f => by
        funext ⟨v, hv⟩; simp [hv] }
  have h1 : (Finset.univ.filter (fun s : Fin n → Fin q => ∀ v ∈ S, s v = z)).card =
      Fintype.card A := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have h2 : Fintype.card {v : Fin n // v ∉ S} = n - S.card := by
    rw [Fintype.card_subtype]
    have hcomp : Finset.univ.filter (fun v : Fin n => v ∉ S) = Finset.univ \ S := by
      ext v; simp
    rw [hcomp]
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [h2]

private lemma restrict_euler {n : ℕ} (D : XDrawing n) (V : Finset (Fin n))
    (E' : Finset (Fin n × Fin n)) (hsub : E' ⊆ D.E)
    (hV : ∀ e ∈ E', e.1 ∈ V ∧ e.2 ∈ V)
    (hcf : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → ¬ Crosses D e₁ e₂) :
    E'.card ≤ 3 * V.card := by
  let m := V.card
  by_cases hm : m = 0
  · have hV0 : V = ∅ := Finset.card_eq_zero.1 hm
    have hE0 : E' = ∅ := by
      ext e; simp only [notMem_empty, iff_false]
      intro he; have := (hV e he).1; rw [hV0] at this; exact notMem_empty _ this
    rw [hE0, card_empty]; omega
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let emb : Fin m ↪o Fin n := V.orderEmbOfFin rfl
    let toIdx (v : Fin n) : Fin m :=
      if hv : v ∈ V then (V.orderIsoOfFin rfl).symm ⟨v, hv⟩ else ⟨0, hm_pos⟩
    have htoIdx_emb : ∀ v (hv : v ∈ V), emb (toIdx v) = v := by
      intro v hv
      dsimp [toIdx, emb]
      rw [dite_eq_left hv]
      exact congrArg Subtype.val ((V.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩)
    let E_sub : Finset (Fin m × Fin m) :=
      E'.image (fun e => (toIdx e.1, toIdx e.2))
    have hE_sub_lt : ∀ p ∈ E_sub, p.1 < p.2 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      have hlt : emb (toIdx e.1) < emb (toIdx e.2) := by
        rw [htoIdx_emb e.1 (hV e he).1, htoIdx_emb e.2 (hV e he).2]
        exact D.hE e (hsub he)
      exact emb.lt_iff_lt.1 hlt
    have hE_sub_card : E_sub.card = E'.card := by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      have he1 : a.1 = b.1 := by
        rw [← htoIdx_emb a.1 (hV a ha).1, ← htoIdx_emb b.1 (hV b hb).1, h1]
      have he2 : a.2 = b.2 := by
        rw [← htoIdx_emb a.2 (hV a ha).2, ← htoIdx_emb b.2 (hV b hb).2, h2]
      exact Prod.ext he1 he2
    let D' : XDrawing m :=
      { pts := fun i => D.pts (emb i)
        hx := D.hx.comp emb.strictMono
        E := E_sub
        hE := hE_sub_lt
        curve := fun p => D.curve (emb p.1, emb p.2)
        hcont := fun p hp => by
          obtain ⟨e, he, rfl⟩ := mem_image.1 hp
          have heq : (emb (toIdx e.1), emb (toIdx e.2)) = e :=
            Prod.ext (htoIdx_emb e.1 (hV e he).1) (htoIdx_emb e.2 (hV e he).2)
          rw [heq]; exact D.hcont e (hsub he)
        hleft := fun p hp => by
          obtain ⟨e, he, rfl⟩ := mem_image.1 hp
          have heq : (emb (toIdx e.1), emb (toIdx e.2)) = e :=
            Prod.ext (htoIdx_emb e.1 (hV e he).1) (htoIdx_emb e.2 (hV e he).2)
          dsimp only; rw [heq, htoIdx_emb e.1 (hV e he).1]; exact D.hleft e (hsub he)
        hright := fun p hp => by
          obtain ⟨e, he, rfl⟩ := mem_image.1 hp
          have heq : (emb (toIdx e.1), emb (toIdx e.2)) = e :=
            Prod.ext (htoIdx_emb e.1 (hV e he).1) (htoIdx_emb e.2 (hV e he).2)
          dsimp only; rw [heq, htoIdx_emb e.2 (hV e he).2]; exact D.hright e (hsub he)
        hnohit := fun p hp k hk1 hk2 => by
          obtain ⟨e, he, rfl⟩ := mem_image.1 hp
          have heq : (emb (toIdx e.1), emb (toIdx e.2)) = e :=
            Prod.ext (htoIdx_emb e.1 (hV e he).1) (htoIdx_emb e.2 (hV e he).2)
          have h1 : e.1 < emb k := by
            rw [← htoIdx_emb e.1 (hV e he).1]; exact emb.lt_iff_lt.2 hk1
          have h2 : emb k < e.2 := by
            rw [← htoIdx_emb e.2 (hV e he).2]; exact emb.lt_iff_lt.2 hk2
          dsimp only; rw [heq]; exact D.hnohit e (hsub he) (emb k) h1 h2 }
    have hcf' : ∀ p₁ ∈ D'.E, ∀ p₂ ∈ D'.E, p₁ ≠ p₂ → ¬ Crosses D' p₁ p₂ := by
      intro p₁ hp₁ p₂ hp₂ hne hcr
      obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hp₁
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hp₂
      have heq1 : (emb (toIdx e₁.1), emb (toIdx e₁.2)) = e₁ :=
        Prod.ext (htoIdx_emb e₁.1 (hV e₁ he₁).1) (htoIdx_emb e₁.2 (hV e₁ he₁).2)
      have heq2 : (emb (toIdx e₂.1), emb (toIdx e₂.2)) = e₂ :=
        Prod.ext (htoIdx_emb e₂.1 (hV e₂ he₂).1) (htoIdx_emb e₂.2 (hV e₂ he₂).2)
      have hne_e : e₁ ≠ e₂ := fun h => hne (by rw [h])
      obtain ⟨x, hx1, hx2, heqx⟩ := hcr
      dsimp only [D'] at hx1 hx2 heqx
      rw [heq1, heq2] at heqx
      rw [htoIdx_emb e₁.1 (hV e₁ he₁).1, htoIdx_emb e₂.1 (hV e₂ he₂).1] at hx1
      rw [htoIdx_emb e₁.2 (hV e₁ he₁).2, htoIdx_emb e₂.2 (hV e₂ he₂).2] at hx2
      exact hcf e₁ he₁ e₂ he₂ hne_e ⟨x, hx1, hx2, heqx⟩
    have := euler_bound_crossing_free D' hcf'
    dsimp [D', m] at this
    rwa [hE_sub_card] at this

private def edgeLt {n : ℕ} (e₁ e₂ : Fin n × Fin n) : Prop :=
  e₁.1 < e₂.1 ∨ (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2)

private lemma crossing_lemma {n : ℕ} (hn : 4 ≤ n) (D : XDrawing n)
    (hnoadj : ∀ e₁ ∈ D.E, ∀ e₂ ∈ D.E, e₁ ≠ e₂ → Crosses D e₁ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    let CR := (D.E ×ˢ D.E).filter (fun p => edgeLt p.1 p.2 ∧ Crosses D p.1 p.2)
    6 * n ≤ D.E.card → D.E.card ^ 3 ≤ 288 * n ^ 2 * CR.card := by
  intro CR h6n
  let q : ℕ := D.E.card / (6 * n)
  have hq_pos : 0 < q := Nat.div_pos h6n (by omega)
  let z : Fin q := ⟨0, hq_pos⟩
  have hstep : ∀ s : Fin n → Fin q,
      (D.E.filter (fun e => s e.1 = z ∧ s e.2 = z)).card ≤
      3 * (Finset.univ.filter (fun v : Fin n => s v = z)).card +
      (CR.filter (fun p => s p.1.1 = z ∧ s p.1.2 = z ∧ s p.2.1 = z ∧ s p.2.2 = z)).card := by
    intro s
    let Vs := Finset.univ.filter (fun v : Fin n => s v = z)
    let Es := D.E.filter (fun e => s e.1 = z ∧ s e.2 = z)
    let CRs := CR.filter (fun p => s p.1.1 = z ∧ s p.1.2 = z ∧ s p.2.1 = z ∧ s p.2.2 = z)
    let E' := Es \ (CRs.image Prod.fst)
    have hcf : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → ¬ Crosses D e₁ e₂ := by
      intro e₁ he₁ e₂ he₂ hne hcr
      have h1s := (mem_sdiff.1 he₁).1
      have h2s := (mem_sdiff.1 he₂).1
      have h1not := (mem_sdiff.1 he₁).2
      have h2not := (mem_sdiff.1 he₂).2
      have h1E := (mem_filter.1 h1s).1
      have h2E := (mem_filter.1 h2s).1
      have h1z := (mem_filter.1 h1s).2
      have h2z := (mem_filter.1 h2s).2
      have hor : edgeLt e₁ e₂ ∨ edgeLt e₂ e₁ := by
        dsimp [edgeLt]
        rcases lt_trichotomy e₁.1 e₂.1 with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_trichotomy e₁.2 e₂.2 with h2 | h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact absurd (Prod.ext h h2) hne
          · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
        · exact Or.inr (Or.inl h)
      rcases hor with hlt | hlt
      · apply h1not
        refine mem_image.2 ⟨(e₁, e₂), mem_filter.2 ⟨mem_filter.2
          ⟨mem_product.2 ⟨h1E, h2E⟩, hlt, hcr⟩, h1z.1, h1z.2, h2z.1, h2z.2⟩, rfl⟩
      · apply h2not
        have hcr' : Crosses D e₂ e₁ := by
          obtain ⟨x, hx1, hx2, heq⟩ := hcr
          exact ⟨x, by rwa [max_comm], by rwa [min_comm], heq.symm⟩
        refine mem_image.2 ⟨(e₂, e₁), mem_filter.2 ⟨mem_filter.2
          ⟨mem_product.2 ⟨h2E, h1E⟩, hlt, hcr'⟩, h2z.1, h2z.2, h1z.1, h1z.2⟩, rfl⟩
    have heul := restrict_euler D Vs E'
      (Subset.trans sdiff_subset (filter_subset _ _))
      (fun e he => by
        have h := (mem_filter.1 (mem_sdiff.1 he).1).2
        exact ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, mem_filter.2 ⟨mem_univ _, h.2⟩⟩)
      hcf
    have hdiff : Es.card ≤ E'.card + CRs.card := by
      have h1 : Es.card ≤ (Es \ (CRs.image Prod.fst)).card + (CRs.image Prod.fst).card :=
        Finset.card_le_card_sdiff_add_card
      exact le_trans h1 (Nat.add_le_add_left Finset.card_image_le _)
    change Es.card ≤ 3 * Vs.card + CRs.card
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Fin q))) (fun s _ => hstep s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsumV : ∑ s : Fin n → Fin q, (Finset.univ.filter (fun v : Fin n => s v = z)).card =
      n * q ^ (n - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ v : Fin n, ∑ s : Fin n → Fin q, (if s v = z then 1 else 0)
        = ∑ v : Fin n,
            (Finset.univ.filter (fun s : Fin n → Fin q =>
              ∀ u ∈ ({v} : Finset (Fin n)), s u = z)).card := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.card_filter]; simp
      _ = ∑ _ : Fin n, q ^ (n - 1) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [card_maps_eq_zero_on hq_pos {v}, card_singleton]
      _ = n * q ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumE : ∑ s : Fin n → Fin q, (D.E.filter (fun e => s e.1 = z ∧ s e.2 = z)).card =
      D.E.card * q ^ (n - 2) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ e ∈ D.E, ∑ s : Fin n → Fin q, (if s e.1 = z ∧ s e.2 = z then 1 else 0)
        = ∑ e ∈ D.E,
            (Finset.univ.filter (fun s : Fin n → Fin q =>
              ∀ u ∈ ({e.1, e.2} : Finset (Fin n)), s u = z)).card := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.card_filter]; simp
      _ = ∑ _ ∈ D.E, q ^ (n - 2) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [card_maps_eq_zero_on hq_pos {e.1, e.2}, card_pair (ne_of_lt (D.hE e he))]
      _ = D.E.card * q ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hsumCR : ∑ s : Fin n → Fin q,
      (CR.filter (fun p => s p.1.1 = z ∧ s p.1.2 = z ∧ s p.2.1 = z ∧ s p.2.2 = z)).card =
      CR.card * q ^ (n - 4) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ p ∈ CR, ∑ s : Fin n → Fin q,
          (if s p.1.1 = z ∧ s p.1.2 = z ∧ s p.2.1 = z ∧ s p.2.2 = z then 1 else 0)
        = ∑ p ∈ CR, (Finset.univ.filter (fun s : Fin n → Fin q =>
            ∀ u ∈ ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)), s u = z)).card := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_filter]; simp
      _ = ∑ _ ∈ CR, q ^ (n - 4) := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hp' := mem_filter.1 hp
          have h1E := (mem_product.1 hp'.1).1
          have h2E := (mem_product.1 hp'.1).2
          have hne_e : p.1 ≠ p.2 := fun h => by
            rcases hp'.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt
          have hadj := hnoadj p.1 h1E p.2 h2E hne_e hp'.2.2
          have hcard4 : ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin n)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
              card_singleton]
            · simp [ne_of_lt (D.hE p.2 h2E)]
            · simp [hadj.2.2.1, hadj.2.2.2]
            · simp [ne_of_lt (D.hE p.1 h1E), hadj.1, hadj.2.1]
          rw [card_maps_eq_zero_on hq_pos, hcard4]
      _ = CR.card * q ^ (n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsumE, hsumV, hsumCR] at hsum
  have hpow2 : q ^ (n - 2) = q ^ 2 * q ^ (n - 4) := by
    rw [← pow_add]; congr 1; omega
  have hpow1 : q ^ (n - 1) = q ^ 3 * q ^ (n - 4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow2, hpow1] at hsum
  have hfactor : (D.E.card * q ^ 2) * q ^ (n - 4) ≤ (3 * n * q ^ 3 + CR.card) * q ^ (n - 4) := by
    calc (D.E.card * q ^ 2) * q ^ (n - 4) = D.E.card * (q ^ 2 * q ^ (n - 4)) := by ring
      _ ≤ 3 * (n * (q ^ 3 * q ^ (n - 4))) + CR.card * q ^ (n - 4) := hsum
      _ = (3 * n * q ^ 3 + CR.card) * q ^ (n - 4) := by ring
  have hmain : D.E.card * q ^ 2 ≤ 3 * n * q ^ 3 + CR.card :=
    Nat.le_of_mul_le_mul_right hfactor (pow_pos hq_pos _)
  have hq_upper : 6 * n * q ≤ D.E.card := Nat.mul_div_le _ _
  have hq_lower : D.E.card ≤ 12 * n * q := by
    have hdiv : D.E.card < 6 * n * (q + 1) :=
      Nat.lt_mul_div_succ D.E.card (show 0 < 6 * n by omega)
    have h2 : 6 * n * (q + 1) ≤ 12 * n * q := by nlinarith
    omega
  have hdiff : D.E.card * q ^ 2 ≤ 2 * CR.card := by
    have h3 : 3 * n * q ^ 3 * 2 ≤ D.E.card * q ^ 2 := by nlinarith
    omega
  have hE3 : (D.E.card : ℤ) ^ 3 ≤ (288 * n ^ 2 * CR.card : ℤ) := by
    have h1 : (D.E.card : ℤ) ≤ 12 * (n : ℤ) * (q : ℤ) := by exact_mod_cast hq_lower
    have h2 : (D.E.card : ℤ) * (q : ℤ) ^ 2 ≤ 2 * (CR.card : ℤ) := by exact_mod_cast hdiff
    have hsq : (D.E.card : ℤ) ^ 2 ≤ 144 * (n : ℤ) ^ 2 * (q : ℤ) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast hE3

private lemma upper_neighbors_bound {n : ℕ} (hn : 4 ≤ n) (pts : Fin n → Pt)
    (hx : StrictMono (fun i => (pts i).1)) :
    let upNbrs (c : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun j => distSq (pts c) (pts j) = 1 ∧ (pts c).2 < (pts j).2)
    ((∑ c : Fin n, (upNbrs c).card : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
  intro upNbrs
  let uEdges (c : Fin n) : Finset (Fin n × Fin n) :=
    (upNbrs c ×ˢ upNbrs c).filter (fun e => e.1 < e.2 ∧ ∀ k ∈ upNbrs c, ¬ (e.1 < k ∧ k < e.2))
  have huEdges_card : ∀ c : Fin n, (upNbrs c).card ≤ (uEdges c).card + 1 := by
    intro c
    let s := upNbrs c
    change s.card ≤ (uEdges c).card + 1
    by_cases hs : s.card ≤ 1
    · omega
    · let emb := s.orderEmbOfFin rfl
      let f : Fin (s.card - 1) → Fin n × Fin n := fun t =>
        (emb ⟨t.val, by omega⟩, emb ⟨t.val + 1, by omega⟩)
      have hf_mem : ∀ t : Fin (s.card - 1), f t ∈ uEdges c := by
        intro t
        refine mem_filter.2 ⟨mem_product.2 ⟨Finset.orderEmbOfFin_mem s rfl _,
          Finset.orderEmbOfFin_mem s rfl _⟩, emb.lt_iff_lt.2 (Fin.lt_def.2 (by dsimp; omega)), ?_⟩
        intro k hk ⟨hk1, hk2⟩
        let iso := s.orderIsoOfFin rfl
        let ik := iso.symm ⟨k, hk⟩
        have hik : emb ik = k := congrArg Subtype.val (iso.apply_symm_apply ⟨k, hk⟩)
        have h1 : (⟨t.val, by omega⟩ : Fin s.card) < ik := emb.lt_iff_lt.1 (by rwa [hik])
        have h2 : ik < ⟨t.val + 1, by omega⟩ := emb.lt_iff_lt.1 (by rwa [hik])
        have h1' := Fin.lt_def.1 h1
        have h2' := Fin.lt_def.1 h2
        dsimp at h1' h2'; omega
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        have hval : t₁.val = t₂.val :=
          congrArg (Fin.val : Fin s.card → ℕ) (emb.injective (congrArg Prod.fst heq))
        exact Fin.ext hval
      have hcard : s.card - 1 ≤ (uEdges c).card := by
        calc s.card - 1 = ((Finset.univ : Finset (Fin (s.card - 1))).image f).card := by
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (uEdges c).card := Finset.card_le_card (fun x hx => by
              obtain ⟨t, _, rfl⟩ := mem_image.1 hx; exact hf_mem t)
      omega
  have huEdges_disj : ∀ c₁ c₂ : Fin n, c₁ ≠ c₂ → Disjoint (uEdges c₁) (uEdges c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := mem_filter.1 h1
    have h2' := mem_filter.1 h2
    have ha1 := mem_filter.1 (mem_product.1 h1'.1).1
    have hb1 := mem_filter.1 (mem_product.1 h1'.1).2
    have ha2 := mem_filter.1 (mem_product.1 h2'.1).1
    have hb2 := mem_filter.1 (mem_product.1 h2'.1).2
    have hu1a := uArc_eq_of_unit_upper ha1.2.1 ha1.2.2
    have hu1b := uArc_eq_of_unit_upper hb1.2.1 hb1.2.2
    have hu2a := uArc_eq_of_unit_upper ha2.2.1 ha2.2.2
    have hu2b := uArc_eq_of_unit_upper hb2.2.1 hb2.2.2
    have hc_ne : pts c₁ ≠ pts c₂ := fun h => hne (hx.injective (congrArg Prod.fst h))
    have heq_x := upper_semicircle_at_most_one_inter hc_ne
      hu1a.1 hu1a.2.1 hu1b.1 hu1b.2.1 hu2a.1 hu2a.2.1 hu2b.1 hu2b.2.1
      (hu1a.2.2.trans hu2a.2.2.symm) (hu1b.2.2.trans hu2b.2.2.symm)
    exact ne_of_lt (hx h1'.2.1) heq_x
  let E : Finset (Fin n × Fin n) := Finset.univ.biUnion uEdges
  have hE_card : E.card = ∑ c : Fin n, (uEdges c).card :=
    Finset.card_biUnion (fun c₁ _ c₂ _ h => huEdges_disj c₁ c₂ h)
  have hsum_le : ∑ c : Fin n, (upNbrs c).card ≤ E.card + n := by
    calc ∑ c : Fin n, (upNbrs c).card ≤ ∑ c : Fin n, ((uEdges c).card + 1) :=
          Finset.sum_le_sum (fun c _ => huEdges_card c)
      _ = (∑ c : Fin n, (uEdges c).card) + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ = E.card + n := by rw [hE_card]
  let centerOf (e : Fin n × Fin n) : Fin n :=
    if h : ∃ c : Fin n, e ∈ uEdges c then Classical.choose h else ⟨0, by omega⟩
  have hcenter_spec : ∀ {e : Fin n × Fin n}, e ∈ E → e ∈ uEdges (centerOf e) := by
    intro e he
    have hex : ∃ c : Fin n, e ∈ uEdges c := by
      obtain ⟨c, _, hc⟩ := mem_biUnion.1 he; exact ⟨c, hc⟩
    dsimp [centerOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hinterval_in_disk : ∀ {c : Fin n} {e : Fin n × Fin n}, e ∈ uEdges c →
      ∀ x : ℝ, (pts e.1).1 ≤ x → x ≤ (pts e.2).1 →
      -1 ≤ x - (pts c).1 ∧ x - (pts c).1 ≤ 1 := by
    intro c e he x hx1 hx2
    have h1 := mem_filter.1 (mem_product.1 (mem_filter.1 he).1).1
    have h2 := mem_filter.1 (mem_product.1 (mem_filter.1 he).1).2
    have hu1 := uArc_eq_of_unit_upper h1.2.1 h1.2.2
    have hu2 := uArc_eq_of_unit_upper h2.2.1 h2.2.2
    constructor <;> linarith
  let D : XDrawing n :=
    { pts := pts
      hx := hx
      E := E
      hE := fun e he => (mem_filter.1 (hcenter_spec he)).2.1
      curve := fun e => uArc (pts (centerOf e))
      hcont := fun e _ => continuous_uArc _
      hleft := fun e he => by
        have h1 := mem_filter.1 (mem_product.1 (mem_filter.1 (hcenter_spec he)).1).1
        exact (uArc_eq_of_unit_upper h1.2.1 h1.2.2).2.2
      hright := fun e he => by
        have h2 := mem_filter.1 (mem_product.1 (mem_filter.1 (hcenter_spec he)).1).2
        exact (uArc_eq_of_unit_upper h2.2.1 h2.2.2).2.2
      hnohit := fun e he k hk1 hk2 heq => by
        let c := centerOf e
        have hec : e ∈ uEdges c := hcenter_spec he
        have hdisk := hinterval_in_disk hec (pts k).1 (le_of_lt (hx hk1)) (le_of_lt (hx hk2))
        have h1sq : 0 ≤ 1 - ((pts k).1 - (pts c).1) ^ 2 := by nlinarith
        have hdist : distSq (pts c) (pts k) = 1 := by
          unfold distSq
          have hy : (pts k).2 - (pts c).2 = Real.sqrt (1 - ((pts k).1 - (pts c).1) ^ 2) := by
            unfold uArc at heq; linarith
          have hsq : ((pts k).2 - (pts c).2) ^ 2 = 1 - ((pts k).1 - (pts c).1) ^ 2 := by
            rw [hy, Real.sq_sqrt h1sq]
          nlinarith
        have hygt : (pts c).2 < (pts k).2 := by
          unfold uArc at heq
          have hgt : 0 < 1 - ((pts k).1 - (pts c).1) ^ 2 := by
            have h1 := mem_filter.1 (mem_product.1 (mem_filter.1 hec).1).1
            have h2 := mem_filter.1 (mem_product.1 (mem_filter.1 hec).1).2
            have hu1 := uArc_eq_of_unit_upper h1.2.1 h1.2.2
            have hu2 := uArc_eq_of_unit_upper h2.2.1 h2.2.2
            have hlt1 : (pts e.1).1 < (pts k).1 := hx hk1
            have hlt2 : (pts k).1 < (pts e.2).1 := hx hk2
            nlinarith
          have hsqrt_pos : 0 < Real.sqrt (1 - ((pts k).1 - (pts c).1) ^ 2) := Real.sqrt_pos.2 hgt
          linarith
        have hk_nbr : k ∈ upNbrs c := mem_filter.2 ⟨mem_univ _, hdist, hygt⟩
        exact (mem_filter.1 hec).2.2 k hk_nbr ⟨hk1, hk2⟩ }
  have hsame_circle_disj : ∀ {c : Fin n} {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ uEdges c → e₂ ∈ uEdges c → e₁ ≠ e₂ →
      ∀ x : ℝ, ¬ (max (pts e₁.1).1 (pts e₂.1).1 < x ∧ x < min (pts e₁.2).1 (pts e₂.2).1) := by
    intro c e₁ e₂ h1 h2 hne x ⟨hx1, hx2⟩
    have h1' := mem_filter.1 h1
    have h2' := mem_filter.1 h2
    have ha1 := (mem_product.1 h1'.1).1
    have hb1 := (mem_product.1 h1'.1).2
    have ha2 := (mem_product.1 h2'.1).1
    have hb2 := (mem_product.1 h2'.1).2
    have hlt12 : e₁.1 < e₂.2 := hx.lt_iff_lt.1 (lt_trans (lt_of_le_of_lt (le_max_left _ _) hx1)
      (lt_of_lt_of_le hx2 (min_le_right _ _)))
    have hlt21 : e₂.1 < e₁.2 := hx.lt_iff_lt.1 (lt_trans (lt_of_le_of_lt (le_max_right _ _) hx1)
      (lt_of_lt_of_le hx2 (min_le_left _ _)))
    rcases lt_trichotomy e₁.1 e₂.1 with h | h | h
    · exact h1'.2.2 e₂.1 ha2 ⟨h, hlt21⟩
    · rcases lt_trichotomy e₁.2 e₂.2 with h' | h' | h'
      · exact h2'.2.2 e₁.2 hb1 ⟨by rw [← h]; exact h1'.2.1, h'⟩
      · exact hne (Prod.ext h h')
      · exact h1'.2.2 e₂.2 hb2 ⟨by rw [h]; exact h2'.2.1, h'⟩
    · exact h2'.2.2 e₁.1 ha1 ⟨h, hlt12⟩
  have hcross_diff_center : ∀ {e₁ e₂ : Fin n × Fin n}, e₁ ∈ E → e₂ ∈ E → e₁ ≠ e₂ →
      Crosses D e₁ e₂ → centerOf e₁ ≠ centerOf e₂ := by
    intro e₁ e₂ h1 h2 hne ⟨x, hx1, hx2, _⟩ heq
    have hc1 := hcenter_spec h1
    have hc2 := hcenter_spec h2
    rw [heq] at hc1
    exact hsame_circle_disj hc1 hc2 hne x ⟨hx1, hx2⟩
  have hnoadj : ∀ e₁ ∈ D.E, ∀ e₂ ∈ D.E, e₁ ≠ e₂ → Crosses D e₁ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro e₁ h1 e₂ h2 hne hcr
    have hc_ne : centerOf e₁ ≠ centerOf e₂ := hcross_diff_center h1 h2 hne hcr
    have hpt_ne : pts (centerOf e₁) ≠ pts (centerOf e₂) :=
      fun h => hc_ne (hx.injective (congrArg Prod.fst h))
    obtain ⟨x, hx1, hx2, heqx⟩ := hcr
    have hdx1 := hinterval_in_disk (hcenter_spec h1) x
      (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx1))
      (le_of_lt (lt_of_lt_of_le hx2 (min_le_left _ _)))
    have hdx2 := hinterval_in_disk (hcenter_spec h2) x
      (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx1))
      (le_of_lt (lt_of_lt_of_le hx2 (min_le_right _ _)))
    have hchk : ∀ v : Fin n,
        (pts v).1 ≠ x →
        D.curve e₁ (pts v).1 = (pts v).2 →
        D.curve e₂ (pts v).1 = (pts v).2 →
        (-1 ≤ (pts v).1 - (pts (centerOf e₁)).1 ∧ (pts v).1 - (pts (centerOf e₁)).1 ≤ 1) →
        (-1 ≤ (pts v).1 - (pts (centerOf e₂)).1 ∧ (pts v).1 - (pts (centerOf e₂)).1 ≤ 1) →
        False := by
      intro v hvn he1 he2 hd1 hd2
      exact hvn (upper_semicircle_at_most_one_inter hpt_ne hd1.1 hd1.2 hdx1.1 hdx1.2
        hd2.1 hd2.2 hdx2.1 hdx2.2 (he1.trans he2.symm) heqx)
    have hd11 := hinterval_in_disk (hcenter_spec h1) (pts e₁.1).1 (le_refl _)
      (le_of_lt (hx (D.hE e₁ h1)))
    have hd12 := hinterval_in_disk (hcenter_spec h1) (pts e₁.2).1
      (le_of_lt (hx (D.hE e₁ h1))) (le_refl _)
    have hd21 := hinterval_in_disk (hcenter_spec h2) (pts e₂.1).1 (le_refl _)
      (le_of_lt (hx (D.hE e₂ h2)))
    have hd22 := hinterval_in_disk (hcenter_spec h2) (pts e₂.2).1
      (le_of_lt (hx (D.hE e₂ h2))) (le_refl _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have hvn : (pts e₁.1).1 ≠ x := ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hx1)
      exact hchk e₁.1 hvn (D.hleft e₁ h1) (heq ▸ D.hleft e₂ h2) hd11 (heq ▸ hd21)
    · intro heq
      have hvn : (pts e₁.1).1 ≠ x := ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hx1)
      exact hchk e₁.1 hvn (D.hleft e₁ h1) (heq ▸ D.hright e₂ h2) hd11 (heq ▸ hd22)
    · intro heq
      have hvn : (pts e₁.2).1 ≠ x := ne_of_gt (lt_of_lt_of_le hx2 (min_le_left _ _))
      exact hchk e₁.2 hvn (D.hright e₁ h1) (heq ▸ D.hleft e₂ h2) hd12 (heq ▸ hd21)
    · intro heq
      have hvn : (pts e₁.2).1 ≠ x := ne_of_gt (lt_of_lt_of_le hx2 (min_le_left _ _))
      exact hchk e₁.2 hvn (D.hright e₁ h1) (heq ▸ D.hright e₂ h2) hd12 (heq ▸ hd22)
  let CR := (D.E ×ˢ D.E).filter (fun p => edgeLt p.1 p.2 ∧ Crosses D p.1 p.2)
  have hCR_le : CR.card ≤ n * n := by
    let pairOf (p : (Fin n × Fin n) × (Fin n × Fin n)) : Fin n × Fin n :=
      (min (centerOf p.1) (centerOf p.2), max (centerOf p.1) (centerOf p.2))
    have hinj : Set.InjOn pairOf (CR : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := mem_filter.1 (Finset.mem_coe.1 hp₁)
      have hp₂' := mem_filter.1 (Finset.mem_coe.1 hp₂)
      have h1a := (mem_product.1 hp₁'.1).1
      have h1b := (mem_product.1 hp₁'.1).2
      have h2a := (mem_product.1 hp₂'.1).1
      have h2b := (mem_product.1 hp₂'.1).2
      have hne1 : p₁.1 ≠ p₁.2 := fun h => by
        rcases hp₁'.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt
      have hcne1 := hcross_diff_center h1a h1b hne1 hp₁'.2.2
      obtain ⟨x₁, hx1a, hx1b, hcx1⟩ := hp₁'.2.2
      obtain ⟨x₂, hx2a, hx2b, hcx2⟩ := hp₂'.2.2
      have hmin_eq : min (centerOf p₁.1) (centerOf p₁.2) = min (centerOf p₂.1) (centerOf p₂.2) :=
        congrArg Prod.fst heq
      have hmax_eq : max (centerOf p₁.1) (centerOf p₁.2) = max (centerOf p₂.1) (centerOf p₂.2) :=
        congrArg Prod.snd heq
      have hmatch : (centerOf p₁.1 = centerOf p₂.1 ∧ centerOf p₁.2 = centerOf p₂.2) ∨
          (centerOf p₁.1 = centerOf p₂.2 ∧ centerOf p₁.2 = centerOf p₂.1) := by
        rcases le_total (centerOf p₁.1) (centerOf p₁.2) with h1 | h1 <;>
        rcases le_total (centerOf p₂.1) (centerOf p₂.2) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2] at hmin_eq
          rw [max_eq_right h1, max_eq_right h2] at hmax_eq
          exact Or.inl ⟨hmin_eq, hmax_eq⟩
        · rw [min_eq_left h1, min_eq_right h2] at hmin_eq
          rw [max_eq_right h1, max_eq_left h2] at hmax_eq
          exact Or.inr ⟨hmin_eq, hmax_eq⟩
        · rw [min_eq_right h1, min_eq_left h2] at hmin_eq
          rw [max_eq_left h1, max_eq_right h2] at hmax_eq
          exact Or.inr ⟨hmax_eq, hmin_eq⟩
        · rw [min_eq_right h1, min_eq_right h2] at hmin_eq
          rw [max_eq_left h1, max_eq_left h2] at hmax_eq
          exact Or.inl ⟨hmax_eq, hmin_eq⟩
      have hpt_ne : pts (centerOf p₁.1) ≠ pts (centerOf p₁.2) :=
        fun h => hcne1 (hx.injective (congrArg Prod.fst h))
      have hd1a := hinterval_in_disk (hcenter_spec h1a) x₁
        (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx1a))
        (le_of_lt (lt_of_lt_of_le hx1b (min_le_left _ _)))
      have hd1b := hinterval_in_disk (hcenter_spec h1b) x₁
        (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx1a))
        (le_of_lt (lt_of_lt_of_le hx1b (min_le_right _ _)))
      have hd2a := hinterval_in_disk (hcenter_spec h2a) x₂
        (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx2a))
        (le_of_lt (lt_of_lt_of_le hx2b (min_le_left _ _)))
      have hd2b := hinterval_in_disk (hcenter_spec h2b) x₂
        (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx2a))
        (le_of_lt (lt_of_lt_of_le hx2b (min_le_right _ _)))
      rcases hmatch with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
      · have hx_eq : x₁ = x₂ := upper_semicircle_at_most_one_inter hpt_ne
          hd1a.1 hd1a.2 (hm1 ▸ hd2a.1) (hm1 ▸ hd2a.2)
          hd1b.1 hd1b.2 (hm2 ▸ hd2b.1) (hm2 ▸ hd2b.2)
          hcx1 (by dsimp [D] at hcx2 ⊢; rw [hm1, hm2]; exact hcx2)
        have he1_eq : p₁.1 = p₂.1 := by
          by_contra hne
          have h1c := hcenter_spec h1a
          have h2c := hcenter_spec h2a
          rw [hm1] at h1c
          exact hsame_circle_disj h1c h2c hne x₁
            ⟨max_lt (lt_of_le_of_lt (le_max_left _ _) hx1a)
              (by rw [hx_eq]; exact lt_of_le_of_lt (le_max_left _ _) hx2a),
             lt_min (lt_of_lt_of_le hx1b (min_le_left _ _))
              (by rw [hx_eq]; exact lt_of_lt_of_le hx2b (min_le_left _ _))⟩
        have he2_eq : p₁.2 = p₂.2 := by
          by_contra hne
          have h1c := hcenter_spec h1b
          have h2c := hcenter_spec h2b
          rw [hm2] at h1c
          exact hsame_circle_disj h1c h2c hne x₁
            ⟨max_lt (lt_of_le_of_lt (le_max_right _ _) hx1a)
              (by rw [hx_eq]; exact lt_of_le_of_lt (le_max_right _ _) hx2a),
             lt_min (lt_of_lt_of_le hx1b (min_le_right _ _))
              (by rw [hx_eq]; exact lt_of_lt_of_le hx2b (min_le_right _ _))⟩
        exact Prod.ext he1_eq he2_eq
      · have hx_eq : x₁ = x₂ := upper_semicircle_at_most_one_inter hpt_ne
          hd1a.1 hd1a.2 (hm1 ▸ hd2b.1) (hm1 ▸ hd2b.2)
          hd1b.1 hd1b.2 (hm2 ▸ hd2a.1) (hm2 ▸ hd2a.2)
          hcx1 (by dsimp [D] at hcx2 ⊢; rw [hm1, hm2]; exact hcx2.symm)
        have he1_eq : p₁.1 = p₂.2 := by
          by_contra hne
          have h1c := hcenter_spec h1a
          have h2c := hcenter_spec h2b
          rw [hm1] at h1c
          exact hsame_circle_disj h1c h2c hne x₁
            ⟨max_lt (lt_of_le_of_lt (le_max_left _ _) hx1a)
              (by rw [hx_eq]; exact lt_of_le_of_lt (le_max_right _ _) hx2a),
             lt_min (lt_of_lt_of_le hx1b (min_le_left _ _))
              (by rw [hx_eq]; exact lt_of_lt_of_le hx2b (min_le_right _ _))⟩
        have he2_eq : p₁.2 = p₂.1 := by
          by_contra hne
          have h1c := hcenter_spec h1b
          have h2c := hcenter_spec h2a
          rw [hm2] at h1c
          exact hsame_circle_disj h1c h2c hne x₁
            ⟨max_lt (lt_of_le_of_lt (le_max_right _ _) hx1a)
              (by rw [hx_eq]; exact lt_of_le_of_lt (le_max_left _ _) hx2a),
             lt_min (lt_of_lt_of_le hx1b (min_le_right _ _))
              (by rw [hx_eq]; exact lt_of_lt_of_le hx2b (min_le_left _ _))⟩
        exfalso
        have hlt1 := hp₁'.2.1
        have hlt2 := hp₂'.2.1
        rw [he1_eq, he2_eq] at hlt1
        dsimp [edgeLt] at hlt1 hlt2
        rcases hlt1 with h1 | ⟨h1, h1'⟩ <;> rcases hlt2 with h2 | ⟨h2, h2'⟩
        · exact lt_asymm h1 h2
        · rw [h2] at h1; exact lt_irrefl _ h1
        · rw [h1] at h2; exact lt_irrefl _ h2
        · exact lt_asymm h1' h2'
    calc CR.card = (CR.image pairOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (subset_univ _)
      _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hE_real : (E.card : ℝ) ≤ 7 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    by_cases h6 : 6 * n ≤ E.card
    · have hcr_nat := crossing_lemma hn D hnoadj h6
      have hE3_nat : E.card ^ 3 ≤ 288 * n ^ 4 := by
        calc E.card ^ 3 ≤ 288 * n ^ 2 * CR.card := hcr_nat
          _ ≤ 288 * n ^ 2 * (n * n) := Nat.mul_le_mul_left _ hCR_le
          _ = 288 * n ^ 4 := by ring
      have hcast : (E.card : ℝ) ^ 3 ≤ 288 * (n : ℝ) ^ 4 := by exact_mod_cast hE3_nat
      have hr3 : ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = (n : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
      have h73 : (7 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = 343 * (n : ℝ) ^ 4 := by
        rw [mul_pow, hr3]; ring
      have hle3 : (E.card : ℝ) ^ 3 ≤ (7 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by
        rw [h73]; nlinarith [pow_nonneg (le_of_lt hn_pos) 4]
      by_contra hgt
      push Not at hgt
      have hnn : 0 ≤ 7 * (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
      have : (7 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 < (E.card : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hgt hnn (by norm_num)
      linarith
    · have hle : (E.card : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast (show E.card ≤ 6 * n by omega)
      linarith
  have hsum_real : ((∑ c : Fin n, (upNbrs c).card : ℕ) : ℝ) ≤ (E.card : ℝ) + (n : ℝ) := by
    exact_mod_cast hsum_le
  linarith

private theorem unit_distance_upper :
    Boundless.Problems.Reserve.UnitDistanceOrder.Upper := by
  refine ⟨8, fun n P hinj => ?_⟩
  by_cases hn4 : n < 4
  · have hcard : Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P ≤ n * n := by
      unfold Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs
      calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
            Finset.card_le_card (filter_subset _ _)
        _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs]
    · have : (Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P : ℝ) ≤ 1 := by
        exact_mod_cast (show Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P ≤ 1 by omega)
      norm_num; linarith
    · have : (Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P : ℝ) ≤ 4 := by
        exact_mod_cast (show Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P ≤ 4 by omega)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      linarith
    · have : (Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P : ℝ) ≤ 9 := by
        exact_mod_cast (show Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P ≤ 9 by omega)
      have h1 : (3 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 3) := by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (3 : ℝ) ^ ((4 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
  · have hn : 4 ≤ n := by omega
    obtain ⟨c, s, hcs, hQx, hQy⟩ := exists_good_rotation P hinj
    let Q : Fin n → Pt := fun i => (c * (P i).1 - s * (P i).2, s * (P i).1 + c * (P i).2)
    have hQ_dist : ∀ i j, distSq (Q i) (Q j) = distSq (P i) (P j) := by
      intro i j
      dsimp [Q, distSq]
      have h : ((c * (P i).1 - s * (P i).2) - (c * (P j).1 - s * (P j).2)) ^ 2 +
          ((s * (P i).1 + c * (P i).2) - (s * (P j).1 + c * (P j).2)) ^ 2 =
          (c ^ 2 + s ^ 2) * (((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2) := by ring
      rw [h, hcs, one_mul]
    have hQx_inj : Function.Injective (fun i => (Q i).1) := fun i j h => by
      by_contra hne; exact hQx i j hne h
    let xs : Finset ℝ := Finset.univ.image (fun i => (Q i).1)
    have hxs_card : xs.card = n := by
      rw [Finset.card_image_of_injective _ hQx_inj, Finset.card_univ, Fintype.card_fin]
    let isoX := xs.orderIsoOfFin hxs_card
    let permFun : Fin n → Fin n := fun k => Classical.choose (mem_image.1 (isoX k).2)
    have hpermFun_spec : ∀ k : Fin n, (Q (permFun k)).1 = (isoX k).1 :=
      fun k => (Classical.choose_spec (mem_image.1 (isoX k).2)).2
    have hinj_p : Function.Injective permFun := fun a b hab => by
      have ha := hpermFun_spec a
      have hb := hpermFun_spec b
      rw [hab] at ha
      exact isoX.injective (Subtype.ext (ha.symm.trans hb))
    let perm : Equiv.Perm (Fin n) :=
      Equiv.ofBijective permFun ⟨hinj_p, Finite.injective_iff_surjective.1 hinj_p⟩
    let pts : Fin n → Pt := fun k => Q (perm k)
    have hpts_x : StrictMono (fun k => (pts k).1) := fun a b hab => by
      dsimp only
      have ha : (pts a).1 = (isoX a).1 := hpermFun_spec a
      have hb : (pts b).1 = (isoX b).1 := hpermFun_spec b
      rw [ha, hb]
      exact isoX.strictMono hab
    have hpts_y : ∀ i j, i ≠ j → (pts i).2 ≠ (pts j).2 := fun i j h =>
      hQy (perm i) (perm j) (fun h' => h (perm.injective h'))
    have hup := upper_neighbors_bound hn pts hpts_x
    let pts' : Fin n → Pt := fun k => ((pts k).1, -(pts k).2)
    have hdown := upper_neighbors_bound hn pts' hpts_x
    let ordPairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun x => x.1 ≠ x.2 ∧ distSq (pts x.1) (pts x.2) = 1)
    have hord_eq :
        ordPairs.card = 2 * Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P := by
      let U1 := Finset.univ.filter (fun x : Fin n × Fin n =>
        x.1 < x.2 ∧ distSq (pts x.1) (pts x.2) = 1)
      let U2 := Finset.univ.filter (fun x : Fin n × Fin n =>
        x.2 < x.1 ∧ distSq (pts x.1) (pts x.2) = 1)
      have hU_union : ordPairs = U1 ∪ U2 := by
        ext x; simp only [ordPairs, U1, U2, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨h, hd⟩
          · exact Or.inr ⟨h, hd⟩
        · rintro (⟨h, hd⟩ | ⟨h, hd⟩)
          · exact ⟨ne_of_lt h, hd⟩
          · exact ⟨ne_of_gt h, hd⟩
      have hU_disj : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]
        intro x h1 h2; exact lt_asymm (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1
      have hU2_eq : U2.card = U1.card := by
        refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
        · intro x hx
          have hx' := mem_filter.1 hx
          refine mem_filter.2 ⟨mem_univ _, hx'.2.1, ?_⟩
          dsimp [distSq] at hx' ⊢; linarith
        · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro x hx
          have hx' := mem_filter.1 hx
          refine ⟨(x.2, x.1), mem_filter.2 ⟨mem_univ _, hx'.2.1, ?_⟩, rfl⟩
          dsimp [distSq] at hx' ⊢; linarith
      have hU1_eq : U1.card = Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P := by
        unfold Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs
        refine Finset.card_bij
          (fun x _ => if perm x.1 < perm x.2 then (perm x.1, perm x.2) else (perm x.2, perm x.1))
          ?_ ?_ ?_
        · intro x hx
          have hx' := mem_filter.1 hx
          have hdP : distSq (P (perm x.1)) (P (perm x.2)) = 1 := by
            rw [← hQ_dist]; exact hx'.2.2
          have hne : perm x.1 ≠ perm x.2 := fun h => ne_of_lt hx'.2.1 (perm.injective h)
          split_ifs with hlt
          · exact mem_filter.2 ⟨mem_univ _, hlt, hdP⟩
          · refine mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hlt) hne.symm, ?_⟩
            dsimp [distSq] at hdP ⊢; linarith
        · intro a ha b hb heq
          have ha' := mem_filter.1 ha
          have hb' := mem_filter.1 hb
          split_ifs at heq with h1 h2 h2
          · exact Prod.ext (perm.injective (congrArg Prod.fst heq))
              (perm.injective (congrArg Prod.snd heq))
          · exfalso
            have e1 := perm.injective (congrArg Prod.fst heq)
            have e2 := perm.injective (congrArg Prod.snd heq)
            rw [e1, e2] at ha'; exact lt_asymm ha'.2.1 hb'.2.1
          · exfalso
            have e1 := perm.injective (congrArg Prod.fst heq)
            have e2 := perm.injective (congrArg Prod.snd heq)
            rw [e2, e1] at ha'; exact lt_asymm ha'.2.1 hb'.2.1
          · exact Prod.ext (perm.injective (congrArg Prod.snd heq))
              (perm.injective (congrArg Prod.fst heq))
        · intro y hy
          have hy' := mem_filter.1 hy
          let i1 := perm.symm y.1
          let i2 := perm.symm y.2
          have hne : i1 ≠ i2 := fun h => ne_of_lt hy'.2.1 (by simpa [i1, i2] using congrArg perm h)
          have hdQ : distSq (pts i1) (pts i2) = 1 := by
            dsimp [pts, i1, i2]; rw [perm.apply_symm_apply, perm.apply_symm_apply, hQ_dist]
            exact hy'.2.2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(i1, i2), mem_filter.2 ⟨mem_univ _, hlt, hdQ⟩, ?_⟩
            simp [i1, i2, hy'.2.1]
          · refine ⟨(i2, i1), mem_filter.2 ⟨mem_univ _, hgt, ?_⟩, ?_⟩
            · dsimp [distSq] at hdQ ⊢; linarith
            · simp [i1, i2, not_lt.2 (le_of_lt hy'.2.1)]
      rw [hU_union, Finset.card_union_of_disjoint hU_disj, hU2_eq, hU1_eq]; ring
    let upSet (q : Fin n → Pt) (c : Fin n) : Finset (Fin n) :=
      Finset.univ.filter (fun j => distSq (q c) (q j) = 1 ∧ (q c).2 < (q j).2)
    have hord_sum : ordPairs.card =
        (∑ c : Fin n, (upSet pts c).card) + (∑ c : Fin n, (upSet pts' c).card) := by
      have h1 : ordPairs.card = ∑ c : Fin n,
          (Finset.univ.filter (fun j : Fin n => c ≠ j ∧ distSq (pts c) (pts j) = 1)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
        · intro x hx
          have hx' := mem_filter.1 hx
          exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hx'.2⟩⟩
        · intro a _ b _ h
          exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
        · intro ⟨c, j⟩ hcj
          have h := (mem_filter.1 (mem_sigma.1 hcj).2).2
          exact ⟨(c, j), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hdisj : Disjoint (upSet pts c) (upSet pts' c) := by
        rw [Finset.disjoint_left]
        intro j h1' h2'
        have a := (mem_filter.1 h1').2.2
        have b := (mem_filter.1 h2').2.2
        dsimp [pts'] at b; linarith
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext j
      simp only [upSet, mem_union, mem_filter, mem_univ, true_and]
      dsimp only [pts', distSq]
      have hsq : (-(pts c).2 - -(pts j).2) ^ 2 = ((pts c).2 - (pts j).2) ^ 2 := by ring
      rw [hsq]
      constructor
      · rintro ⟨hne, hd⟩
        rcases lt_or_gt_of_ne (hpts_y c j hne) with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, by linarith⟩
      · rintro (⟨hd, h⟩ | ⟨hd, h⟩)
        · exact ⟨fun heq => by subst heq; exact lt_irrefl _ h, hd⟩
        · exact ⟨fun heq => by subst heq; linarith, hd⟩
    have h2u : (2 : ℝ) * (Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P : ℝ) ≤
        16 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have heq : (ordPairs.card : ℝ) =
          ((∑ c : Fin n, (upSet pts c).card : ℕ) : ℝ) +
          ((∑ c : Fin n, (upSet pts' c).card : ℕ) : ℝ) := by
        exact_mod_cast hord_sum
      have heq2 : (ordPairs.card : ℝ) =
          2 * (Boundless.Problems.Reserve.UnitDistanceOrder.unitPairs P : ℝ) := by
        exact_mod_cast hord_eq
      linarith
    linarith

end UnitDistanceUpperProof

theorem BR.solution : Boundless.Problems.Reserve.UnitDistanceOrder.Upper :=
  UnitDistanceUpperProof.unit_distance_upper

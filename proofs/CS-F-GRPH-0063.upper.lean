import Boundless.Problems.Zip.HigherOrderCheeger
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Boundless.Problems.Zip.HigherOrderCheeger

namespace HigherOrderCheegerUpper

open Classical

private lemma ite_of_true {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => False.elim (hn h)

private lemma ite_of_false {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (h hp)

private def reach {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen G.Adj

private lemma reach_symm {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (h : reach G u v) : reach G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head ((G.adj_comm _ _).mp hab) ih

private lemma const_on_reach {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ)
    (he : energy G f ≤ 0) {u v : Fin n} (h : reach G u v) : f u = f v := by
  have hadj : ∀ x y : Fin n, G.Adj x y → f x = f y := by
    intro x y hxy
    have hsum_nonneg : ∀ a : Fin n,
        0 ≤ ∑ b : Fin n, if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ) := by
      intro a
      exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    have hle : (if G.Adj x y then (f x - f y) ^ 2 else (0 : ℝ)) ≤
        ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ) := by
      have h1 : (if G.Adj x y then (f x - f y) ^ 2 else (0 : ℝ)) ≤
          ∑ b : Fin n, if G.Adj x b then (f x - f b) ^ 2 else (0 : ℝ) :=
        Finset.single_le_sum (f := fun b => if G.Adj x b then (f x - f b) ^ 2 else (0 : ℝ))
          (fun b _ => by split_ifs <;> positivity) (Finset.mem_univ y)
      have h2 : (∑ b : Fin n, if G.Adj x b then (f x - f b) ^ 2 else (0 : ℝ)) ≤
          ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ) :=
        Finset.single_le_sum
          (f := fun a => ∑ b : Fin n, if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ))
          (fun a _ => hsum_nonneg a) (Finset.mem_univ x)
      linarith
    have hzero : (∑ a : Fin n, ∑ b : Fin n,
        if G.Adj a b then (f a - f b) ^ 2 else (0 : ℝ)) ≤ 0 := by
      unfold energy at he
      linarith
    have hsq : (f x - f y) ^ 2 ≤ 0 := by
      have := le_trans hle hzero
      simpa [hxy] using this
    have hsq0 : (f x - f y) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq0]
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hadj _ _ hab)

private noncomputable def compSet {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter (fun u => reach G v u)

private lemma mem_compSet_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n) :
    u ∈ compSet G v ↔ reach G v u := by
  classical
  simp [compSet]

private lemma compSet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (compSet G v).Nonempty :=
  ⟨v, (mem_compSet_iff G v v).mpr Relation.ReflTransGen.refl⟩

private lemma compSet_boundary_zero {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    boundary G (compSet G v) = 0 := by
  classical
  unfold boundary
  have hemp : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 ∈ compSet G v ∧ p.2 ∉ compSet G v ∧ G.Adj p.1 p.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    rcases hp with ⟨h1, h2, hadj⟩
    have hr1 : reach G v p.1 := (mem_compSet_iff G v p.1).mp h1
    have hr2 : reach G v p.2 := Relation.ReflTransGen.tail hr1 hadj
    exact h2 ((mem_compSet_iff G v p.2).mpr hr2)
  rw [hemp]
  simp

private lemma compSet_eq_or_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    compSet G u = compSet G v ∨ Disjoint (compSet G u) (compSet G v) := by
  by_cases h : reach G u v
  · left
    ext w
    simp only [mem_compSet_iff]
    exact ⟨fun huw => Relation.ReflTransGen.trans (reach_symm G h) huw,
      fun hvw => Relation.ReflTransGen.trans h hvw⟩
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact h (Relation.ReflTransGen.trans ((mem_compSet_iff G u w).mp hwu)
      (reach_symm G ((mem_compSet_iff G v w).mp hwv)))

private lemma rhoLe_zero_of_lambdaLe_zero {n k : ℕ} (G : SimpleGraph (Fin n))
    (hlam : LambdaLe G k 0) : RhoLe G k 0 := by
  classical
  rcases hlam with ⟨fs, hlin, hspan⟩
  let comps : Finset (Finset (Fin n)) := Finset.univ.image (compSet G)
  have hcomp_ne : ∀ c : comps, c.1.Nonempty := by
    rintro ⟨c, hc⟩
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
    exact compSet_nonempty G v
  let rep : comps → Fin n := fun c => Classical.choose (hcomp_ne c)
  have hrep_mem : ∀ c : comps, rep c ∈ c.1 := fun c => Classical.choose_spec (hcomp_ne c)
  let phi : (Fin n → ℝ) →ₗ[ℝ] (comps → ℝ) :=
    { toFun := fun f c => f (rep c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlin_phi : LinearIndependent ℝ (fun i : Fin k => phi (fs i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let g : Fin n → ℝ := ∑ i : Fin k, a i • fs i
    have hg_mem : g ∈ Submodule.span ℝ (Set.range fs) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, rfl⟩
    have hg_en : energy G g ≤ 0 := by
      have := hspan g hg_mem
      simpa using this
    have hg_zero : g = 0 := by
      funext v
      have hcv : compSet G v ∈ comps := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      let c : comps := ⟨compSet G v, hcv⟩
      have hrv : reach G v (rep c) := (mem_compSet_iff G v (rep c)).mp (hrep_mem c)
      have hEq : g v = g (rep c) := const_on_reach G g hg_en hrv
      have hval : g (rep c) = (∑ i : Fin k, a i • phi (fs i)) c := by
        simp [g, phi]
      rw [hEq, hval, ha]
      rfl
    exact (Fintype.linearIndependent_iff.mp hlin) a hg_zero
  have hk_le : k ≤ comps.card := by
    have hcard := hlin_phi.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hcard
    exact hcard
  rcases Finset.exists_subset_card_eq hk_le with ⟨sub, hsub, hcard⟩
  let e : Fin k ≃ sub := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i => (e i).1, ?_, ?_, ?_⟩
  · intro i
    exact hcomp_ne ⟨(e i).1, hsub (e i).2⟩
  · intro i j hij
    dsimp only
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    rcases Finset.mem_image.mp (hsub (e i).2) with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp (hsub (e j).2) with ⟨v, _, hv⟩
    rw [← hu, ← hv]
    rcases compSet_eq_or_disjoint G u v with heq | hdisj
    · exact False.elim (hne (by rw [← hu, ← hv, heq]))
    · exact hdisj
  · intro i
    dsimp only
    rcases Finset.mem_image.mp (hsub (e i).2) with ⟨u, _, hu⟩
    rw [← hu, compSet_boundary_zero]
    simp

private noncomputable def wdot {n : ℕ} (G : SimpleGraph (Fin n)) (f g : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, (G.degree v : ℝ) * f v * g v

private lemma wdot_comm {n : ℕ} (G : SimpleGraph (Fin n)) (f g : Fin n → ℝ) :
    wdot G f g = wdot G g f := by
  unfold wdot
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma wdot_add_left {n : ℕ} (G : SimpleGraph (Fin n)) (f₁ f₂ g : Fin n → ℝ) :
    wdot G (f₁ + f₂) g = wdot G f₁ g + wdot G f₂ g := by
  unfold wdot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

private lemma wdot_sub_left {n : ℕ} (G : SimpleGraph (Fin n)) (f₁ f₂ g : Fin n → ℝ) :
    wdot G (f₁ - f₂) g = wdot G f₁ g - wdot G f₂ g := by
  unfold wdot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by simp only [Pi.sub_apply]; ring

private lemma wdot_smul_left {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) (f g : Fin n → ℝ) :
    wdot G (c • f) g = c * wdot G f g := by
  unfold wdot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma wdot_sum_left {n : ℕ} {ι : Type*} (G : SimpleGraph (Fin n)) (s : Finset ι)
    (f : ι → (Fin n → ℝ)) (g : Fin n → ℝ) :
    wdot G (∑ i ∈ s, f i) g = ∑ i ∈ s, wdot G (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [wdot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wdot_add_left, ih, Finset.sum_insert ha]

private lemma wdot_self_eq {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) :
    wdot G f f = weightedNormSq G f := by
  unfold wdot weightedNormSq
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma wdot_self_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hni : NoIsolated G)
    (f : Fin n → ℝ) (hf : f ≠ 0) : 0 < wdot G f f := by
  have hex : ∃ v : Fin n, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  rcases hex with ⟨v, hv⟩
  have hdv : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hni v
  have hterm : 0 < (G.degree v : ℝ) * f v * f v := by
    have hsq : 0 < f v * f v := mul_self_pos.mpr hv
    nlinarith
  have hle : (G.degree v : ℝ) * f v * f v ≤ wdot G f f := by
    unfold wdot
    refine Finset.single_le_sum (f := fun u => (G.degree u : ℝ) * f u * f u) (fun u _ => ?_)
      (Finset.mem_univ v)
    have hdu : (0 : ℝ) ≤ (G.degree u : ℝ) := by positivity
    have hsq : 0 ≤ f u * f u := mul_self_nonneg _
    nlinarith
  linarith

private lemma weighted_gram_schmidt {n k : ℕ} (G : SimpleGraph (Fin n)) (hni : NoIsolated G)
    (fs : Fin k → (Fin n → ℝ)) (hlin : LinearIndependent ℝ fs) :
    ∃ gs : Fin k → (Fin n → ℝ),
      (∀ i, gs i ∈ Submodule.span ℝ (Set.range fs)) ∧
      (∀ i j, wdot G (gs i) (gs j) = if i = j then 1 else 0) := by
  have hrec : ∀ m : ℕ, (hm : m ≤ k) →
      ∃ gs : Fin m → (Fin n → ℝ),
        (∀ i, gs i ∈ Submodule.span ℝ
          (Set.range (fun j : Fin m => fs ⟨j.1, by omega⟩))) ∧
        (∀ i j, wdot G (gs i) (gs j) = if i = j then 1 else 0) ∧
        (∀ j : Fin m, fs ⟨j.1, by omega⟩ ∈ Submodule.span ℝ (Set.range gs)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hmk
      rcases ih (by omega) with ⟨gs, hgs_span, hgs_orth, hfs_span⟩
      let f : Fin n → ℝ := fs ⟨m, hmk⟩
      let u : Fin n → ℝ := f - ∑ i : Fin m, wdot G f (gs i) • gs i
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hf_eq : f = ∑ i : Fin m, wdot G f (gs i) • gs i := sub_eq_zero.mp hu0
        have hf_mem : f ∈ Submodule.span ℝ
            (Set.range (fun j : Fin m => fs ⟨j.1, by omega⟩)) := by
          rw [hf_eq]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgs_span i)
        rw [Submodule.mem_span_range_iff_exists_fun] at hf_mem
        rcases hf_mem with ⟨c, hc⟩
        let a : Fin k → ℝ := fun r =>
          if hr : r.1 < m then c ⟨r.1, hr⟩
          else if r.1 = m then -1 else 0
        have hsum0 : ∑ r : Fin k, a r • fs r = 0 := by
          have hsplit : ∑ r : Fin k, a r • fs r =
              (∑ j : Fin m, c j • fs ⟨j.1, by omega⟩) + (-1 : ℝ) • f := by
            classical
            let S1 : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => r.1 < m)
            let p : Fin k := ⟨m, hmk⟩
            have hp_not : p ∉ S1 := by simp [S1, p]
            have hrest : ∀ r : Fin k, r ∉ insert p S1 → a r • fs r = 0 := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                not_or, S1, p] at hr
              have hne : r.1 ≠ m := fun h => hr.1 (Fin.ext h)
              simp [a, hr.2, hne]
            rw [← Finset.sum_subset (Finset.subset_univ (insert p S1))
              (fun r _ hr => hrest r hr)]
            rw [Finset.sum_insert hp_not]
            have hap : a p = -1 := by simp [a, p]
            rw [hap, add_comm]
            congr 1
            refine Finset.sum_bij (fun (r : Fin k) (hr : r ∈ S1) =>
                (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin m))
              (fun _ _ => Finset.mem_univ _)
              (fun r₁ _ r₂ _ heq => Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [S1, j.2], rfl⟩)
              (fun r hr => ?_)
            have hrm : r.1 < m := (Finset.mem_filter.mp hr).2
            simp [a, hrm]
          rw [hsplit, hc]
          simp [f]
        have ha0 := (Fintype.linearIndependent_iff.mp hlin) a hsum0
        have hneg : a ⟨m, hmk⟩ = -1 := by simp [a]
        linarith [ha0 ⟨m, hmk⟩]
      have hu_pos : 0 < wdot G u u := wdot_self_pos G hni u hu_ne
      let s : ℝ := Real.sqrt (wdot G u u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      let gnew : Fin n → ℝ := s⁻¹ • u
      have hu_orth : ∀ i : Fin m, wdot G u (gs i) = 0 := by
        intro i
        simp only [u, wdot_sub_left, wdot_sum_left, wdot_smul_left, hgs_orth]
        simp
      have hgnew_self : wdot G gnew gnew = 1 := by
        simp only [gnew, wdot_smul_left, wdot_comm G u (s⁻¹ • u)]
        have hsq : s * s = wdot G u u := Real.mul_self_sqrt (le_of_lt hu_pos)
        field_simp [ne_of_gt hs_pos]
        linarith
      let gs' : Fin (m + 1) → (Fin n → ℝ) := fun i =>
        if hi : i.1 < m then gs ⟨i.1, hi⟩ else gnew
      have hsub_span : Submodule.span ℝ (Set.range (fun j : Fin m => fs ⟨j.1, by omega⟩)) ≤
          Submodule.span ℝ (Set.range (fun j : Fin (m + 1) => fs ⟨j.1, by omega⟩)) := by
        refine Submodule.span_mono ?_
        rintro x ⟨j, rfl⟩
        exact ⟨⟨j.1, by omega⟩, rfl⟩
      refine ⟨gs', ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.1 < m
        · simp only [gs', hi, dite_true]
          exact hsub_span (hgs_span ⟨i.1, hi⟩)
        · simp only [gs', hi, dite_false, gnew]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩
          · exact Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (hsub_span (hgs_span j))
      · intro i j
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [gs', hi, hj, dite_true, hgs_orth]
          by_cases heq : i = j
          · subst heq; simp
          · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h =>
              heq (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
            simp [heq, hne]
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          simp only [gs', hi, hj, dite_true, dite_false, hne, ite_false]
          rw [wdot_comm, show gnew = s⁻¹ • u from rfl, wdot_smul_left, hu_orth]
          ring
        · have hne : i ≠ j := fun h => hi (h ▸ hj)
          simp only [gs', hi, hj, dite_true, dite_false, hne, ite_false]
          rw [show gnew = s⁻¹ • u from rfl, wdot_smul_left, hu_orth]
          ring
        · have heq : i = j := Fin.ext (by omega)
          simp only [gs', hj, dite_false, heq, ite_true]
          exact hgnew_self
      · intro j
        have hgs_sub : Submodule.span ℝ (Set.range gs) ≤ Submodule.span ℝ (Set.range gs') := by
          refine Submodule.span_mono ?_
          rintro x ⟨i, rfl⟩
          refine ⟨⟨i.1, by omega⟩, ?_⟩
          simp [gs', i.2]
        by_cases hj : j.1 < m
        · exact hgs_sub (hfs_span ⟨j.1, hj⟩)
        · have hjm : j.1 = m := by omega
          have hfeq : fs ⟨j.1, by omega⟩ = s • gnew + ∑ i : Fin m, wdot G f (gs i) • gs i := by
            have h1 : s • gnew = u := by
              simp only [gnew, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
            rw [h1]
            have hf1 : fs ⟨j.1, by omega⟩ = f := by congr 1; exact Fin.ext hjm
            rw [hf1]
            simp [u]
          rw [hfeq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
          · refine Submodule.subset_span ⟨⟨m, by omega⟩, ?_⟩
            simp [gs']
          · exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (hgs_sub (Submodule.subset_span ⟨i, rfl⟩))
  rcases hrec k le_rfl with ⟨gs, hspan, horth, _⟩
  refine ⟨gs, ?_, horth⟩
  intro i
  convert hspan i using 2

private def eucDot {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, x i * y i

private def eucNormSq {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (x i) ^ 2

private noncomputable def eucNorm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  Real.sqrt (eucNormSq x)

private lemma eucNormSq_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ eucNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma eucNorm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

private lemma eucNorm_sq {k : ℕ} (x : Fin k → ℝ) : (eucNorm x) ^ 2 = eucNormSq x :=
  Real.sq_sqrt (eucNormSq_nonneg x)

private lemma eucNormSq_eq_zero_iff {k : ℕ} (x : Fin k → ℝ) : eucNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : (x i) ^ 2 ≤ eucNormSq x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have h0 : (x i) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp h0
  · intro h
    subst h
    simp [eucNormSq]

private lemma eucNorm_pos_of_ne_zero {k : ℕ} {x : Fin k → ℝ} (hx : x ≠ 0) :
    0 < eucNorm x := by
  refine Real.sqrt_pos.mpr ?_
  have hne : eucNormSq x ≠ 0 := fun h => hx ((eucNormSq_eq_zero_iff x).mp h)
  exact lt_of_le_of_ne (eucNormSq_nonneg x) hne.symm

private lemma eucNormSq_smul {k : ℕ} (c : ℝ) (x : Fin k → ℝ) :
    eucNormSq (c • x) = c ^ 2 * eucNormSq x := by
  unfold eucNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma eucNorm_smul {k : ℕ} (c : ℝ) (x : Fin k → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  rw [eucNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma eucDot_le_eucNorm_mul {k : ℕ} (x y : Fin k → ℝ) :
    |eucDot x y| ≤ eucNorm x * eucNorm y := by
  have hcs : (eucDot x y) ^ 2 ≤ eucNormSq x * eucNormSq y := by
    unfold eucDot eucNormSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h1 : |eucDot x y| = Real.sqrt ((eucDot x y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1]
  calc
    Real.sqrt ((eucDot x y) ^ 2) ≤ Real.sqrt (eucNormSq x * eucNormSq y) :=
      Real.sqrt_le_sqrt hcs
    _ = eucNorm x * eucNorm y := Real.sqrt_mul (eucNormSq_nonneg x) _

private lemma eucNorm_add_le {k : ℕ} (x y : Fin k → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsq : eucNormSq (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    have hexp : eucNormSq (x + y) = eucNormSq x + 2 * eucDot x y + eucNormSq y := by
      unfold eucNormSq eucDot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    have hdot : eucDot x y ≤ eucNorm x * eucNorm y :=
      le_trans (le_abs_self _) (eucDot_le_eucNorm_mul x y)
    rw [hexp]
    have hx := eucNorm_sq x
    have hy := eucNorm_sq y
    nlinarith
  have h2 : Real.sqrt (eucNormSq (x + y)) ≤ Real.sqrt ((eucNorm x + eucNorm y) ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))] at h2

private lemma eucNorm_sub_comm {k : ℕ} (x y : Fin k → ℝ) :
    eucNorm (x - y) = eucNorm (y - x) := by
  unfold eucNorm eucNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private lemma eucNorm_sub_le {k : ℕ} (x y z : Fin k → ℝ) :
    eucNorm (x - z) ≤ eucNorm (x - y) + eucNorm (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact eucNorm_add_le (x - y) (y - z)

private lemma abs_eucNorm_sub_le {k : ℕ} (x y : Fin k → ℝ) :
    |eucNorm x - eucNorm y| ≤ eucNorm (x - y) := by
  rw [abs_le]
  constructor
  · have h1 : eucNorm y ≤ eucNorm (y - x) + eucNorm x := by
      have : y = (y - x) + x := by abel
      calc eucNorm y = eucNorm ((y - x) + x) := by rw [← this]
        _ ≤ eucNorm (y - x) + eucNorm x := eucNorm_add_le _ _
    rw [eucNorm_sub_comm] at h1
    linarith
  · have h2 : eucNorm x ≤ eucNorm (x - y) + eucNorm y := by
      have : x = (x - y) + y := by abel
      calc eucNorm x = eucNorm ((x - y) + y) := by rw [← this]
        _ ≤ eucNorm (x - y) + eucNorm y := eucNorm_add_le _ _
    linarith

private lemma radial_dist_mul_le {k : ℕ} (x y : Fin k → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    eucNorm x * eucNorm ((eucNorm x)⁻¹ • x - (eucNorm y)⁻¹ • y) ≤ 2 * eucNorm (x - y) := by
  have hnx : 0 < eucNorm x := eucNorm_pos_of_ne_zero hx
  have hny : 0 < eucNorm y := eucNorm_pos_of_ne_zero hy
  have hsc : eucNorm x * eucNorm ((eucNorm x)⁻¹ • x - (eucNorm y)⁻¹ • y) =
      eucNorm (x - (eucNorm x / eucNorm y) • y) := by
    have h1 : eucNorm (eucNorm x • ((eucNorm x)⁻¹ • x - (eucNorm y)⁻¹ • y)) =
        eucNorm x * eucNorm ((eucNorm x)⁻¹ • x - (eucNorm y)⁻¹ • y) := by
      rw [eucNorm_smul, abs_of_pos hnx]
    rw [← h1]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [ne_of_gt hnx, ne_of_gt hny]
  rw [hsc]
  have htri : eucNorm (x - (eucNorm x / eucNorm y) • y) ≤
      eucNorm (x - y) + eucNorm (y - (eucNorm x / eucNorm y) • y) :=
    eucNorm_sub_le x y ((eucNorm x / eucNorm y) • y)
  have h2 : y - (eucNorm x / eucNorm y) • y = (1 - eucNorm x / eucNorm y) • y := by
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2, eucNorm_smul] at htri
  have h3 : |1 - eucNorm x / eucNorm y| * eucNorm y = |eucNorm y - eucNorm x| := by
    have hmul : (1 - eucNorm x / eucNorm y) * eucNorm y = eucNorm y - eucNorm x := by
      field_simp [ne_of_gt hny]
    rw [← hmul, abs_mul, abs_of_pos hny]
  rw [h3, abs_sub_comm] at htri
  linarith [abs_eucNorm_sub_le x y]

private def eucBall {k : ℕ} (c : Fin k → ℝ) (R : ℝ) : Set (Fin k → ℝ) :=
  { x | eucNormSq (x - c) ≤ R ^ 2 }

private lemma eucBall_measurable {k : ℕ} (c : Fin k → ℝ) (R : ℝ) :
    MeasurableSet (eucBall c R) := by
  have hcont : Continuous (fun x : Fin k → ℝ => eucNormSq (x - c)) := by
    unfold eucNormSq
    fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma eucBall_volume_pos_and_ne_top {m : ℕ} (c : Fin (m + 1) → ℝ) {R : ℝ} (hR : 0 < R) :
    0 < MeasureTheory.volume (eucBall c R) ∧ MeasureTheory.volume (eucBall c R) ≠ ⊤ := by
  have hk : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let r : ℝ := R / (m + 1 : ℝ)
  have hr : 0 < r := div_pos hR hk
  let innerBox : Set (Fin (m + 1) → ℝ) :=
    Set.univ.pi (fun i => Set.Icc (c i - r) (c i + r))
  let outerBox : Set (Fin (m + 1) → ℝ) :=
    Set.univ.pi (fun i => Set.Icc (c i - R) (c i + R))
  have hsub1 : innerBox ⊆ eucBall c R := by
    intro x hx
    change eucNormSq (x - c) ≤ R ^ 2
    unfold eucNormSq
    have hterm : ∀ i : Fin (m + 1), (x i - c i) ^ 2 ≤ r ^ 2 := by
      intro i
      have hi := hx i (Set.mem_univ i)
      have h1 : -(r) ≤ x i - c i := by linarith [hi.1]
      have h2 : x i - c i ≤ r := by linarith [hi.2]
      nlinarith
    calc
      ∑ i : Fin (m + 1), (x i - c i) ^ 2 ≤ ∑ _i : Fin (m + 1), r ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (m + 1 : ℝ) * r ^ 2 := by simp
      _ = R ^ 2 / (m + 1 : ℝ) := by simp only [r]; field_simp [ne_of_gt hk]
      _ ≤ R ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        exact div_le_self (sq_nonneg R) hm1
  have hsub2 : eucBall c R ⊆ outerBox := by
    intro x hx i _
    have hle : (x i - c i) ^ 2 ≤ eucNormSq (x - c) := by
      change ((x - c) i) ^ 2 ≤ ∑ j : Fin (m + 1), ((x - c) j) ^ 2
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((x - c) j)) (Finset.mem_univ i)
    have hsq : (x i - c i) ^ 2 ≤ R ^ 2 := le_trans hle hx
    have h1 : -(R) ≤ x i - c i := by nlinarith
    have h2 : x i - c i ≤ R := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have hvol_in : 0 < MeasureTheory.volume innerBox := by
    rw [MeasureTheory.volume_pi_pi]
    rw [pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hvol_out : MeasureTheory.volume outerBox ≠ ⊤ := by
    rw [MeasureTheory.volume_pi_pi]
    refine ENNReal.prod_ne_top fun i _ => ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact ⟨lt_of_lt_of_le hvol_in (MeasureTheory.measure_mono hsub1),
    ne_top_of_le_ne_top hvol_out (MeasureTheory.measure_mono hsub2)⟩

private lemma eucBall_translate_diff {k : ℕ} (c₁ c₂ : Fin k → ℝ) (R : ℝ) :
    MeasureTheory.volume (eucBall c₁ R \ eucBall c₂ R) =
      MeasureTheory.volume (eucBall (0 : Fin k → ℝ) R \ eucBall (c₂ - c₁) R) := by
  have hpre : (fun x : Fin k → ℝ => x + c₁) ⁻¹' (eucBall c₁ R \ eucBall c₂ R) =
      eucBall (0 : Fin k → ℝ) R \ eucBall (c₂ - c₁) R := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, eucBall, Set.mem_ofPred_eq, sub_zero]
    have h1 : x + c₁ - c₁ = x := by abel
    have h2 : x + c₁ - c₂ = x - (c₂ - c₁) := by abel
    rw [h1, h2]
  rw [← hpre, MeasureTheory.measure_preimage_add_right]

private lemma eucBall_translate {k : ℕ} (c : Fin k → ℝ) (R : ℝ) :
    MeasureTheory.volume (eucBall c R) = MeasureTheory.volume (eucBall (0 : Fin k → ℝ) R) := by
  have hpre : (fun x : Fin k → ℝ => x + c) ⁻¹' (eucBall c R) = eucBall (0 : Fin k → ℝ) R := by
    ext x
    simp only [Set.mem_preimage, eucBall, Set.mem_ofPred_eq, sub_zero]
    have h1 : x + c - c = x := by abel
    rw [h1]
  rw [← hpre, MeasureTheory.measure_preimage_add_right]

private noncomputable def householderMap {m : ℕ} (w : Fin (m + 1) → ℝ) (sgn : ℝ) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  { toFun := fun x => sgn • (x - (2 * eucDot x w / eucNormSq w) • w)
    map_add' := fun x y => by
      funext i
      have hdot : eucDot (x + y) w = eucDot x w + eucDot y w := by
        unfold eucDot
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hdot]
      ring
    map_smul' := fun c x => by
      funext i
      have hdot : eucDot (c • x) w = c * eucDot x w := by
        unfold eucDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, hdot]
      ring }

private lemma householder_props {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : eucNormSq w ≠ 0)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    (∀ x, householderMap w sgn (householderMap w sgn x) = x) ∧
    (∀ x, eucNormSq (householderMap w sgn x) = eucNormSq x) ∧
    |LinearMap.det (householderMap w sgn)| = 1 := by
  have hrefl_dot : ∀ x, eucDot (x - (2 * eucDot x w / eucNormSq w) • w) w = -eucDot x w := by
    intro x
    let c : ℝ := 2 * eucDot x w / eucNormSq w
    have hsub : eucDot (x - c • w) w = eucDot x w - c * eucDot w w := by
      unfold eucDot
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hww : eucDot w w = eucNormSq w := by
      unfold eucDot eucNormSq
      exact Finset.sum_congr rfl fun i _ => by ring
    change eucDot (x - c • w) w = -eucDot x w
    rw [hsub, hww]
    simp only [c]
    field_simp [hw]
    ring
  have hinv : ∀ x, householderMap w sgn (householderMap w sgn x) = x := by
    intro x
    let r : Fin (m + 1) → ℝ := x - (2 * eucDot x w / eucNormSq w) • w
    have hdot_sr : eucDot (sgn • r) w = sgn * eucDot r w := by
      unfold eucDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    funext i
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk]
    change sgn * (sgn * r i - 2 * eucDot (sgn • r) w / eucNormSq w * w i) = x i
    rw [hdot_sr, hrefl_dot x]
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : sgn * (sgn * (x i - 2 * eucDot x w / eucNormSq w * w i) -
        2 * (sgn * -eucDot x w) / eucNormSq w * w i) = sgn ^ 2 * x i := by ring
    rw [h1, hsgn, one_mul]
  have horth : ∀ x, eucNormSq (householderMap w sgn x) = eucNormSq x := by
    intro x
    let c : ℝ := 2 * eucDot x w / eucNormSq w
    have h1 : eucNormSq (householderMap w sgn x) = sgn ^ 2 * eucNormSq (x - c • w) := by
      simpa [householderMap, c] using eucNormSq_smul sgn (x - c • w)
    rw [h1, hsgn, one_mul]
    have h2 : eucNormSq (x - c • w) = eucNormSq x - 2 * c * eucDot x w + c ^ 2 * eucNormSq w := by
      unfold eucNormSq eucDot
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2]
    simp only [c]
    field_simp [hw]
    ring
  have hdet : |LinearMap.det (householderMap w sgn)| = 1 := by
    have hcomp : (householderMap w sgn).comp (householderMap w sgn) = LinearMap.id :=
      LinearMap.ext fun x => hinv x
    have hsq : (LinearMap.det (householderMap w sgn)) ^ 2 = 1 := by
      calc
        (LinearMap.det (householderMap w sgn)) ^ 2 =
            LinearMap.det (householderMap w sgn) * LinearMap.det (householderMap w sgn) := sq _
        _ = LinearMap.det ((householderMap w sgn).comp (householderMap w sgn)) :=
          (LinearMap.det_comp _ _).symm
        _ = LinearMap.det (LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) := by
          rw [hcomp]
        _ = 1 := LinearMap.det_id
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · rw [h1, abs_one]
    · rw [h2, abs_neg, abs_one]
  exact ⟨hinv, horth, hdet⟩

private lemma eucBall_rotate_diff {m : ℕ} (z : Fin (m + 1) → ℝ) (R : ℝ) :
    MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R \ eucBall z R) =
      MeasureTheory.volume
        (eucBall (0 : Fin (m + 1) → ℝ) R \
          eucBall (eucNorm z • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : eucNorm (0 : Fin (m + 1) → ℝ) = 0 := by simp [eucNorm, eucNormSq]
    rw [h0, zero_smul]
  · have hd : 0 < eucNorm z := eucNorm_pos_of_ne_zero hz
    let d : ℝ := eucNorm z
    have hd_ne : d ≠ 0 := ne_of_gt hd
    let u : Fin (m + 1) → ℝ := d⁻¹ • z
    let e0 : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ)
    have hu_sq : eucNormSq u = 1 := by
      rw [eucNormSq_smul]
      have hdsq : d ^ 2 = eucNormSq z := eucNorm_sq z
      rw [← hdsq]
      field_simp [hd_ne]
    have he0_sq : eucNormSq e0 = 1 := by
      unfold eucNormSq
      simp [e0, Pi.single_apply]
    have hdot_ue0 : eucDot u e0 = u 0 := by
      unfold eucDot
      simp [e0, Pi.single_apply]
    have hex : ∃ (H : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)),
        (∀ x, H (H x) = x) ∧ (∀ x, eucNormSq (H x) = eucNormSq x) ∧
        |LinearMap.det H| = 1 ∧ H z = d • e0 := by
      by_cases hu0 : u 0 ≤ 0
      · let w : Fin (m + 1) → ℝ := u - e0
        have hw_sq : eucNormSq w = 2 - 2 * u 0 := by
          have hexp : eucNormSq (u - e0) = eucNormSq u - 2 * eucDot u e0 + eucNormSq e0 := by
            unfold eucNormSq eucDot
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          rw [hexp, hu_sq, he0_sq, hdot_ue0]
          ring
        have hw_ne : eucNormSq w ≠ 0 := by linarith
        rcases householder_props w hw_ne 1 (by norm_num) with ⟨hinv, horth, hdet⟩
        refine ⟨householderMap w 1, hinv, horth, hdet, ?_⟩
        have hdot_uw : eucDot u w = 1 - u 0 := by
          have h1 : eucDot u (u - e0) = eucDot u u - eucDot u e0 := by
            unfold eucDot
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          have huu : eucDot u u = eucNormSq u := by
            unfold eucDot eucNormSq
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1, huu, hu_sq, hdot_ue0]
        have hHu : householderMap w 1 u = e0 := by
          funext i
          simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdot_uw, hw_sq]
          have hfrac : 2 * (1 - u 0) / (2 - 2 * u 0) = 1 := by
            have h1 : 2 - 2 * u 0 = 2 * (1 - u 0) := by ring
            rw [h1, div_self (by linarith)]
          rw [hfrac, one_mul]
          simp [w]
        have hz_eq : z = d • u := by
          funext i
          simp only [u, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne]
        rw [hz_eq, map_smul, hHu]
      · push Not at hu0
        let w : Fin (m + 1) → ℝ := u + e0
        have hw_sq : eucNormSq w = 2 + 2 * u 0 := by
          have hexp : eucNormSq (u + e0) = eucNormSq u + 2 * eucDot u e0 + eucNormSq e0 := by
            unfold eucNormSq eucDot
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
          rw [hexp, hu_sq, he0_sq, hdot_ue0]
          ring
        have hw_ne : eucNormSq w ≠ 0 := by linarith
        rcases householder_props w hw_ne (-1) (by norm_num) with ⟨hinv, horth, hdet⟩
        refine ⟨householderMap w (-1), hinv, horth, hdet, ?_⟩
        have hdot_uw : eucDot u w = 1 + u 0 := by
          have h1 : eucDot u (u + e0) = eucDot u u + eucDot u e0 := by
            unfold eucDot
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
          have huu : eucDot u u = eucNormSq u := by
            unfold eucDot eucNormSq
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1, huu, hu_sq, hdot_ue0]
        have hHu : householderMap w (-1) u = e0 := by
          funext i
          simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdot_uw, hw_sq]
          have hfrac : 2 * (1 + u 0) / (2 + 2 * u 0) = 1 := by
            have hne : 2 + 2 * u 0 ≠ 0 := by linarith
            have h1 : 2 + 2 * u 0 = 2 * (1 + u 0) := by ring
            rw [h1, div_self (by linarith)]
          rw [hfrac, one_mul]
          simp [w]
        have hz_eq : z = d • u := by
          funext i
          simp only [u, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne]
        rw [hz_eq, map_smul, hHu]
    rcases hex with ⟨H, hinv, horth, hdet, hHz⟩
    have himg : H '' (eucBall 0 R \ eucBall z R) = eucBall 0 R \ eucBall (d • e0) R := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · change eucNormSq (H x - 0) ≤ R ^ 2
          rw [sub_zero, horth]
          simpa [eucBall] using hx1
        · intro hmem
          apply hx2
          change eucNormSq (x - z) ≤ R ^ 2
          have h3 : eucNormSq (H (x - z)) = eucNormSq (x - z) := horth (x - z)
          rw [← h3, map_sub, hHz]
          exact hmem
      · rintro ⟨hy1, hy2⟩
        refine ⟨H y, ⟨?_, ?_⟩, hinv y⟩
        · change eucNormSq (H y - 0) ≤ R ^ 2
          rw [sub_zero, horth]
          simpa [eucBall] using hy1
        · intro hmem
          apply hy2
          change eucNormSq (y - d • e0) ≤ R ^ 2
          have h3 : eucNormSq (H (H y - z)) = eucNormSq (H y - z) := horth (H y - z)
          rw [map_sub, hinv, hHz] at h3
          rw [h3]
          exact hmem
    have hvol := MeasureTheory.Measure.addHaar_image_linearMap
      MeasureTheory.volume H (eucBall 0 R \ eucBall z R)
    rw [himg, hdet, ENNReal.ofReal_one, one_mul] at hvol
    exact hvol.symm

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    have h3 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    linarith
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg] at hsq
  have h4 : (1 / 4 : ℝ) * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
    mul_le_mul_of_nonneg_right hsq (le_of_lt hpos)
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h4
  linarith

private lemma one_sub_inv_pow_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (m + 1 : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbase : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    have := Real.add_one_le_exp (1 / (m : ℝ))
    linarith
  have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    calc
      (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
      _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hm_pos]
  have hle4 : (1 + 1 / (m : ℝ)) ^ m ≤ 4 := le_trans hpow exp_one_le_four
  have hinv_eq : 1 - 1 / (m + 1 : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hm_pos, hm1]
    ring
  rw [hinv_eq, inv_pow]
  have hp : 0 < (1 + 1 / (m : ℝ)) ^ m := by positivity
  exact (le_inv_comm₀ (by norm_num) hp).mpr (by simpa using hle4)

private lemma vol_ball_diff_upper {m : ℕ} (d R : ℝ) (hd : 0 ≤ d) :
    MeasureTheory.volume
        (eucBall (0 : Fin (m + 1) → ℝ) R \
          eucBall (d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R) ≤
      ENNReal.ofReal d * MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he_symm_mp :
      MeasureTheory.MeasurePreserving e.symm MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let S_diff : Set (ℝ × (Fin m → ℝ)) :=
    e.symm ⁻¹' (eucBall (0 : Fin (m + 1) → ℝ) R \
      eucBall (d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R)
  have hvol_diff :
      MeasureTheory.volume
          (eucBall (0 : Fin (m + 1) → ℝ) R \
            eucBall (d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R) =
        MeasureTheory.volume S_diff :=
    (he_symm_mp.measure_preimage
      ((eucBall_measurable (0 : Fin (m + 1) → ℝ) R).diff
        (eucBall_measurable _ R)).nullMeasurableSet).symm
  have hnorm_symm : ∀ p : ℝ × (Fin m → ℝ),
      eucNormSq (e.symm p) = p.1 ^ 2 + eucNormSq p.2 := by
    intro p
    unfold eucNormSq
    rw [Fin.sum_univ_succ]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hnorm_shift : ∀ p : ℝ × (Fin m → ℝ),
      eucNormSq (e.symm p - d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) =
        (p.1 - d) ^ 2 + eucNormSq p.2 := by
    intro p
    unfold eucNormSq
    rw [Fin.sum_univ_succ]
    congr 1
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succ_ne_zero]
  rw [hvol_diff]
  have hmeas : MeasurableSet S_diff :=
    ((eucBall_measurable (0 : Fin (m + 1) → ℝ) R).diff
      (eucBall_measurable _ R)).preimage e.symm.measurable
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hmeas]
  have hslice : ∀ y : Fin m → ℝ,
      MeasureTheory.volume ((fun t : ℝ => (t, y)) ⁻¹' S_diff) ≤
        (eucBall (0 : Fin m → ℝ) R).indicator (fun _ => ENNReal.ofReal d) y := by
    intro y
    by_cases hy : y ∈ eucBall (0 : Fin m → ℝ) R
    · rw [Set.indicator_of_mem hy]
      have hy_le : eucNormSq y ≤ R ^ 2 := by simpa [eucBall] using hy
      let h : ℝ := Real.sqrt (R ^ 2 - eucNormSq y)
      have hh_nonneg : 0 ≤ h := Real.sqrt_nonneg _
      have hh_sq : h ^ 2 = R ^ 2 - eucNormSq y := Real.sq_sqrt (by linarith only [hy_le])
      have hsub : (fun t : ℝ => (t, y)) ⁻¹' S_diff ⊆ Set.Icc (-h) (d - h) := by
        intro t ht
        have ht_mem : e.symm (t, y) ∈ eucBall (0 : Fin (m + 1) → ℝ) R \
            eucBall (d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R := ht
        have ht1 : t ^ 2 + eucNormSq y ≤ R ^ 2 := by
          have h0 : eucNormSq (e.symm (t, y) - (0 : Fin (m + 1) → ℝ)) ≤ R ^ 2 := ht_mem.1
          rw [sub_zero, hnorm_symm] at h0
          exact h0
        have ht2 : ¬ ((t - d) ^ 2 + eucNormSq y ≤ R ^ 2) := by
          intro hc
          have h0 :
              eucNormSq (e.symm (t, y) - d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) ≤ R ^ 2 := by
            rw [hnorm_shift]
            exact hc
          exact ht_mem.2 h0
        have ht_sq : t ^ 2 ≤ h ^ 2 := by linarith only [ht1, hh_sq]
        have ht_ge_nh : -h ≤ t := by nlinarith only [ht_sq, hh_nonneg]
        have ht_le_h : t ≤ h := by nlinarith only [ht_sq, hh_nonneg]
        have ht_lt : t ≤ d - h := by
          by_contra hcontra
          push Not at hcontra
          have htd1 : -h < t - d := by linarith only [hcontra]
          have htd2 : t - d ≤ h := by linarith only [ht_le_h, hd]
          have htd_sq : (t - d) ^ 2 ≤ h ^ 2 := by nlinarith only [htd1, htd2]
          exact ht2 (by linarith only [htd_sq, hh_sq])
        exact ⟨ht_ge_nh, ht_lt⟩
      calc
        MeasureTheory.volume ((fun t : ℝ => (t, y)) ⁻¹' S_diff) ≤
            MeasureTheory.volume (Set.Icc (-h) (d - h)) :=
          MeasureTheory.measure_mono hsub
        _ = ENNReal.ofReal ((d - h) - (-h)) := Real.volume_Icc
        _ = ENNReal.ofReal d := by ring_nf
    · rw [Set.indicator_of_notMem hy]
      have hemp : (fun t : ℝ => (t, y)) ⁻¹' S_diff = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro ht
        have ht_mem : e.symm (t, y) ∈ eucBall (0 : Fin (m + 1) → ℝ) R \
            eucBall (d • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) R := ht
        have ht1 : t ^ 2 + eucNormSq y ≤ R ^ 2 := by
          have h0 : eucNormSq (e.symm (t, y) - (0 : Fin (m + 1) → ℝ)) ≤ R ^ 2 := ht_mem.1
          rw [sub_zero, hnorm_symm] at h0
          exact h0
        apply hy
        show eucNormSq (y - (0 : Fin m → ℝ)) ≤ R ^ 2
        rw [sub_zero]
        nlinarith only [ht1, sq_nonneg t]
      rw [hemp, MeasureTheory.measure_empty]
  calc
    ∫⁻ y : Fin m → ℝ, MeasureTheory.volume ((fun t : ℝ => (t, y)) ⁻¹' S_diff)
        ∂MeasureTheory.volume
      ≤ ∫⁻ y : Fin m → ℝ,
          (eucBall (0 : Fin m → ℝ) R).indicator (fun _ => ENNReal.ofReal d) y
          ∂MeasureTheory.volume :=
        MeasureTheory.lintegral_mono hslice
    _ = ENNReal.ofReal d * MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) := by
        rw [MeasureTheory.lintegral_indicator (eucBall_measurable (0 : Fin m → ℝ) R)]
        simp

private lemma vol_ball_lower {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R / Real.sqrt (m + 1 : ℝ)) *
        MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) ≤
      MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have he_symm_mp :
      MeasureTheory.MeasurePreserving e.symm MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let S_ball : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' (eucBall (0 : Fin (m + 1) → ℝ) R)
  have hvol_ball : MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) =
      MeasureTheory.volume S_ball :=
    (he_symm_mp.measure_preimage
      (eucBall_measurable (0 : Fin (m + 1) → ℝ) R).nullMeasurableSet).symm
  have hnorm_symm : ∀ p : ℝ × (Fin m → ℝ),
      eucNormSq (e.symm p) = p.1 ^ 2 + eucNormSq p.2 := by
    intro p
    unfold eucNormSq
    rw [Fin.sum_univ_succ]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hvol_ball]
  let c : ℝ := Real.sqrt (1 - 1 / (m + 1 : ℝ))
  have hc_pos : 0 < c := by
    refine Real.sqrt_pos.mpr ?_
    have hm1 : (1 : ℝ) < (m + 1 : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlt : 1 / (m + 1 : ℝ) < 1 := (div_lt_one (by linarith)).mpr hm1
    linarith
  have hc_sq : c ^ 2 = 1 - 1 / (m + 1 : ℝ) := by
    refine Real.sq_sqrt ?_
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hle : 1 / (m + 1 : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hm1
    linarith
  let h0 : ℝ := R / Real.sqrt (m + 1 : ℝ)
  have hprod_sub : Set.Icc (-h0) h0 ×ˢ eucBall (0 : Fin m → ℝ) (c * R) ⊆ S_ball := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    show eucNormSq (e.symm (t, y) - 0) ≤ R ^ 2
    rw [sub_zero, hnorm_symm]
    have ht_sq : t ^ 2 ≤ h0 ^ 2 := by nlinarith only [ht.1, ht.2]
    have hh0_sq : h0 ^ 2 = R ^ 2 / (m + 1 : ℝ) := by
      simp only [h0, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))]
    have hy_sq : eucNormSq y ≤ (c * R) ^ 2 := by simpa [eucBall] using hy
    have hcr_sq : (c * R) ^ 2 = R ^ 2 - R ^ 2 / (m + 1 : ℝ) := by
      rw [mul_pow, hc_sq]
      ring
    linarith only [ht_sq, hh0_sq, hy_sq, hcr_sq]
  have hscale_img :
      (c • (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) '' eucBall (0 : Fin m → ℝ) R =
        eucBall (0 : Fin m → ℝ) (c * R) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show eucNormSq (c • x - 0) ≤ (c * R) ^ 2
      rw [sub_zero, eucNormSq_smul, mul_pow]
      have hx' : eucNormSq x ≤ R ^ 2 := by simpa [eucBall] using hx
      exact mul_le_mul_of_nonneg_left hx' (sq_nonneg c)
    · intro hy
      refine ⟨c⁻¹ • y, ?_, ?_⟩
      · show eucNormSq (c⁻¹ • y - 0) ≤ R ^ 2
        rw [sub_zero, eucNormSq_smul, inv_pow]
        have hy' : eucNormSq y ≤ c ^ 2 * R ^ 2 := by
          have h := hy
          simp only [eucBall, Set.mem_ofPred_eq, sub_zero, mul_pow] at h
          exact h
        have hcsq_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
        have := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr (le_of_lt hcsq_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcsq_pos), one_mul] at this
      · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
  have hvol_scale : MeasureTheory.volume (eucBall (0 : Fin m → ℝ) (c * R)) =
      ENNReal.ofReal (c ^ m) * MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) := by
    rw [← hscale_img, MeasureTheory.Measure.addHaar_image_linearMap]
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
    rw [abs_of_pos (pow_pos hc_pos m)]
  have hcm_ge : (1 / 2 : ℝ) ≤ c ^ m := by
    have hsq : (1 / 4 : ℝ) ≤ (c ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, hc_sq]
      exact one_sub_inv_pow_ge hm
    have hcm_nn : 0 ≤ c ^ m := pow_nonneg (le_of_lt hc_pos) m
    nlinarith only [hsq, hcm_nn]
  have hh0_nn : 0 ≤ h0 := div_nonneg (le_of_lt hR) (Real.sqrt_nonneg _)
  have hprod_vol : MeasureTheory.volume (Set.Icc (-h0) h0 ×ˢ eucBall (0 : Fin m → ℝ) (c * R)) =
      ENNReal.ofReal (2 * h0 * c ^ m) * MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) := by
    have hsub_nn : 0 ≤ h0 - (-h0) := by linarith only [hh0_nn]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
      hvol_scale, ← mul_assoc, ← ENNReal.ofReal_mul hsub_nn]
    congr 2
    ring
  have hcoef_le : R / Real.sqrt (m + 1 : ℝ) ≤ 2 * h0 * c ^ m := by
    calc
      R / Real.sqrt (m + 1 : ℝ) = h0 := rfl
      _ = 2 * h0 * (1 / 2) := by ring
      _ ≤ 2 * h0 * c ^ m := by nlinarith only [hh0_nn, hcm_ge]
  calc
    ENNReal.ofReal (R / Real.sqrt (m + 1 : ℝ)) *
        MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R)
      ≤ ENNReal.ofReal (2 * h0 * c ^ m) *
        MeasureTheory.volume (eucBall (0 : Fin m → ℝ) R) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef_le) le_rfl
    _ = MeasureTheory.volume (Set.Icc (-h0) h0 ×ˢ eucBall (0 : Fin m → ℝ) (c * R)) :=
        hprod_vol.symm
    _ ≤ MeasureTheory.volume S_ball := MeasureTheory.measure_mono hprod_sub

private lemma vol_ball_diff_le {m : ℕ} (hm : 1 ≤ m) (z : Fin (m + 1) → ℝ)
    {R : ℝ} (hR : 0 < R) :
    MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R \ eucBall z R) ≤
      ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm z / R) *
        MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) := by
  rw [eucBall_rotate_diff z R]
  have hd : 0 ≤ eucNorm z := eucNorm_nonneg z
  have hα_nn : 0 ≤ Real.sqrt (m + 1 : ℝ) * eucNorm z / R :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd) (le_of_lt hR)
  have hprod_eq :
      (Real.sqrt (m + 1 : ℝ) * eucNorm z / R) * (R / Real.sqrt (m + 1 : ℝ)) = eucNorm z := by
    have hsq_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ne_of_gt hR, ne_of_gt hsq_pos]
  have h1 := vol_ball_diff_upper (m := m) (eucNorm z) R hd
  have h2 := vol_ball_lower hm hR
  have h3 : ENNReal.ofReal (eucNorm z) =
      ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm z / R) *
        ENNReal.ofReal (R / Real.sqrt (m + 1 : ℝ)) := by
    rw [← ENNReal.ofReal_mul hα_nn, hprod_eq]
  rw [h3, mul_assoc] at h1
  exact le_trans h1 (mul_le_mul' le_rfl h2)

private lemma vol_symmDiff_le {m : ℕ} (hm : 1 ≤ m) (c₁ c₂ : Fin (m + 1) → ℝ)
    {R : ℝ} (hR : 0 < R) :
    (MeasureTheory.volume ((eucBall c₁ R \ eucBall c₂ R) ∪ (eucBall c₂ R \ eucBall c₁ R))).toReal ≤
      (2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂) *
        (MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R)).toReal := by
  have h1 : MeasureTheory.volume (eucBall c₁ R \ eucBall c₂ R) ≤
      ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm (c₁ - c₂) / R) *
        MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) := by
    rw [eucBall_translate_diff, eucNorm_sub_comm c₁ c₂]
    exact vol_ball_diff_le hm (c₂ - c₁) hR
  have h2 : MeasureTheory.volume (eucBall c₂ R \ eucBall c₁ R) ≤
      ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm (c₁ - c₂) / R) *
        MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) := by
    rw [eucBall_translate_diff]
    exact vol_ball_diff_le hm (c₁ - c₂) hR
  have h0_le : MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) ≤
      MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R) := by
    rw [← eucBall_translate c₁ R]
    exact MeasureTheory.measure_mono Set.subset_union_left
  have hunion_ne_top : MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R) ≠ ⊤ := by
    have hb1 := (eucBall_volume_pos_and_ne_top c₁ hR).2
    have hb2 := (eucBall_volume_pos_and_ne_top c₂ hR).2
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hb1, hb2⟩)
      (MeasureTheory.measure_union_le _ _)
  have htot :
      MeasureTheory.volume ((eucBall c₁ R \ eucBall c₂ R) ∪ (eucBall c₂ R \ eucBall c₁ R)) ≤
        ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂)) *
          MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R) := by
    calc
      MeasureTheory.volume ((eucBall c₁ R \ eucBall c₂ R) ∪ (eucBall c₂ R \ eucBall c₁ R))
        ≤ MeasureTheory.volume (eucBall c₁ R \ eucBall c₂ R) +
            MeasureTheory.volume (eucBall c₂ R \ eucBall c₁ R) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm (c₁ - c₂) / R) *
            MeasureTheory.volume (eucBall 0 R) +
          ENNReal.ofReal (Real.sqrt (m + 1 : ℝ) * eucNorm (c₁ - c₂) / R) *
            MeasureTheory.volume (eucBall 0 R) := add_le_add h1 h2
      _ = ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂)) *
            MeasureTheory.volume (eucBall (0 : Fin (m + 1) → ℝ) R) := by
          have hnn : 0 ≤ Real.sqrt (m + 1 : ℝ) * eucNorm (c₁ - c₂) / R :=
            div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg _)) (le_of_lt hR)
          rw [← add_mul, ← ENNReal.ofReal_add hnn hnn]
          congr 2
          ring
      _ ≤ ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂)) *
            MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R) := mul_le_mul' le_rfl h0_le
  have hcoef_nn : 0 ≤ (2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_of_lt hR))
      (eucNorm_nonneg _)
  have hrhs_ne_top :
      ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ) / R) * eucNorm (c₁ - c₂)) *
          MeasureTheory.volume (eucBall c₁ R ∪ eucBall c₂ R) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunion_ne_top
  have hreal := ENNReal.toReal_mono hrhs_ne_top htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef_nn] at hreal
  exact hreal

private lemma exists_good_partition {n m : ℕ} (hm : 1 ≤ m)
    (y : Fin n → (Fin (m + 1) → ℝ)) (w : Fin n → Fin n → ℝ)
    (hw_nn : ∀ u v, 0 ≤ w u v) {R : ℝ} (hR : 0 < R) :
    ∀ W : Finset (Fin n),
      ∃ P : Finset (Finset (Fin n)),
        (∀ S ∈ P, S.Nonempty) ∧
        (∀ S ∈ P, S ⊆ W) ∧
        (∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T) ∧
        (∀ u ∈ W, ∃ S ∈ P, u ∈ S) ∧
        (∀ S ∈ P, ∀ u ∈ S, ∀ v ∈ S, eucNorm (y u - y v) ≤ 2 * R) ∧
        (∑ u ∈ W, ∑ v ∈ W, if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0 else w u v) ≤
          (2 * Real.sqrt (m + 1 : ℝ) / R) * ∑ u ∈ W, ∑ v ∈ W, w u v * eucNorm (y u - y v) := by
  classical
  let L : ℝ := 2 * Real.sqrt (m + 1 : ℝ) / R
  have hL_nn : 0 ≤ L := by positivity
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | ind c ih =>
    by_cases hW : W = ∅
    · subst hW
      refine ⟨∅, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
      let powW : Finset (Finset (Fin n)) := W.powerset.erase ∅
      let cell : Finset (Fin n) → Set (Fin (m + 1) → ℝ) := fun S =>
        (⋂ u ∈ S, eucBall (y u) R) ∩ (⋂ u ∈ W \ S, (eucBall (y u) R)ᶜ)
      let U : Set (Fin (m + 1) → ℝ) := ⋃ u ∈ W, eucBall (y u) R
      have hcell_meas : ∀ S : Finset (Fin n), MeasurableSet (cell S) := fun S =>
        (MeasurableSet.biInter S.countable_toSet fun u _ => eucBall_measurable (y u) R).inter
          (MeasurableSet.biInter (W \ S).countable_toSet fun u _ =>
            (eucBall_measurable (y u) R).compl)
      have hcell_disj : Set.PairwiseDisjoint (powW : Set (Finset (Fin n))) cell := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2
        apply hne
        ext u
        by_cases huW : u ∈ W
        · constructor
          · intro hu1
            by_contra hu2
            have h1 : x ∈ eucBall (y u) R := Set.mem_iInter₂.mp hx1.1 u hu1
            have h2 : x ∉ eucBall (y u) R :=
              Set.mem_iInter₂.mp hx2.2 u (Finset.mem_sdiff.mpr ⟨huW, hu2⟩)
            exact h2 h1
          · intro hu2
            by_contra hu1
            have h1 : x ∉ eucBall (y u) R :=
              Set.mem_iInter₂.mp hx1.2 u (Finset.mem_sdiff.mpr ⟨huW, hu1⟩)
            have h2 : x ∈ eucBall (y u) R := Set.mem_iInter₂.mp hx2.1 u hu2
            exact h1 h2
        · have hsub1 : S₁ ⊆ W := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ‹S₁ ∈ powW›)
          have hsub2 : S₂ ⊆ W := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ‹S₂ ∈ powW›)
          exact ⟨fun h => False.elim (huW (hsub1 h)), fun h => False.elim (huW (hsub2 h))⟩
      have hU_eq : (⋃ S ∈ powW, cell S) = U := by
        ext x
        simp only [Set.mem_iUnion, U]
        constructor
        · rintro ⟨S, hS, hx⟩
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
          rcases hSne with ⟨u, hu⟩
          have hsub : S ⊆ W := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
          exact ⟨u, hsub hu, Set.mem_iInter₂.mp hx.1 u hu⟩
        · rintro ⟨u, huW, hxu⟩
          let S : Finset (Fin n) := W.filter (fun v => x ∈ eucBall (y v) R)
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨huW, hxu⟩
          have hSpow : S ∈ powW :=
            Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨u, huS⟩,
              Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
          refine ⟨S, hSpow, ?_, ?_⟩
          · exact Set.mem_iInter₂.mpr fun v hv => (Finset.mem_filter.mp hv).2
          · exact Set.mem_iInter₂.mpr fun v hv => by
              rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvS⟩
              intro hxmem
              exact hvS (Finset.mem_filter.mpr ⟨hvW, hxmem⟩)
      have hU_ne_top : MeasureTheory.volume U ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_biUnion_finset_le W _)
        exact ENNReal.sum_ne_top.mpr fun u _ => (eucBall_volume_pos_and_ne_top (y u) hR).2
      have hU_pos : 0 < (MeasureTheory.volume U).toReal := by
        rcases hW_ne with ⟨u0, hu0⟩
        have hpos_e : 0 < MeasureTheory.volume U :=
          lt_of_lt_of_le (eucBall_volume_pos_and_ne_top (y u0) hR).1
            (MeasureTheory.measure_mono
              (Set.subset_biUnion_of_mem (u := fun u => eucBall (y u) R) hu0))
        exact ENNReal.toReal_pos (ne_of_gt hpos_e) hU_ne_top
      have hcell_ne_top : ∀ S ∈ powW, MeasureTheory.volume (cell S) ≠ ⊤ := fun S hS =>
        ne_top_of_le_ne_top hU_ne_top
          (MeasureTheory.measure_mono (hU_eq ▸ Set.subset_biUnion_of_mem hS))
      let mu : Finset (Fin n) → ℝ := fun S => (MeasureTheory.volume (cell S)).toReal
      have hmu_nn : ∀ S, 0 ≤ mu S := fun _ => ENNReal.toReal_nonneg
      have hsum_mu : ∑ S ∈ powW, mu S = (MeasureTheory.volume U).toReal := by
        rw [← ENNReal.toReal_sum hcell_ne_top]
        rw [← MeasureTheory.measure_biUnion_finset hcell_disj (fun S _ => hcell_meas S), hU_eq]
      have hsub_ih : ∀ S ∈ powW,
          ∃ P' : Finset (Finset (Fin n)),
            (∀ T ∈ P', T.Nonempty) ∧
            (∀ T ∈ P', T ⊆ W \ S) ∧
            (∀ T₁ ∈ P', ∀ T₂ ∈ P', T₁ ≠ T₂ → Disjoint T₁ T₂) ∧
            (∀ u ∈ W \ S, ∃ T ∈ P', u ∈ T) ∧
            (∀ T ∈ P', ∀ u ∈ T, ∀ v ∈ T, eucNorm (y u - y v) ≤ 2 * R) ∧
            (∑ u ∈ W \ S, ∑ v ∈ W \ S, if (∃ T ∈ P', u ∈ T ∧ v ∈ T) then 0 else w u v) ≤
              L * ∑ u ∈ W \ S, ∑ v ∈ W \ S, w u v * eucNorm (y u - y v) := by
        intro S hS
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
        have hSsub : S ⊆ W := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
        have hlt : (W \ S).card < c := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hSsub hSne)
        exact ih (W \ S).card hlt (W \ S) rfl
      let P_rem : ∀ S ∈ powW, Finset (Finset (Fin n)) := fun S hS => Classical.choose (hsub_ih S hS)
      let cutVal : Finset (Fin n) → ℝ := fun S =>
        if hS : S ∈ powW then
          ∑ u ∈ W, ∑ v ∈ W,
            if (∃ T ∈ insert S (P_rem S hS), u ∈ T ∧ v ∈ T) then 0 else w u v
        else 0
      have hcut_split : ∀ S (hS : S ∈ powW),
          cutVal S ≤
            (∑ u ∈ W, ∑ v ∈ W, if ((u ∈ S) ≠ (v ∈ S)) then w u v else 0) +
            L * ∑ u ∈ W, ∑ v ∈ W,
              if (u ∉ S ∧ v ∉ S) then w u v * eucNorm (y u - y v) else 0 := by
        intro S hS
        have hspec := Classical.choose_spec (hsub_ih S hS)
        rcases hspec with ⟨_, hTsub, _, _, _, hih_cut⟩
        have hterm_eq :
            cutVal S =
              (∑ u ∈ W, ∑ v ∈ W, if ((u ∈ S) ≠ (v ∈ S)) then w u v else 0) +
              (∑ u ∈ W \ S, ∑ v ∈ W \ S,
                if (∃ T ∈ P_rem S hS, u ∈ T ∧ v ∈ T) then 0 else w u v) := by
          simp only [cutVal, hS, dite_true]
          have hrewrite :
              (∑ u ∈ W \ S, ∑ v ∈ W \ S,
                if (∃ T ∈ P_rem S hS, u ∈ T ∧ v ∈ T) then 0 else w u v) =
              ∑ u ∈ W, ∑ v ∈ W,
                if (u ∉ S ∧ v ∉ S) then
                  (if (∃ T ∈ P_rem S hS, u ∈ T ∧ v ∈ T) then 0 else w u v)
                else 0 := by
            rw [Finset.sdiff_eq_filter]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u ∉ S
            · rw [Finset.sum_filter]
              simp only [hu, not_false_eq_true, ite_true, true_and]
            · simp [hu]
          rw [hrewrite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · have hex : ∃ T ∈ insert S (P_rem S hS), u ∈ T ∧ v ∈ T :=
              ⟨S, Finset.mem_insert_self _ _, hu, hv⟩
            have hneq : ¬ ((u ∈ S) ≠ (v ∈ S)) := by simp [hu, hv]
            have hnot : ¬ (u ∉ S ∧ v ∉ S) := fun h => h.1 hu
            rw [ite_of_true hex, ite_of_false hneq, ite_of_false hnot, add_zero]
          · have hnex : ¬ ∃ T ∈ insert S (P_rem S hS), u ∈ T ∧ v ∈ T := by
              rintro ⟨T, hT, huT, hvT⟩
              rcases Finset.mem_insert.mp hT with rfl | hTp
              · exact hv hvT
              · exact (Finset.mem_sdiff.mp (hTsub T hTp huT)).2 hu
            have hneq : (u ∈ S) ≠ (v ∈ S) := by simp [hu, hv]
            have hnot : ¬ (u ∉ S ∧ v ∉ S) := fun h => h.1 hu
            rw [ite_of_false hnex, ite_of_true hneq, ite_of_false hnot, add_zero]
          · have hnex : ¬ ∃ T ∈ insert S (P_rem S hS), u ∈ T ∧ v ∈ T := by
              rintro ⟨T, hT, huT, hvT⟩
              rcases Finset.mem_insert.mp hT with rfl | hTp
              · exact hu huT
              · exact (Finset.mem_sdiff.mp (hTsub T hTp hvT)).2 hv
            have hneq : (u ∈ S) ≠ (v ∈ S) := by simp [hu, hv]
            have hnot : ¬ (u ∉ S ∧ v ∉ S) := fun h => h.2 hv
            rw [ite_of_false hnex, ite_of_true hneq, ite_of_false hnot, add_zero]
          · have hequiv : (∃ T ∈ insert S (P_rem S hS), u ∈ T ∧ v ∈ T) ↔
                (∃ T ∈ P_rem S hS, u ∈ T ∧ v ∈ T) := by
              constructor
              · rintro ⟨T, hT, huT, hvT⟩
                rcases Finset.mem_insert.mp hT with rfl | hTp
                · exact False.elim (hu huT)
                · exact ⟨T, hTp, huT, hvT⟩
              · rintro ⟨T, hTp, huT, hvT⟩
                exact ⟨T, Finset.mem_insert_of_mem hTp, huT, hvT⟩
            have hneq : ¬ ((u ∈ S) ≠ (v ∈ S)) := by simp [hu, hv]
            have hboth : u ∉ S ∧ v ∉ S := ⟨hu, hv⟩
            rw [ite_of_false hneq, ite_of_true hboth, zero_add]
            by_cases hp : ∃ T ∈ P_rem S hS, u ∈ T ∧ v ∈ T
            · rw [ite_of_true (hequiv.mpr hp), ite_of_true hp]
            · rw [ite_of_false (fun h => hp (hequiv.mp h)), ite_of_false hp]
        rw [hterm_eq]
        have hih2 :
            (∑ u ∈ W \ S, ∑ v ∈ W \ S, w u v * eucNorm (y u - y v)) =
              ∑ u ∈ W, ∑ v ∈ W, if (u ∉ S ∧ v ∉ S) then w u v * eucNorm (y u - y v) else 0 := by
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∉ S
          · rw [Finset.sum_filter]
            simp only [hu, not_false_eq_true, ite_true, true_and]
          · simp [hu]
        rw [← hih2]
        linarith
      have hsum_symm : ∀ u ∈ W, ∀ v ∈ W,
          (∑ S ∈ powW, if ((u ∈ S) ≠ (v ∈ S)) then mu S else 0) =
            (MeasureTheory.volume
              ((eucBall (y u) R \ eucBall (y v) R) ∪
                (eucBall (y v) R \ eucBall (y u) R))).toReal := by
        intro u hu v hv
        rw [← Finset.sum_filter]
        let F := powW.filter (fun S => (u ∈ S) ≠ (v ∈ S))
        have hF_sub : F ⊆ powW := Finset.filter_subset _ _
        rw [← ENNReal.toReal_sum (fun S hS => hcell_ne_top S (hF_sub hS))]
        rw [← MeasureTheory.measure_biUnion_finset
          (hcell_disj.subset hF_sub) (fun S _ => hcell_meas S)]
        congr 2
        ext x
        simp only [Set.mem_iUnion, F, Finset.mem_filter, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨S, ⟨_, hne⟩, hx⟩
          by_cases huS : u ∈ S
          · have hvS : v ∉ S := fun hvS => hne (by simp [huS, hvS])
            left
            exact ⟨Set.mem_iInter₂.mp hx.1 u huS,
              Set.mem_iInter₂.mp hx.2 v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)⟩
          · have hvS : v ∈ S := by
              by_contra hvS
              exact hne (by simp [huS, hvS])
            right
            exact ⟨Set.mem_iInter₂.mp hx.1 v hvS,
              Set.mem_iInter₂.mp hx.2 u (Finset.mem_sdiff.mpr ⟨hu, huS⟩)⟩
        · intro hx
          let S : Finset (Fin n) := W.filter (fun a => x ∈ eucBall (y a) R)
          have hxcell : x ∈ cell S := by
            refine ⟨Set.mem_iInter₂.mpr fun a ha => (Finset.mem_filter.mp ha).2,
              Set.mem_iInter₂.mpr fun a ha => ?_⟩
            rcases Finset.mem_sdiff.mp ha with ⟨haW, haS⟩
            intro hmem
            exact haS (Finset.mem_filter.mpr ⟨haW, hmem⟩)
          rcases hx with ⟨hxu, hxv⟩ | ⟨hxv, hxu⟩
          · have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hxu⟩
            have hvS : v ∉ S := fun h => hxv (Finset.mem_filter.mp h).2
            have hSpow : S ∈ powW :=
              Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨u, huS⟩,
                Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
            exact ⟨S, ⟨hSpow, by simp [huS, hvS]⟩, hxcell⟩
          · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hxv⟩
            have huS : u ∉ S := fun h => hxu (Finset.mem_filter.mp h).2
            have hSpow : S ∈ powW :=
              Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨v, hvS⟩,
                Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
            exact ⟨S, ⟨hSpow, by simp [huS, hvS]⟩, hxcell⟩
      have hsum_out : ∀ u ∈ W, ∀ v ∈ W,
          (∑ S ∈ powW, if (u ∉ S ∧ v ∉ S) then mu S else 0) =
            (MeasureTheory.volume U).toReal -
              (MeasureTheory.volume (eucBall (y u) R ∪ eucBall (y v) R)).toReal := by
        intro u hu v hv
        rw [← Finset.sum_filter]
        let F := powW.filter (fun S => u ∉ S ∧ v ∉ S)
        have hF_sub : F ⊆ powW := Finset.filter_subset _ _
        rw [← ENNReal.toReal_sum (fun S hS => hcell_ne_top S (hF_sub hS))]
        rw [← MeasureTheory.measure_biUnion_finset
          (hcell_disj.subset hF_sub) (fun S _ => hcell_meas S)]
        have hset : (⋃ S ∈ F, cell S) = U \ (eucBall (y u) R ∪ eucBall (y v) R) := by
          ext x
          simp only [Set.mem_iUnion, F, Finset.mem_filter, Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨S, ⟨hSpow, huS, hvS⟩, hx⟩
            have hUmem : x ∈ U := by
              rw [← hU_eq]
              exact Set.mem_biUnion hSpow hx
            refine ⟨hUmem, ?_⟩
            rintro (hxu | hxv)
            · exact (Set.mem_iInter₂.mp hx.2 u (Finset.mem_sdiff.mpr ⟨hu, huS⟩)) hxu
            · exact (Set.mem_iInter₂.mp hx.2 v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)) hxv
          · rintro ⟨hxU, hnot⟩
            rw [← hU_eq] at hxU
            rcases Set.mem_iUnion₂.mp hxU with ⟨S, hSpow, hx⟩
            have huS : u ∉ S := fun huS => hnot (Or.inl (Set.mem_iInter₂.mp hx.1 u huS))
            have hvS : v ∉ S := fun hvS => hnot (Or.inr (Set.mem_iInter₂.mp hx.1 v hvS))
            exact ⟨S, ⟨hSpow, huS, hvS⟩, hx⟩
        rw [hset]
        have hsubU : eucBall (y u) R ∪ eucBall (y v) R ⊆ U :=
          Set.union_subset (Set.subset_biUnion_of_mem (u := fun a => eucBall (y a) R) hu)
            (Set.subset_biUnion_of_mem (u := fun a => eucBall (y a) R) hv)
        have hmeas_uv : MeasurableSet (eucBall (y u) R ∪ eucBall (y v) R) :=
          (eucBall_measurable (y u) R).union (eucBall_measurable (y v) R)
        have hne_uv : MeasureTheory.volume (eucBall (y u) R ∪ eucBall (y v) R) ≠ ⊤ :=
          ne_top_of_le_ne_top hU_ne_top (MeasureTheory.measure_mono hsubU)
        rw [MeasureTheory.measure_sdiff hsubU hmeas_uv.nullMeasurableSet hne_uv]
        exact ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsubU) hU_ne_top
      have havg_bound :
          ∑ S ∈ powW, mu S * cutVal S ≤
            (∑ S ∈ powW, mu S) * (L * ∑ u ∈ W, ∑ v ∈ W, w u v * eucNorm (y u - y v)) := by
        calc
          ∑ S ∈ powW, mu S * cutVal S
            ≤ ∑ S ∈ powW, mu S *
                ((∑ u ∈ W, ∑ v ∈ W, if ((u ∈ S) ≠ (v ∈ S)) then w u v else 0) +
                  L * ∑ u ∈ W, ∑ v ∈ W,
                    if (u ∉ S ∧ v ∉ S) then w u v * eucNorm (y u - y v) else 0) :=
              Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hcut_split S hS) (hmu_nn S)
          _ = (∑ u ∈ W, ∑ v ∈ W,
                w u v * (∑ S ∈ powW, if ((u ∈ S) ≠ (v ∈ S)) then mu S else 0)) +
              L * (∑ u ∈ W, ∑ v ∈ W,
                (w u v * eucNorm (y u - y v)) *
                  (∑ S ∈ powW, if (u ∉ S ∧ v ∉ S) then mu S else 0)) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
              · simp_rw [← mul_assoc, mul_comm (mu _) L, mul_assoc, ← Finset.mul_sum]
                congr 1
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
          _ = ∑ u ∈ W, ∑ v ∈ W,
                (w u v * (MeasureTheory.volume
                  ((eucBall (y u) R \ eucBall (y v) R) ∪
                    (eucBall (y v) R \ eucBall (y u) R))).toReal +
                 L * (w u v * eucNorm (y u - y v)) *
                  ((MeasureTheory.volume U).toReal -
                    (MeasureTheory.volume (eucBall (y u) R ∪ eucBall (y v) R)).toReal)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [hsum_symm u hu v hv, hsum_out u hu v hv]
              ring
          _ ≤ ∑ u ∈ W, ∑ v ∈ W,
                (L * (w u v * eucNorm (y u - y v)) * (MeasureTheory.volume U).toReal) := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              have hvol := vol_symmDiff_le hm (y u) (y v) hR
              have hw0 : 0 ≤ w u v := hw_nn u v
              have hmul : w u v * (MeasureTheory.volume
                  ((eucBall (y u) R \ eucBall (y v) R) ∪
                    (eucBall (y v) R \ eucBall (y u) R))).toReal ≤
                  w u v * (L * eucNorm (y u - y v) *
                    (MeasureTheory.volume (eucBall (y u) R ∪ eucBall (y v) R)).toReal) :=
                mul_le_mul_of_nonneg_left hvol hw0
              linarith
          _ = (∑ S ∈ powW, mu S) * (L * ∑ u ∈ W, ∑ v ∈ W, w u v * eucNorm (y u - y v)) := by
              rw [hsum_mu, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
      have hex_S : ∃ S ∈ powW, 0 < mu S ∧
          cutVal S ≤ L * ∑ u ∈ W, ∑ v ∈ W, w u v * eucNorm (y u - y v) := by
        by_contra hcontra
        push Not at hcontra
        let B : ℝ := L * ∑ u ∈ W, ∑ v ∈ W, w u v * eucNorm (y u - y v)
        have hlt : ∑ S ∈ powW, mu S * B < ∑ S ∈ powW, mu S * cutVal S := by
          have hex_pos : ∃ S ∈ powW, 0 < mu S := by
            by_contra hall0
            push Not at hall0
            have h0 : ∑ S ∈ powW, mu S = 0 :=
              Finset.sum_eq_zero fun S hS => le_antisymm (hall0 S hS) (hmu_nn S)
            linarith [hsum_mu]
          refine Finset.sum_lt_sum (fun S hS => ?_) ?_
          · by_cases hpos : 0 < mu S
            · exact le_of_lt (mul_lt_mul_of_pos_left (hcontra S hS hpos) hpos)
            · have h0 : mu S = 0 := le_antisymm (not_lt.mp hpos) (hmu_nn S)
              simp [h0]
          · rcases hex_pos with ⟨S0, hS0, hpos0⟩
            exact ⟨S0, hS0, mul_lt_mul_of_pos_left (hcontra S0 hS0 hpos0) hpos0⟩
        rw [← Finset.sum_mul] at hlt
        linarith
      rcases hex_S with ⟨S, hSpow, hmu_pos, hcut_le⟩
      have hspec := Classical.choose_spec (hsub_ih S hSpow)
      rcases hspec with ⟨hPne, hPsub, hPdisj, hPcov, hPdiam, _⟩
      have hcell_ne : (cell S).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp [mu, hemp] at hmu_pos
      rcases hcell_ne with ⟨x0, hx0⟩
      have hSdiam : ∀ u ∈ S, ∀ v ∈ S, eucNorm (y u - y v) ≤ 2 * R := by
        intro u hu v hv
        have hxu : eucNorm (y u - x0) ≤ R := by
          have h1 : eucNormSq (x0 - y u) ≤ R ^ 2 := Set.mem_iInter₂.mp hx0.1 u hu
          have h2 : eucNorm (x0 - y u) ≤ R := by
            rw [← Real.sqrt_sq (le_of_lt hR)]
            exact Real.sqrt_le_sqrt h1
          rwa [eucNorm_sub_comm] at h2
        have hxv : eucNorm (x0 - y v) ≤ R := by
          have h1 : eucNormSq (x0 - y v) ≤ R ^ 2 := Set.mem_iInter₂.mp hx0.1 v hv
          rw [← Real.sqrt_sq (le_of_lt hR)]
          exact Real.sqrt_le_sqrt h1
        linarith [eucNorm_sub_le (y u) x0 (y v)]
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hSpow)
      have hSsub : S ⊆ W := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hSpow)
      refine ⟨insert S (P_rem S hSpow), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hTp
        · exact hSne
        · exact hPne T hTp
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hTp
        · exact hSsub
        · exact Finset.Subset.trans (hPsub T hTp) Finset.sdiff_subset
      · intro T₁ hT₁ T₂ hT₂ hne
        rcases Finset.mem_insert.mp hT₁ with rfl | hT₁p <;>
          rcases Finset.mem_insert.mp hT₂ with rfl | hT₂p
        · exact False.elim (hne rfl)
        · exact Disjoint.mono_right (hPsub T₂ hT₂p) disjoint_sdiff_self_right
        · exact Disjoint.mono_left (hPsub T₁ hT₁p) disjoint_sdiff_self_left
        · exact hPdisj T₁ hT₁p T₂ hT₂p hne
      · intro u huW
        by_cases huS : u ∈ S
        · exact ⟨S, Finset.mem_insert_self _ _, huS⟩
        · rcases hPcov u (Finset.mem_sdiff.mpr ⟨huW, huS⟩) with ⟨T, hTp, huT⟩
          exact ⟨T, Finset.mem_insert_of_mem hTp, huT⟩
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hTp
        · exact hSdiam
        · exact hPdiam T hTp
      · simpa only [cutVal, hSpow, dite_true] using hcut_le

private lemma greedy_bin_merge {α : Type*} [DecidableEq α] (k : ℕ) (hk : 1 ≤ k)
    (parts : Finset α) (mass : α → ℝ) (hm_nn : ∀ p ∈ parts, 0 ≤ mass p)
    (hm_sum : ∑ p ∈ parts, mass p = (k : ℝ))
    (hm_le : ∀ p ∈ parts, mass p ≤ 1 + 1 / (2 * (k : ℝ))) :
    ∃ assign : Fin k → Finset α,
      (∀ i, assign i ⊆ parts) ∧
      (∀ i j, i ≠ j → Disjoint (assign i) (assign j)) ∧
      (∀ i, (1 / 2 : ℝ) ≤ ∑ p ∈ assign i, mass p) := by
  classical
  let big : Finset α := parts.filter (fun p => (1 / 2 : ℝ) < mass p)
  let small : Finset α := parts.filter (fun p => ¬ ((1 / 2 : ℝ) < mass p))
  by_cases hbig : k ≤ big.card
  · rcases Finset.exists_subset_card_eq hbig with ⟨sub, hsub, hcard⟩
    let e : Fin k ≃ sub := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨fun i => {(e i).1}, ?_, ?_, ?_⟩
    · intro i
      exact Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp (hsub (e i).2)).1)
    · intro i j hij
      rw [Finset.disjoint_singleton]
      exact fun h => hij (e.injective (Subtype.ext h))
    · intro i
      rw [Finset.sum_singleton]
      exact le_of_lt (Finset.mem_filter.mp (hsub (e i).2)).2
  · push Not at hbig
    let p_cnt : ℕ := big.card
    let ebig : Fin p_cnt ≃ big := (Fintype.equivFinOfCardEq (by simp [p_cnt])).symm
    let initAssign : Fin k → Finset α := fun i =>
      if hi : i.1 < p_cnt then {(ebig ⟨i.1, hi⟩).1} else ∅
    have hrec : ∀ s : Finset α, s ⊆ small →
        ∃ assign : Fin k → Finset α,
          (∀ i, assign i ⊆ big ∪ s) ∧
          (∀ i j, i ≠ j → Disjoint (assign i) (assign j)) ∧
          (Finset.univ.biUnion assign = big ∪ s) ∧
          (∀ i : Fin k, ∀ hi : i.1 < p_cnt, (ebig ⟨i.1, hi⟩).1 ∈ assign i) ∧
          (∀ i : Fin k,
            (∃ hi : i.1 < p_cnt, assign i = {(ebig ⟨i.1, hi⟩).1}) ∨
            (∀ j : Fin k, ∑ x ∈ assign i, mass x ≤ (∑ x ∈ assign j, mass x) + 1 / 2)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        refine ⟨initAssign, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.1 < p_cnt
          · simp only [initAssign, hi, dite_true, Finset.union_empty]
            exact Finset.singleton_subset_iff.mpr (ebig ⟨i.1, hi⟩).2
          · simp [initAssign, hi]
        · intro i j hij
          by_cases hi : i.1 < p_cnt <;> by_cases hj : j.1 < p_cnt
          · simp only [initAssign, hi, hj, dite_true, Finset.disjoint_singleton]
            intro heq
            have hidx : (⟨i.1, hi⟩ : Fin p_cnt) = ⟨j.1, hj⟩ :=
              ebig.injective (Subtype.ext heq)
            exact hij (Fin.ext (congrArg (Fin.val : Fin p_cnt → ℕ) hidx))
          · simp [initAssign, hi, hj]
          · simp [initAssign, hi, hj]
          · simp [initAssign, hi, hj]
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.union_empty]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hlt : i.1 < p_cnt
            · simp only [initAssign, hlt, dite_true, Finset.mem_singleton] at hi
              rw [hi]
              exact (ebig ⟨i.1, hlt⟩).2
            · simp [initAssign, hlt] at hi
          · intro hx
            let idx : Fin p_cnt := ebig.symm ⟨x, hx⟩
            refine ⟨⟨idx.1, by omega⟩, ?_⟩
            simp [initAssign, idx.2, idx]
        · intro i hi
          simp [initAssign, hi]
        · intro i
          by_cases hi : i.1 < p_cnt
          · left
            exact ⟨hi, by simp [initAssign, hi]⟩
          · right
            intro j
            simp only [initAssign, hi, dite_false, Finset.sum_empty]
            have hnn : 0 ≤ ∑ x ∈ initAssign j, mass x := by
              refine Finset.sum_nonneg fun x hx => hm_nn x ?_
              by_cases hj : j.1 < p_cnt
              · simp only [initAssign, hj, dite_true, Finset.mem_singleton] at hx
                rw [hx]
                exact (Finset.mem_filter.mp (ebig ⟨j.1, hj⟩).2).1
              · simp [initAssign, hj] at hx
            linarith
      | insert a s ha ih =>
        intro hs_sub
        have ha_small : a ∈ small := hs_sub (Finset.mem_insert_self a s)
        have ha_le : mass a ≤ 1 / 2 := not_lt.mp (Finset.mem_filter.mp ha_small).2
        have ha_nn : 0 ≤ mass a := hm_nn a (Finset.mem_filter.mp ha_small).1
        have hs_sub' : s ⊆ small := Finset.Subset.trans (Finset.subset_insert a s) hs_sub
        rcases ih hs_sub' with ⟨assign, hsub, hdisj, hcov, hbigmem, hinv⟩
        have ha_not_big : a ∉ big := fun hb =>
          (Finset.mem_filter.mp ha_small).2 (Finset.mem_filter.mp hb).2
        have ha_not_in : ∀ i, a ∉ assign i := fun i hmem => by
          rcases Finset.mem_union.mp (hsub i hmem) with hb | hs
          · exact ha_not_big hb
          · exact ha hs
        have hkne : (Finset.univ : Finset (Fin k)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases Finset.exists_min_image Finset.univ (fun i : Fin k => ∑ x ∈ assign i, mass x)
            hkne with ⟨i0, _, hi0_min⟩
        let assign' : Fin k → Finset α := fun i =>
          if i = i0 then insert a (assign i) else assign i
        have hsum_ge : ∀ j, ∑ x ∈ assign j, mass x ≤ ∑ x ∈ assign' j, mass x := by
          intro j
          by_cases hj : j = i0
          · subst hj
            simp only [assign', ite_true, Finset.sum_insert (ha_not_in j)]
            linarith
          · simp [assign', hj]
        refine ⟨assign', ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i = i0
          · subst hi
            simp only [assign', ite_true]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Finset.mem_union_right _ (Finset.mem_insert_self x s)
            · rcases Finset.mem_union.mp (hsub i hxs) with hb | hs
              · exact Finset.mem_union_left _ hb
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hs)
          · simp only [assign', hi, ite_false]
            exact Finset.Subset.trans (hsub i)
              (Finset.union_subset_union_right (Finset.subset_insert a s))
        · intro i j hij
          by_cases hi : i = i0 <;> by_cases hj : j = i0
          · exact False.elim (hij (hi.trans hj.symm))
          · subst hi
            simp only [assign', ite_true, hj, ite_false, Finset.disjoint_insert_left]
            exact ⟨ha_not_in j, hdisj i j hij⟩
          · subst hj
            simp only [assign', hi, ite_false, ite_true, Finset.disjoint_insert_right]
            exact ⟨ha_not_in i, hdisj i j hij⟩
          · simp only [assign', hi, hj, ite_false]
            exact hdisj i j hij
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hieq : i = i0
            · subst hieq
              simp only [assign', ite_true, Finset.mem_insert] at hi
              rcases hi with rfl | hx
              · exact Or.inr (Or.inl rfl)
              · rcases Finset.mem_union.mp (hsub i hx) with hb | hs
                · exact Or.inl hb
                · exact Or.inr (Or.inr hs)
            · simp only [assign', hieq, ite_false] at hi
              rcases Finset.mem_union.mp (hsub i hi) with hb | hs
              · exact Or.inl hb
              · exact Or.inr (Or.inr hs)
          · rintro (hb | rfl | hs)
            · have hx : x ∈ Finset.univ.biUnion assign := by
                rw [hcov]; exact Finset.mem_union_left _ hb
              rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
              refine ⟨i, ?_⟩
              by_cases hieq : i = i0
              · subst hieq; simp [assign', hxi]
              · simp [assign', hieq, hxi]
            · exact ⟨i0, by simp [assign']⟩
            · have hx : x ∈ Finset.univ.biUnion assign := by
                rw [hcov]; exact Finset.mem_union_right _ hs
              rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
              refine ⟨i, ?_⟩
              by_cases hieq : i = i0
              · subst hieq; simp [assign', hxi]
              · simp [assign', hieq, hxi]
        · intro i hi
          by_cases hieq : i = i0
          · subst hieq
            simp [assign', hbigmem i hi]
          · simp [assign', hieq, hbigmem i hi]
        · intro i
          by_cases hieq : i = i0
          · subst hieq
            right
            intro j
            simp only [assign', ite_true, Finset.sum_insert (ha_not_in i)]
            have hmin := hi0_min j (Finset.mem_univ j)
            have hge := hsum_ge j
            linarith
          · simp only [assign', hieq, ite_false]
            rcases hinv i with ⟨hlt, hsing⟩ | hle
            · left; exact ⟨hlt, hsing⟩
            · right
              intro j
              exact le_trans (hle j) (by linarith [hsum_ge j])
    rcases hrec small Finset.Subset.rfl with ⟨assign, hsub, hdisj, hcov, hbigmem, hinv⟩
    have hunion_eq : big ∪ small = parts := by
      ext x
      simp only [Finset.mem_union, big, small, Finset.mem_filter]
      tauto
    refine ⟨assign, ?_, hdisj, ?_⟩
    · intro i
      rw [← hunion_eq]
      exact hsub i
    · intro j0
      by_contra hlt
      push Not at hlt
      let bmin : ℝ := ∑ x ∈ assign j0, mass x
      have hbmin_lt : bmin < 1 / 2 := hlt
      have htot : ∑ i : Fin k, ∑ x ∈ assign i, mass x = (k : ℝ) := by
        rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij), hcov, hunion_eq]
        exact hm_sum
      have hbig_bound : ∀ i : Fin k, i.1 < p_cnt →
          ∑ x ∈ assign i, mass x ≤ 1 + 1 / (2 * (k : ℝ)) := by
        intro i hi
        rcases hinv i with ⟨_, hsing⟩ | hle
        · rw [hsing, Finset.sum_singleton]
          exact hm_le _ ((Finset.mem_filter.mp (ebig ⟨i.1, hi⟩).2).1)
        · have h1 := hle j0
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have h2 : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
          linarith
      have hsmall_bound : ∀ i : Fin k, ¬ (i.1 < p_cnt) →
          ∑ x ∈ assign i, mass x ≤ bmin + 1 / 2 := by
        intro i hi
        rcases hinv i with ⟨hlt', _⟩ | hle
        · exact False.elim (hi hlt')
        · exact hle j0
      have hj0_not_big : ¬ (j0.1 < p_cnt) := by
        intro hj0_lt
        have hmem := hbigmem j0 hj0_lt
        have hgt : (1 / 2 : ℝ) < mass (ebig ⟨j0.1, hj0_lt⟩).1 :=
          (Finset.mem_filter.mp (ebig ⟨j0.1, hj0_lt⟩).2).2
        have hle : mass (ebig ⟨j0.1, hj0_lt⟩).1 ≤ bmin := by
          refine Finset.single_le_sum (fun x hx => hm_nn x ?_) hmem
          rw [← hunion_eq]
          exact hsub j0 hx
        linarith
      let bigIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < p_cnt)
      let remIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ (i.1 < p_cnt))
      have hcard_big : bigIdx.card = p_cnt := by
        have hbij : bigIdx.card = (Finset.univ : Finset (Fin p_cnt)).card := by
          refine Finset.card_bij (fun (i : Fin k) (hi : i ∈ bigIdx) =>
              (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin p_cnt))
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin p_cnt → ℕ) h))
            (fun r _ => ⟨⟨r.1, by omega⟩, by simp [bigIdx, r.2], rfl⟩)
        simpa using hbij
      have hcard_rem : remIdx.card = k - p_cnt := by
        have hdisj_idx : Disjoint bigIdx remIdx :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion_idx : bigIdx ∪ remIdx = Finset.univ := by
          ext i
          simp only [Finset.mem_union, bigIdx, remIdx, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact iff_true_intro (Classical.em _)
        have hsum_card := Finset.card_union_of_disjoint hdisj_idx
        rw [hunion_idx, Finset.card_univ, Fintype.card_fin, hcard_big] at hsum_card
        omega
      have hj0_rem : j0 ∈ remIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_not_big⟩
      have hsum_le :
          ∑ i : Fin k, ∑ x ∈ assign i, mass x ≤
            (p_cnt : ℝ) * (1 + 1 / (2 * (k : ℝ))) +
              bmin + ((k - p_cnt - 1 : ℕ) : ℝ) * (bmin + 1 / 2) := by
        have hdisj_idx : Disjoint bigIdx remIdx :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion_idx : bigIdx ∪ remIdx = Finset.univ := by
          ext i
          simp only [Finset.mem_union, bigIdx, remIdx, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact iff_true_intro (Classical.em _)
        rw [← hunion_idx, Finset.sum_union hdisj_idx]
        have h1 : ∑ i ∈ bigIdx, ∑ x ∈ assign i, mass x ≤
            (p_cnt : ℝ) * (1 + 1 / (2 * (k : ℝ))) := by
          calc
            ∑ i ∈ bigIdx, ∑ x ∈ assign i, mass x ≤
                ∑ _i ∈ bigIdx, (1 + 1 / (2 * (k : ℝ))) :=
              Finset.sum_le_sum fun i hi => hbig_bound i (Finset.mem_filter.mp hi).2
            _ = (p_cnt : ℝ) * (1 + 1 / (2 * (k : ℝ))) := by
              rw [Finset.sum_const, hcard_big, nsmul_eq_mul]
        have h2 : ∑ i ∈ remIdx, ∑ x ∈ assign i, mass x ≤
            bmin + ((k - p_cnt - 1 : ℕ) : ℝ) * (bmin + 1 / 2) := by
          rw [← Finset.add_sum_erase _ _ hj0_rem]
          have h3 : ∑ i ∈ remIdx.erase j0, ∑ x ∈ assign i, mass x ≤
              ((k - p_cnt - 1 : ℕ) : ℝ) * (bmin + 1 / 2) := by
            calc
              ∑ i ∈ remIdx.erase j0, ∑ x ∈ assign i, mass x ≤
                  ∑ _i ∈ remIdx.erase j0, (bmin + 1 / 2) :=
                Finset.sum_le_sum fun i hi =>
                  hsmall_bound i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
              _ = ((k - p_cnt - 1 : ℕ) : ℝ) * (bmin + 1 / 2) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hj0_rem, hcard_rem, nsmul_eq_mul]
          linarith
        linarith
      rw [htot] at hsum_le
      let r_nat : ℕ := k - p_cnt
      have hr_pos : 1 ≤ r_nat := by omega
      have hp_cast : (p_cnt : ℝ) = (k : ℝ) - (r_nat : ℝ) := by
        have : p_cnt + r_nat = k := by omega
        have h1 : (p_cnt : ℝ) + (r_nat : ℝ) = (k : ℝ) := by exact_mod_cast this
        linarith
      have hr1_cast : ((k - p_cnt - 1 : ℕ) : ℝ) = (r_nat : ℝ) - 1 := by
        have h1 : (r_nat - 1 : ℕ) + 1 = r_nat := by omega
        have h2 : ((r_nat - 1 : ℕ) : ℝ) + 1 = (r_nat : ℝ) := by exact_mod_cast h1
        change ((r_nat - 1 : ℕ) : ℝ) = (r_nat : ℝ) - 1
        linarith
      rw [hp_cast, hr1_cast] at hsum_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hr_rpos : (0 : ℝ) < (r_nat : ℝ) := by exact_mod_cast hr_pos
      have hmul : (k : ℝ) * (2 * (k : ℝ)) ≤
          (((k : ℝ) - (r_nat : ℝ)) * (1 + 1 / (2 * (k : ℝ))) +
            bmin + ((r_nat : ℝ) - 1) * (bmin + 1 / 2)) * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
      have hsimp :
          (((k : ℝ) - (r_nat : ℝ)) * (1 + 1 / (2 * (k : ℝ))) +
            bmin + ((r_nat : ℝ) - 1) * (bmin + 1 / 2)) * (2 * (k : ℝ)) =
          2 * (k : ℝ) ^ 2 + (r_nat : ℝ) * (2 * (k : ℝ) * bmin - (k : ℝ) - 1) := by
        field_simp [ne_of_gt hk_pos]
        ring
      rw [hsimp] at hmul
      have hneg : 2 * (k : ℝ) * bmin - (k : ℝ) - 1 < 0 := by nlinarith
      have hprod_neg : (r_nat : ℝ) * (2 * (k : ℝ) * bmin - (k : ℝ) - 1) < 0 :=
        mul_neg_of_pos_of_neg hr_rpos hneg
      nlinarith

private lemma boundary_union_le {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    boundary G (A ∪ B) ≤ boundary G A + boundary G B := by
  classical
  unfold boundary
  have hsub :
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
        p.1 ∈ A ∪ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2) ⊆
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
        p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2) ∪
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
        p.1 ∈ B ∧ p.2 ∉ B ∧ G.Adj p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp with ⟨hmem, hp1, hp2, hadj⟩
    have hna : p.2 ∉ A := fun h => hp2 (Or.inl h)
    have hnb : p.2 ∉ B := fun h => hp2 (Or.inr h)
    rcases hp1 with ha | hb
    · exact Or.inl ⟨hmem, ha, hna, hadj⟩
    · exact Or.inr ⟨hmem, hb, hnb, hadj⟩
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hcard

private lemma boundary_biUnion_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (Fin n)) (s : Finset ι) (f : ι → Finset (Fin n)) :
    boundary G (s.biUnion f) ≤ ∑ i ∈ s, boundary G (f i) := by
  induction s using Finset.induction with
  | empty =>
    simp [boundary]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (boundary_union_le G (f a) (s.biUnion f)) (by linarith)

private lemma telescope_fin_sum {r : ℕ} (a : Fin (r + 1) → ℝ) :
    ∀ p q : ℕ, (hpq : p ≤ q) → (hq : q ≤ r) →
      (∑ j : Fin r, if (p ≤ j.1 ∧ j.1 < q) then a j.succ - a j.castSucc else 0) =
        a ⟨q, Nat.lt_succ_of_le hq⟩ - a ⟨p, Nat.lt_succ_of_le (le_trans hpq hq)⟩ := by
  intro p q hpq hq
  induction q with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpq
    subst hp0
    simp
  | succ q ih =>
    by_cases hpeq : p = q + 1
    · subst hpeq
      have hzero : ∀ j : Fin r, ¬ (q + 1 ≤ j.1 ∧ j.1 < q + 1) := by
        intro j h; omega
      simp only [hzero, ite_false, Finset.sum_const_zero, sub_self]
    · have hpq' : p ≤ q := by omega
      have hq' : q ≤ r := by omega
      let jq : Fin r := ⟨q, by omega⟩
      have hsplit :
          (∑ j : Fin r, if (p ≤ j.1 ∧ j.1 < q + 1) then a j.succ - a j.castSucc else 0) =
          (∑ j : Fin r, if (p ≤ j.1 ∧ j.1 < q) then a j.succ - a j.castSucc else 0) +
          (a jq.succ - a jq.castSucc) := by
        have hstep : ∀ j : Fin r,
            (if (p ≤ j.1 ∧ j.1 < q + 1) then a j.succ - a j.castSucc else 0) =
            (if (p ≤ j.1 ∧ j.1 < q) then a j.succ - a j.castSucc else 0) +
            (if j = jq then a j.succ - a j.castSucc else 0) := by
          intro j
          by_cases hj : j = jq
          · subst hj
            have h1 : p ≤ jq.1 ∧ jq.1 < q + 1 := ⟨hpq', by simp [jq]⟩
            have h2 : ¬ (p ≤ jq.1 ∧ jq.1 < q) := by simp [jq]
            rw [ite_of_true h1, ite_of_false h2, ite_of_true rfl, zero_add]
          · have hne : j.1 ≠ q := fun h => hj (Fin.ext h)
            have heq : (p ≤ j.1 ∧ j.1 < q + 1) ↔ (p ≤ j.1 ∧ j.1 < q) := by omega
            simp only [hj, ite_false, add_zero, heq]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [hsplit, ih hpq' hq']
      have h1 : jq.succ = ⟨q + 1, Nat.lt_succ_of_le hq⟩ := Fin.ext rfl
      have h2 : jq.castSucc = ⟨q, Nat.lt_succ_of_le hq'⟩ := Fin.ext rfl
      rw [h1, h2]
      ring

private lemma boundary_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    boundary G S = ∑ u : Fin n, ∑ v : Fin n,
      if (u ∈ S ∧ v ∉ S ∧ G.Adj u v) then (1 : ℝ) else 0 := by
  unfold boundary
  have h1 : (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card : ℝ) =
      ∑ p ∈ Finset.univ ×ˢ Finset.univ,
        if (p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [h1, Finset.sum_product]

private lemma spectral_embedding_props {n m : ℕ} (G : SimpleGraph (Fin n))
    (gs : Fin (m + 1) → (Fin n → ℝ)) {t : ℝ}
    (hgs_en : ∀ i, energy G (gs i) ≤ t * weightedNormSq G (gs i))
    (hgs_orth : ∀ i j, wdot G (gs i) (gs j) = if i = j then 1 else 0) :
    let F : Fin n → (Fin (m + 1) → ℝ) := fun v i => gs i v
    (∑ v : Fin n, (G.degree v : ℝ) * eucNormSq (F v) = (m + 1 : ℝ)) ∧
    (∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v then eucNormSq (F u - F v) else 0) ≤ 2 * (m + 1 : ℝ) * t) ∧
    (∀ x : Fin (m + 1) → ℝ,
      ∑ v : Fin n, (G.degree v : ℝ) * (eucDot x (F v)) ^ 2 = eucNormSq x) := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · calc
      ∑ v : Fin n, (G.degree v : ℝ) * eucNormSq (F v)
        = ∑ v : Fin n, ∑ i : Fin (m + 1), (G.degree v : ℝ) * (gs i v) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold eucNormSq
          rw [Finset.mul_sum]
      _ = ∑ i : Fin (m + 1), wdot G (gs i) (gs i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold wdot
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ _i : Fin (m + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => by simp [hgs_orth]
      _ = (m + 1 : ℝ) := by simp
  · have hswap :
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then eucNormSq (F u - F v) else 0) =
          2 * ∑ i : Fin (m + 1), energy G (gs i) := by
      have h1 : ∀ u v : Fin n,
          (if G.Adj u v then eucNormSq (F u - F v) else 0) =
            ∑ i : Fin (m + 1), if G.Adj u v then (gs i u - gs i v) ^ 2 else 0 := by
        intro u v
        by_cases h : G.Adj u v
        · simp only [h, ite_true, eucNormSq, F, Pi.sub_apply]
        · simp only [h, ite_false, Finset.sum_const_zero]
      simp_rw [h1]
      have h2 : ∀ u : Fin n,
          (∑ v : Fin n, ∑ i : Fin (m + 1), if G.Adj u v then (gs i u - gs i v) ^ 2 else 0) =
          ∑ i : Fin (m + 1), ∑ v : Fin n, if G.Adj u v then (gs i u - gs i v) ^ 2 else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold energy
      ring
    rw [hswap]
    have hle : ∑ i : Fin (m + 1), energy G (gs i) ≤ ∑ _i : Fin (m + 1), t := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := hgs_en i
      rw [← wdot_self_eq, hgs_orth i i] at h1
      simpa using h1
    have hsum_t : (∑ _i : Fin (m + 1), t) = (m + 1 : ℝ) * t := by simp
    linarith
  · intro x
    have hexp : ∀ v : Fin n,
        (G.degree v : ℝ) * (eucDot x (F v)) ^ 2 =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            x i * x j * ((G.degree v : ℝ) * gs i v * gs j v) := by
      intro v
      unfold eucDot
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [F]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin (m + 1), ∑ v : Fin n, ∑ j : Fin (m + 1),
          x i * x j * ((G.degree v : ℝ) * gs i v * gs j v)
        = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * x j * wdot G (gs i) (gs j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold wdot
          rw [Finset.mul_sum]
      _ = ∑ i : Fin (m + 1), x i * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hgs_orth]
      _ = eucNormSq x := by
          unfold eucNormSq
          refine Finset.sum_congr rfl fun i _ => by ring

private lemma spreading_of_isotropy {n m : ℕ} (G : SimpleGraph (Fin n)) (hm1 : 1 ≤ m)
    (F : Fin n → (Fin (m + 1) → ℝ))
    (hisotropy : ∀ x : Fin (m + 1) → ℝ,
      ∑ v : Fin n, (G.degree v : ℝ) * (eucDot x (F v)) ^ 2 = eucNormSq x)
    (S : Finset (Fin n)) (hSW : ∀ v ∈ S, F v ≠ 0)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S,
      eucNorm ((eucNorm (F u))⁻¹ • F u - (eucNorm (F v))⁻¹ • F v) ≤
        1 / (2 * Real.sqrt (m + 1 : ℝ))) :
    ∑ v ∈ S, (G.degree v : ℝ) * eucNormSq (F v) ≤ 1 + 1 / (2 * (m + 1 : ℝ)) := by
  let kR : ℝ := (m + 1 : ℝ)
  have hkR_ge2 : (2 : ℝ) ≤ kR := by
    have h2 : (2 : ℕ) ≤ m + 1 := by omega
    have h2' : ((2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [kR] using h2'
  have hkR_pos : 0 < kR := by linarith
  let Δ : ℝ := 1 / (2 * Real.sqrt kR)
  have hΔ_sq : Δ ^ 2 = 1 / (4 * kR) := by
    simp only [Δ, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hkR_pos)]
    ring
  have hinv_le : 1 / (4 * kR) ≤ 1 / 8 := by
    have h1 : (8 : ℝ) ≤ 4 * kR := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h1
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.sum_empty]
    positivity
  · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨u, hu⟩
    let y : Fin n → (Fin (m + 1) → ℝ) := fun v => (eucNorm (F v))⁻¹ • F v
    have hy_normSq : ∀ v ∈ S, eucNormSq (y v) = 1 := by
      intro v hv
      have hpos : 0 < eucNorm (F v) := eucNorm_pos_of_ne_zero (hSW v hv)
      change eucNormSq ((eucNorm (F v))⁻¹ • F v) = 1
      rw [eucNormSq_smul, inv_pow, ← eucNorm_sq (F v)]
      field_simp [ne_of_gt hpos]
    have hdot_ge : ∀ v ∈ S, (1 - Δ ^ 2) * eucNormSq (F v) ≤ (eucDot (y u) (F v)) ^ 2 := by
      intro v hv
      have hnv_pos : 0 < eucNorm (F v) := eucNorm_pos_of_ne_zero (hSW v hv)
      have hdiff_sq : eucNormSq (y u - y v) ≤ Δ ^ 2 := by
        rw [← eucNorm_sq]
        exact pow_le_pow_left₀ (eucNorm_nonneg _) (hdiam u hu v hv) 2
      have hdot_y : eucDot (y u) (y v) = 1 - eucNormSq (y u - y v) / 2 := by
        have hexp : eucNormSq (y u - y v) =
            eucNormSq (y u) - 2 * eucDot (y u) (y v) + eucNormSq (y v) := by
          unfold eucNormSq eucDot
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
        rw [hy_normSq u hu, hy_normSq v hv] at hexp
        linarith
      have hdot_y_ge : 1 - Δ ^ 2 / 2 ≤ eucDot (y u) (y v) := by linarith
      have hΔ_le : Δ ^ 2 ≤ 1 / 8 := hΔ_sq ▸ hinv_le
      have hdot_y_sq : 1 - Δ ^ 2 ≤ (eucDot (y u) (y v)) ^ 2 := by nlinarith
      have hFv_eq : eucDot (y u) (F v) = eucNorm (F v) * eucDot (y u) (y v) := by
        unfold eucDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y, Pi.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hnv_pos]
      rw [hFv_eq, mul_pow, eucNorm_sq, mul_comm (eucNormSq (F v))]
      exact mul_le_mul_of_nonneg_right hdot_y_sq (eucNormSq_nonneg (F v))
    have h1 : (1 - Δ ^ 2) * ∑ v ∈ S, (G.degree v : ℝ) * eucNormSq (F v) ≤ 1 := by
      calc
        (1 - Δ ^ 2) * ∑ v ∈ S, (G.degree v : ℝ) * eucNormSq (F v)
          = ∑ v ∈ S, (G.degree v : ℝ) * ((1 - Δ ^ 2) * eucNormSq (F v)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ v ∈ S, (G.degree v : ℝ) * (eucDot (y u) (F v)) ^ 2 :=
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (hdot_ge v hv) (by positivity)
        _ ≤ ∑ v : Fin n, (G.degree v : ℝ) * (eucDot (y u) (F v)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun v => by positivity
        _ = eucNormSq (y u) := hisotropy (y u)
        _ = 1 := hy_normSq u hu
    have hpos1 : 0 < 1 - Δ ^ 2 := by rw [hΔ_sq]; linarith
    have hstep : 1 ≤ (1 - Δ ^ 2) * (1 + 1 / (2 * kR)) := by
      rw [hΔ_sq]
      have hcalc : (1 - 1 / (4 * kR)) * (1 + 1 / (2 * kR)) - 1 =
          (2 * kR - 1) / (8 * kR ^ 2) := by
        field_simp [ne_of_gt hkR_pos]
        ring
      have hnn : 0 ≤ (2 * kR - 1) / (8 * kR ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    nlinarith

private lemma edge_cs_bound {n m : ℕ} (G : SimpleGraph (Fin n))
    (F : Fin n → (Fin (m + 1) → ℝ)) {t : ℝ} (ht : 0 < t)
    (hM_univ : ∑ v : Fin n, (G.degree v : ℝ) * eucNormSq (F v) = (m + 1 : ℝ))
    (hE_tot : ∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v then eucNormSq (F u - F v) else 0) ≤ 2 * (m + 1 : ℝ) * t) :
    (∑ u : Fin n, ∑ v : Fin n,
      if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0) ≤
    3 * (m + 1 : ℝ) * Real.sqrt t := by
  let kR : ℝ := (m + 1 : ℝ)
  let Ssum : ℝ := ∑ u : Fin n, ∑ v : Fin n,
    if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0
  have hS_nn : 0 ≤ Ssum := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact mul_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)) (eucNorm_nonneg _)
    · exact le_rfl
  have hprod_cs : Ssum ^ 2 ≤
      (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) ^ 2 else 0) *
      (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then eucNormSq (F u - F v) else 0) := by
    let f1 : Fin n × Fin n → ℝ := fun p =>
      if G.Adj p.1 p.2 then eucNorm (F p.1) + eucNorm (F p.2) else 0
    let f2 : Fin n × Fin n → ℝ := fun p =>
      if G.Adj p.1 p.2 then eucNorm (F p.1 - F p.2) else 0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) f1 f2
    have hl : ∑ p : Fin n × Fin n, f1 p * f2 p = Ssum := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        simp only [f1, f2]; split_ifs <;> ring
    have hr1 : ∑ p : Fin n × Fin n, (f1 p) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) ^ 2 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        simp only [f1]; split_ifs <;> ring
    have hr2 : ∑ p : Fin n × Fin n, (f2 p) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then eucNormSq (F u - F v) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        simp only [f2]; split_ifs
        · exact eucNorm_sq _
        · ring
    rw [hl, hr1, hr2] at hcs
    exact hcs
  have hnorm_sum_le :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) ^ 2 else 0) ≤ 4 * kR := by
    have h1 :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) ^ 2 else 0) ≤
        ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then 2 * eucNormSq (F u) + 2 * eucNormSq (F v) else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · rw [← eucNorm_sq (F u), ← eucNorm_sq (F v)]
        nlinarith [sq_nonneg (eucNorm (F u) - eucNorm (F v))]
      · exact le_rfl
    have hdeg_sum : ∀ u : Fin n,
        (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
      intro u
      rw [Finset.sum_boole]
      congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    have h2 :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then 2 * eucNormSq (F u) + 2 * eucNormSq (F v) else 0) =
        4 * ∑ u : Fin n, (G.degree u : ℝ) * eucNormSq (F u) := by
      have hsp :
          (∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v then 2 * eucNormSq (F u) + 2 * eucNormSq (F v) else 0) =
          (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 2 * eucNormSq (F u) else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 2 * eucNormSq (F v) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hsp]
      have ha : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 2 * eucNormSq (F u) else 0) =
          2 * ∑ u : Fin n, (G.degree u : ℝ) * eucNormSq (F u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : (∑ v : Fin n, if G.Adj u v then 2 * eucNormSq (F u) else 0) =
            (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) * (2 * eucNormSq (F u)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [this, hdeg_sum u]
        ring
      have hb : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 2 * eucNormSq (F v) else 0) =
          2 * ∑ u : Fin n, (G.degree u : ℝ) * eucNormSq (F u) := by
        rw [Finset.sum_comm]
        have hsym :
            (∑ v : Fin n, ∑ u : Fin n, if G.Adj u v then 2 * eucNormSq (F v) else 0) =
            ∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then 2 * eucNormSq (F v) else 0 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
            simp only [G.adj_comm]
        rw [hsym]
        exact ha
      linarith
    linarith [h1, h2, hM_univ]
  have hsq_le : Ssum ^ 2 ≤ (3 * kR * Real.sqrt t) ^ 2 := by
    have hmul :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) ^ 2 else 0) *
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then eucNormSq (F u - F v) else 0) ≤
        (4 * kR) * (2 * kR * t) := by
      refine mul_le_mul hnorm_sum_le hE_tot ?_ (by positivity)
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact eucNormSq_nonneg _
        · exact le_rfl
    have h9 : (3 * kR * Real.sqrt t) ^ 2 = 9 * kR ^ 2 * t := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ht)]
      ring
    rw [h9]
    have hkt_nn : 0 ≤ kR ^ 2 * t := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ 3 * kR * Real.sqrt t := by positivity
  nlinarith

private lemma sweep_partition_le {n m r : ℕ} (G : SimpleGraph (Fin n))
    (F : Fin n → (Fin (m + 1) → ℝ))
    (W0 : Finset (Fin n)) (hW0 : ∀ v : Fin n, v ∈ W0 ↔ F v ≠ 0)
    (P : Finset (Finset (Fin n)))
    (hPsub : ∀ S ∈ P, S ⊆ W0)
    (hPdisj : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T)
    (hPcov : ∀ u ∈ W0, ∃ S ∈ P, u ∈ S)
    (a : Fin (r + 1) ↪o ℝ) (ha0 : a 0 = 0)
    (idx : Fin n → Fin (r + 1)) (hidx_spec : ∀ v : Fin n, a (idx v) = eucNormSq (F v)) :
    let δ : Fin r → ℝ := fun j => a j.succ - a j.castSucc
    let thr : Finset (Fin n) → Fin r → Finset (Fin n) :=
      fun T j => T.filter (fun v => a j.succ ≤ eucNormSq (F v))
    (∑ S ∈ P, ∑ j : Fin r, δ j * boundary G (thr S j)) ≤
      (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
      (∑ u ∈ W0, ∑ v ∈ W0,
        if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
        else if G.Adj u v then (eucNormSq (F u) + eucNormSq (F v)) / 2 else 0) := by
  intro δ thr
  have hδ_pos : ∀ j : Fin r, 0 < δ j := fun j =>
    sub_pos.mpr (a.strictMono (Fin.castSucc_lt_succ (i := j)))
  have hmem_thr : ∀ (T : Finset (Fin n)) (j : Fin r) (v : Fin n),
      v ∈ thr T j ↔ v ∈ T ∧ j.1 < (idx v).1 := by
    intro T j v
    simp only [thr, Finset.mem_filter, ← hidx_spec v]
    constructor
    · rintro ⟨hv, hle⟩
      exact ⟨hv, a.le_iff_le.mp hle⟩
    · rintro ⟨hv, hlt⟩
      exact ⟨hv, a.monotone hlt⟩
  have hP_uniq : ∀ u ∈ W0, ∃! S, S ∈ P ∧ u ∈ S := by
    intro u hu
    rcases hPcov u hu with ⟨S, hSP, huS⟩
    refine ⟨S, ⟨hSP, huS⟩, ?_⟩
    rintro T ⟨hTP, huT⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hPdisj T hTP S hSP hne) huT huS
  have hsingle : ∀ S ∈ P,
      (∑ j : Fin r, δ j * boundary G (thr S j)) =
        ∑ u ∈ S, ∑ v : Fin n,
          if G.Adj u v then
            ∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else 0
          else 0 := by
    intro S _
    simp_rw [boundary_eq_sum]
    have h1 : ∀ j : Fin r,
        δ j * (∑ u : Fin n, ∑ v : Fin n,
            if (u ∈ thr S j ∧ v ∉ thr S j ∧ G.Adj u v) then (1 : ℝ) else 0) =
          ∑ u ∈ S, ∑ v : Fin n,
            if G.Adj u v then (if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else 0) else 0 := by
      intro j
      rw [Finset.mul_sum]
      have hsub : ∀ u : Fin n, u ∉ S →
          δ j * (∑ v : Fin n,
            if (u ∈ thr S j ∧ v ∉ thr S j ∧ G.Adj u v) then (1 : ℝ) else 0) = 0 := by
        intro u hu
        have hnot : u ∉ thr S j := fun h => hu (Finset.mem_filter.mp h).1
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => hsub u hu)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by
        by_cases hadj : G.Adj u v <;> by_cases hmem : u ∈ thr S j ∧ v ∉ thr S j
        · simp [hadj, hmem.1, hmem.2]
        · simp [hadj, hmem]
        · simp [hadj]
        · simp [hadj]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by
      by_cases hadj : G.Adj u v
      · simp [hadj]
      · simp [hadj]
  have hle_Fu : ∀ (S : Finset (Fin n)) (u v : Fin n),
      (∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else (0 : ℝ)) ≤ eucNormSq (F u) := by
    intro S u v
    have hstep :
        (∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else (0 : ℝ)) ≤
        (∑ j : Fin r,
          if (0 ≤ j.1 ∧ j.1 < (idx u).1) then a j.succ - a j.castSucc else (0 : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h1 : u ∈ thr S j ∧ v ∉ thr S j
      · have hlt : j.1 < (idx u).1 := ((hmem_thr S j u).mp h1.1).2
        simp [h1, hlt, δ]
      · simp only [h1, ite_false]
        split_ifs
        · exact le_of_lt (hδ_pos j)
        · exact le_rfl
    have htel := telescope_fin_sum a 0 (idx u).1 (Nat.zero_le _) (Nat.lt_succ_iff.mp (idx u).2)
    have hidx_eq : (⟨(idx u).1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (idx u).2)⟩ : Fin (r + 1)) =
        idx u := Fin.ext rfl
    have h0_eq : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le _) (Nat.lt_succ_iff.mp (idx u).2))⟩ :
        Fin (r + 1)) = 0 := Fin.ext rfl
    rw [hidx_eq, h0_eq, hidx_spec u, ha0, sub_zero] at htel
    linarith
  have hinner_le : ∀ S ∈ P, ∀ u ∈ S, ∀ v : Fin n, G.Adj u v →
      (∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else (0 : ℝ)) ≤
        |eucNormSq (F u) - eucNormSq (F v)| +
        (if v ∈ W0 then
          (if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0 else eucNormSq (F u))
         else 0) := by
    intro S hSP u huS v _
    by_cases hvS : v ∈ S
    · have hex : ∃ T ∈ P, u ∈ T ∧ v ∈ T := ⟨S, hSP, huS, hvS⟩
      have hsum_eq :
          (∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else (0 : ℝ)) =
            ∑ j : Fin r, if ((idx v).1 ≤ j.1 ∧ j.1 < (idx u).1) then δ j else (0 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (u ∈ thr S j ∧ v ∉ thr S j) ↔ ((idx v).1 ≤ j.1 ∧ j.1 < (idx u).1) := by
          rw [hmem_thr S j u, hmem_thr S j v]
          simp only [huS, hvS, true_and, not_lt]
          exact and_comm
        simp [h1]
      rw [hsum_eq]
      have hle_abs : (∑ j : Fin r, if ((idx v).1 ≤ j.1 ∧ j.1 < (idx u).1) then δ j else (0 : ℝ)) ≤
          |eucNormSq (F u) - eucNormSq (F v)| := by
        by_cases huv : (idx v).1 ≤ (idx u).1
        · rw [telescope_fin_sum a (idx v).1 (idx u).1 huv (Nat.lt_succ_iff.mp (idx u).2)]
          rw [hidx_spec u, hidx_spec v]
          exact le_abs_self _
        · have h0 : ∀ j : Fin r, ¬ ((idx v).1 ≤ j.1 ∧ j.1 < (idx u).1) := by intro j h; omega
          simp [h0]
      have hsec : (if v ∈ W0 then
          (if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then (0 : ℝ) else eucNormSq (F u)) else 0) = 0 := by
        simp [hex]
      linarith
    · by_cases hvW : v ∈ W0
      · have hnex : ¬ ∃ T ∈ P, u ∈ T ∧ v ∈ T := by
          rintro ⟨T, hTP, huT, hvT⟩
          have hTS : T = S := (hP_uniq u (hPsub S hSP huS)).unique ⟨hTP, huT⟩ ⟨hSP, huS⟩
          exact hvS (hTS ▸ hvT)
        simp only [hvW, ite_true, hnex, ite_false]
        linarith [hle_Fu S u v, abs_nonneg (eucNormSq (F u) - eucNormSq (F v))]
      · have hFv0 : eucNormSq (F v) = 0 := by
          have h0 : F v = 0 := by
            by_contra hne
            exact hvW ((hW0 v).mpr hne)
          rw [h0]
          simp [eucNormSq]
        simp only [hvW, ite_false, add_zero, hFv0, sub_zero,
          abs_of_nonneg (eucNormSq_nonneg (F u))]
        exact hle_Fu S u v
  have hP_biUnion : P.biUnion (fun S => S) = W0 := by
    ext u
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨S, hSP, huS⟩ => hPsub S hSP huS, fun hu => hPcov u hu⟩
  have h1_le :
      (∑ S ∈ P, ∑ j : Fin r, δ j * boundary G (thr S j)) ≤
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
        (∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then eucNormSq (F u) else 0) := by
    calc
      ∑ S ∈ P, ∑ j : Fin r, δ j * boundary G (thr S j)
        = ∑ S ∈ P, ∑ u ∈ S, ∑ v : Fin n,
            if G.Adj u v then
              ∑ j : Fin r, if (u ∈ thr S j ∧ v ∉ thr S j) then δ j else 0
            else 0 := Finset.sum_congr rfl fun S hS => hsingle S hS
      _ ≤ ∑ S ∈ P, ∑ u ∈ S, ∑ v : Fin n,
            ((if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
             (if v ∈ W0 then
                (if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0
                 else if G.Adj u v then eucNormSq (F u) else 0)
              else 0)) := by
            refine Finset.sum_le_sum fun S hSP => Finset.sum_le_sum fun u huS =>
              Finset.sum_le_sum fun v _ => ?_
            by_cases hadj : G.Adj u v
            · have hle := hinner_le S hSP u huS v hadj
              simp only [hadj, ite_true] at hle ⊢
              exact hle
            · simp [hadj]
      _ = ∑ u ∈ W0, ∑ v : Fin n,
            ((if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
             (if v ∈ W0 then
                (if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0
                 else if G.Adj u v then eucNormSq (F u) else 0)
              else 0)) := by
            let gfun : Fin n → ℝ := fun u => ∑ v : Fin n,
              ((if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
               (if v ∈ W0 then
                  (if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0
                   else if G.Adj u v then eucNormSq (F u) else 0)
                else 0))
            have hbi := Finset.sum_biUnion (s := P) (t := fun S => S) (f := gfun)
              (fun S hS T hT hne => hPdisj S hS T hT hne)
            rw [hP_biUnion] at hbi
            exact hbi.symm
      _ = (∑ u ∈ W0, ∑ v : Fin n,
            if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
          (∑ u ∈ W0, ∑ v ∈ W0,
            if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0
            else if G.Adj u v then eucNormSq (F u) else 0) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ W0) (fun v _ hv => by simp [hv])]
            refine Finset.sum_congr rfl fun v hv => by simp [hv]
      _ ≤ (∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
          (∑ u ∈ W0, ∑ v ∈ W0,
            if (∃ T ∈ P, u ∈ T ∧ v ∈ T) then 0
            else if G.Adj u v then eucNormSq (F u) else 0) := by
            have hle1 :
                (∑ u ∈ W0, ∑ v : Fin n,
                  if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) ≤
                ∑ u : Fin n, ∑ v : Fin n,
                  if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun u =>
                Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
            linarith
  have hsymm :
      (∑ u ∈ W0, ∑ v ∈ W0,
        if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
        else if G.Adj u v then eucNormSq (F u) else 0) =
      ∑ u ∈ W0, ∑ v ∈ W0,
        if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
        else if G.Adj u v then (eucNormSq (F u) + eucNormSq (F v)) / 2 else 0 := by
    have hsw :
        (∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then eucNormSq (F u) else 0) =
        ∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then eucNormSq (F v) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have heq1 : (∃ S ∈ P, v ∈ S ∧ u ∈ S) ↔ (∃ S ∈ P, u ∈ S ∧ v ∈ S) := by
        constructor <;> rintro ⟨S, hS, h1, h2⟩ <;> exact ⟨S, hS, h2, h1⟩
      simp only [heq1, G.adj_comm]
    have hsum2 :
        (∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then eucNormSq (F u) else 0) +
        (∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then eucNormSq (F v) else 0) =
        2 * ∑ u ∈ W0, ∑ v ∈ W0,
          if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0
          else if G.Adj u v then (eucNormSq (F u) + eucNormSq (F v)) / 2 else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    linarith
  linarith

private lemma upper_case_pos {n k : ℕ} (G : SimpleGraph (Fin n)) (hni : NoIsolated G)
    (hk2 : 2 ≤ k) {t : ℝ} (ht : 0 < t) (hlam : LambdaLe G k t) :
    RhoLe G k ((54 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt t) := by
  rcases hlam with ⟨fs, hlin, hspan⟩
  rcases weighted_gram_schmidt G hni fs hlin with ⟨gs, hgs_span, hgs_orth⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let kR : ℝ := (m + 1 : ℝ)
  have hkR_pos : 0 < kR := by positivity
  have hkR_ge2 : (2 : ℝ) ≤ kR := by
    have h2 : (2 : ℕ) ≤ m + 1 := by omega
    have h2' : ((2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [kR] using h2'
  let F : Fin n → (Fin (m + 1) → ℝ) := fun v i => gs i v
  rcases spectral_embedding_props G gs (fun i => hspan (gs i) (hgs_span i)) hgs_orth with
    ⟨hM_univ, hE_tot, hisotropy⟩
  let W0 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => F v ≠ 0)
  have hW0_iff : ∀ v : Fin n, v ∈ W0 ↔ F v ≠ 0 := by
    intro v; simp [W0]
  let y : Fin n → (Fin (m + 1) → ℝ) := fun v =>
    if F v = 0 then 0 else (eucNorm (F v))⁻¹ • F v
  have hM_W0 : ∑ v ∈ W0, (G.degree v : ℝ) * eucNormSq (F v) = kR := by
    change ∑ v ∈ W0, (G.degree v : ℝ) * eucNormSq (F v) = (m + 1 : ℝ)
    rw [← hM_univ]
    refine Finset.sum_subset (Finset.subset_univ W0) fun v _ hv => ?_
    have h0 : F v = 0 := by
      by_contra hne
      exact hv ((hW0_iff v).mpr hne)
    rw [h0]
    simp [eucNormSq]
  let R : ℝ := 1 / (4 * Real.sqrt kR)
  have hR_pos : 0 < R := by positivity
  have h2R_eq : 2 * R = 1 / (2 * Real.sqrt kR) := by simp only [R]; ring
  let wPart : Fin n → Fin n → ℝ := fun u v =>
    if G.Adj u v then (eucNormSq (F u) + eucNormSq (F v)) / 2 else 0
  have hwPart_nn : ∀ u v, 0 ≤ wPart u v := fun u v => by
    simp only [wPart]
    split_ifs
    · exact div_nonneg (add_nonneg (eucNormSq_nonneg _) (eucNormSq_nonneg _)) (by norm_num)
    · exact le_rfl
  rcases exists_good_partition hm1 y wPart hwPart_nn hR_pos W0 with
    ⟨P, _, hPsub, hPdisj, hPcov, hPdiam, hPcut⟩
  have hL_eq : 2 * Real.sqrt kR / R = 8 * kR := by
    simp only [R]
    have hsq : Real.sqrt kR * Real.sqrt kR = kR := Real.mul_self_sqrt (le_of_lt hkR_pos)
    have hsq_pos : 0 < Real.sqrt kR := Real.sqrt_pos.mpr hkR_pos
    field_simp [ne_of_gt hsq_pos]
    nlinarith
  let vals : Finset ℝ := insert 0 (Finset.univ.image (fun v : Fin n => eucNormSq (F v)))
  have h0_mem : (0 : ℝ) ∈ vals := Finset.mem_insert_self 0 _
  have hvals_pos : 1 ≤ vals.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, vals.card = r + 1 := ⟨vals.card - 1, by omega⟩
  let a : Fin (r + 1) ↪o ℝ := vals.orderEmbOfFin hr
  have ha0 : a 0 = 0 := by
    have hle0 : a 0 ≤ 0 := by
      have h0_range : (0 : ℝ) ∈ Set.range a := by
        rw [Finset.range_orderEmbOfFin]
        exact h0_mem
      rcases h0_range with ⟨j0, hj0⟩
      rw [← hj0]
      exact a.monotone (Fin.zero_le j0)
    have hge0 : 0 ≤ a 0 := by
      have hm := Finset.orderEmbOfFin_mem vals hr 0
      rcases Finset.mem_insert.mp hm with h | h
      · linarith
      · rcases Finset.mem_image.mp h with ⟨v, _, hv⟩
        rw [← hv]
        exact eucNormSq_nonneg _
    linarith
  have hidx_ex : ∀ v : Fin n, ∃ idx : Fin (r + 1), a idx = eucNormSq (F v) := by
    intro v
    have hv_mem : eucNormSq (F v) ∈ Set.range a := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    exact hv_mem
  let idx : Fin n → Fin (r + 1) := fun v => Classical.choose (hidx_ex v)
  have hidx_spec : ∀ v : Fin n, a (idx v) = eucNormSq (F v) :=
    fun v => Classical.choose_spec (hidx_ex v)
  let δ : Fin r → ℝ := fun j => a j.succ - a j.castSucc
  have hδ_pos : ∀ j : Fin r, 0 < δ j := fun j =>
    sub_pos.mpr (a.strictMono (Fin.castSucc_lt_succ (i := j)))
  let thr : Finset (Fin n) → Fin r → Finset (Fin n) :=
    fun T j => T.filter (fun v => a j.succ ≤ eucNormSq (F v))
  let mass : Finset (Fin n) → ℝ := fun T => ∑ v ∈ T, (G.degree v : ℝ) * eucNormSq (F v)
  let sweepCut : Finset (Fin n) → ℝ := fun T => ∑ j : Fin r, δ j * boundary G (thr T j)
  have hsweep_vol : ∀ T : Finset (Fin n), ∑ j : Fin r, δ j * vol G (thr T j) = mass T := by
    intro T
    unfold vol mass
    have hstep : ∀ j : Fin r,
        δ j * (∑ v ∈ thr T j, (G.degree v : ℝ)) =
          ∑ v ∈ T, (G.degree v : ℝ) * (if j.1 < (idx v).1 then δ j else 0) := by
      intro j
      rw [Finset.mul_sum]
      have hflt : thr T j = T.filter (fun v => j.1 < (idx v).1) := by
        ext v
        simp only [thr, Finset.mem_filter, ← hidx_spec v]
        constructor
        · rintro ⟨hv, hle⟩; exact ⟨hv, a.le_iff_le.mp hle⟩
        · rintro ⟨hv, hlt⟩; exact ⟨hv, a.monotone hlt⟩
      rw [hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have htel := telescope_fin_sum a 0 (idx v).1 (Nat.zero_le _) (Nat.lt_succ_iff.mp (idx v).2)
    have hidx_eq : (⟨(idx v).1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (idx v).2)⟩ : Fin (r + 1)) =
        idx v := Fin.ext rfl
    have h0_eq : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le _) (Nat.lt_succ_iff.mp (idx v).2))⟩ :
        Fin (r + 1)) = 0 := Fin.ext rfl
    rw [hidx_eq, h0_eq, hidx_spec v, ha0, sub_zero] at htel
    have hfilt_eq :
        (∑ j : Fin r, if j.1 < (idx v).1 then δ j else 0) =
          ∑ j : Fin r, if (0 ≤ j.1 ∧ j.1 < (idx v).1) then a j.succ - a j.castSucc else 0 := by
      refine Finset.sum_congr rfl fun j _ => by simp [δ]
    rw [hfilt_eq, htel]
  have hcs_edge := edge_cs_bound G F ht hM_univ hE_tot
  have hpart_edge_le :
      (∑ u ∈ W0, ∑ v ∈ W0, wPart u v * eucNorm (y u - y v)) ≤
        ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0 := by
    calc
      ∑ u ∈ W0, ∑ v ∈ W0, wPart u v * eucNorm (y u - y v)
        ≤ ∑ u ∈ W0, ∑ v ∈ W0,
            if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0 := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
          by_cases hadj : G.Adj u v
          · simp only [wPart, hadj, ite_true]
            have hu_ne : F u ≠ 0 := (hW0_iff u).mp hu
            have hv_ne : F v ≠ 0 := (hW0_iff v).mp hv
            have hyu : y u = (eucNorm (F u))⁻¹ • F u := by simp [y, hu_ne]
            have hyv : y v = (eucNorm (F v))⁻¹ • F v := by simp [y, hv_ne]
            have h1 := radial_dist_mul_le (F u) (F v) hu_ne hv_ne
            have h2 := radial_dist_mul_le (F v) (F u) hv_ne hu_ne
            rw [eucNorm_sub_comm ((eucNorm (F v))⁻¹ • F v), eucNorm_sub_comm (F v)] at h2
            rw [hyu, hyv, ← eucNorm_sq (F u), ← eucNorm_sq (F v)]
            have hnu : 0 ≤ eucNorm (F u) := eucNorm_nonneg _
            have hnv : 0 ≤ eucNorm (F v) := eucNorm_nonneg _
            nlinarith
          · simp [wPart, hadj]
      _ ≤ ∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0 := by
          have h1 : ∀ u ∈ W0,
              (∑ v ∈ W0, if G.Adj u v then
                (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0) ≤
              ∑ v : Fin n, if G.Adj u v then
                (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0 :=
            fun u _ => Finset.sum_le_univ_sum_of_nonneg fun v => by
              split_ifs
              · exact mul_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
                  (eucNorm_nonneg _)
              · exact le_rfl
          exact le_trans (Finset.sum_le_sum h1)
            (Finset.sum_le_univ_sum_of_nonneg fun u => Finset.sum_nonneg fun v _ => by
              split_ifs
              · exact mul_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
                  (eucNorm_nonneg _)
              · exact le_rfl)
  have hdiff_edge_le :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        if G.Adj u v then (eucNorm (F u) + eucNorm (F v)) * eucNorm (F u - F v) else 0 := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, ite_true]
      rw [← eucNorm_sq (F u), ← eucNorm_sq (F v)]
      have hfac : (eucNorm (F u)) ^ 2 - (eucNorm (F v)) ^ 2 =
          (eucNorm (F u) + eucNorm (F v)) * (eucNorm (F u) - eucNorm (F v)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_eucNorm_sub_le (F u) (F v))
        (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
    · simp [hadj]
  have hsweep_tot : ∑ S ∈ P, sweepCut S ≤ 27 * kR ^ 2 * Real.sqrt t := by
    have h1 := sweep_partition_le G F W0 hW0_iff P hPsub hPdisj hPcov a ha0 idx hidx_spec
    dsimp only at h1
    rw [hL_eq] at hPcut
    have hpart_le :
        (∑ u ∈ W0, ∑ v ∈ W0, if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0 else wPart u v) ≤
          8 * kR * (3 * kR * Real.sqrt t) :=
      le_trans hPcut (mul_le_mul_of_nonneg_left (le_trans hpart_edge_le hcs_edge) (by positivity))
    have hdiff_le :
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) ≤
          3 * kR * Real.sqrt t :=
      le_trans hdiff_edge_le hcs_edge
    have hrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hgap : 0 ≤ 3 * (kR - 1) * kR * Real.sqrt t := by
      have hkm : 0 ≤ kR - 1 := by linarith only [hkR_ge2]
      positivity
    have h27 : 3 * kR * Real.sqrt t + 8 * kR * (3 * kR * Real.sqrt t) ≤
        27 * kR ^ 2 * Real.sqrt t := by linarith only [hgap]
    have h1' : ∑ S ∈ P, sweepCut S ≤
        (∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then |eucNormSq (F u) - eucNormSq (F v)| else 0) +
        (∑ u ∈ W0, ∑ v ∈ W0, if (∃ S ∈ P, u ∈ S ∧ v ∈ S) then 0 else wPart u v) := h1
    linarith only [h1', hpart_le, hdiff_le, h27]
  have hP_mass_nn : ∀ S ∈ P, 0 ≤ mass S := fun S _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (eucNormSq_nonneg _)
  have hP_mass_sum : ∑ S ∈ P, mass S = ((m + 1 : ℕ) : ℝ) := by
    have hP_biUnion : P.biUnion (fun S => S) = W0 := by
      ext u
      simp only [Finset.mem_biUnion]
      exact ⟨fun ⟨S, hSP, huS⟩ => hPsub S hSP huS, fun hu => hPcov u hu⟩
    have hsum : ∑ S ∈ P, mass S = mass W0 := by
      unfold mass
      have hbi := Finset.sum_biUnion (s := P) (t := fun S => S)
        (f := fun v => (G.degree v : ℝ) * eucNormSq (F v))
        (fun S hS T hT hne => hPdisj S hS T hT hne)
      rw [hP_biUnion] at hbi
      exact hbi.symm
    rw [hsum]
    change ∑ v ∈ W0, (G.degree v : ℝ) * eucNormSq (F v) = ((m + 1 : ℕ) : ℝ)
    rw [hM_W0]
    simp [kR]
  have hP_mass_le : ∀ S ∈ P, mass S ≤ 1 + 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
    intro S hSP
    have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by simp
    rw [hcast]
    refine spreading_of_isotropy G hm1 F hisotropy S
      (fun v hv => (hW0_iff v).mp (hPsub S hSP hv)) ?_
    intro u hu v hv
    have hu_ne : F u ≠ 0 := (hW0_iff u).mp (hPsub S hSP hu)
    have hv_ne : F v ≠ 0 := (hW0_iff v).mp (hPsub S hSP hv)
    have h1 := hPdiam S hSP u hu v hv
    rw [h2R_eq] at h1
    simpa [y, hu_ne, hv_ne, kR] using h1
  rcases greedy_bin_merge (m + 1) (by omega) P mass hP_mass_nn hP_mass_sum hP_mass_le with
    ⟨assign, hassign_sub, hassign_disj, hassign_mass⟩
  let T : Fin (m + 1) → Finset (Fin n) := fun i => (assign i).biUnion (fun S => S)
  have hT_disj : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_biUnion.mp hvi with ⟨S1, hS1, hv1⟩
    rcases Finset.mem_biUnion.mp hvj with ⟨S2, hS2, hv2⟩
    have hne : S1 ≠ S2 := fun heq =>
      Finset.disjoint_left.mp (hassign_disj i j hij) hS1 (heq ▸ hS2)
    exact Finset.disjoint_left.mp
      (hPdisj S1 (hassign_sub i hS1) S2 (hassign_sub j hS2) hne) hv1 hv2
  have hT_mass : ∀ i, (1 / 2 : ℝ) ≤ mass (T i) := by
    intro i
    have h1 : mass (T i) = ∑ S ∈ assign i, mass S := by
      unfold mass
      exact Finset.sum_biUnion fun S1 hS1 S2 hS2 hne =>
        hPdisj S1 (hassign_sub i hS1) S2 (hassign_sub i hS2) hne
    rw [h1]
    exact hassign_mass i
  have hT_sweep : ∀ i, sweepCut (T i) ≤ 27 * kR ^ 2 * Real.sqrt t := by
    intro i
    have hthr_biUnion : ∀ j : Fin r, thr (T i) j = (assign i).biUnion (fun S => thr S j) := by
      intro j
      ext v
      simp only [thr, T, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨S, hS, hvS⟩, hτ⟩
        exact ⟨S, hS, hvS, hτ⟩
      · rintro ⟨S, hS, hvS, hτ⟩
        exact ⟨⟨S, hS, hvS⟩, hτ⟩
    have h1 : sweepCut (T i) ≤ ∑ S ∈ assign i, sweepCut S := by
      unfold sweepCut
      calc
        ∑ j : Fin r, δ j * boundary G (thr (T i) j)
          ≤ ∑ j : Fin r, δ j * (∑ S ∈ assign i, boundary G (thr S j)) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ?_ (le_of_lt (hδ_pos j))
            rw [hthr_biUnion j]
            exact boundary_biUnion_le G (assign i) (fun S => thr S j)
        _ = ∑ S ∈ assign i, ∑ j : Fin r, δ j * boundary G (thr S j) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    have h2 : ∑ S ∈ assign i, sweepCut S ≤ ∑ S ∈ P, sweepCut S :=
      Finset.sum_le_sum_of_subset_of_nonneg (hassign_sub i) fun S _ _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hδ_pos j)) (by simp [boundary])
    linarith only [h1, h2, hsweep_tot]
  have hex_good : ∀ i : Fin (m + 1),
      ∃ j : Fin r, (thr (T i) j).Nonempty ∧
        boundary G (thr (T i) j) ≤ (54 * kR ^ 2 * Real.sqrt t) * vol G (thr (T i) j) := by
    intro i
    let B : ℝ := 54 * kR ^ 2 * Real.sqrt t
    have hsum_le : ∑ j : Fin r, δ j * boundary G (thr (T i) j) ≤
        ∑ j : Fin r, δ j * (B * vol G (thr (T i) j)) := by
      have h1 : ∑ j : Fin r, δ j * (B * vol G (thr (T i) j)) = B * mass (T i) := by
        rw [← hsweep_vol (T i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have hB_nn : 0 ≤ B := by positivity
      have h2 : 27 * kR ^ 2 * Real.sqrt t ≤ B * (1 / 2) := by
        simp only [B]; ring_nf; exact le_rfl
      have h3 : B * (1 / 2) ≤ B * mass (T i) := mul_le_mul_of_nonneg_left (hT_mass i) hB_nn
      exact le_trans (hT_sweep i) (le_trans h2 h3)
    have hvol_pos : 0 < ∑ j : Fin r, δ j * vol G (thr (T i) j) := by
      rw [hsweep_vol (T i)]
      linarith only [hT_mass i]
    by_contra hcontra
    push Not at hcontra
    have hlt : ∑ j : Fin r, δ j * (B * vol G (thr (T i) j)) <
        ∑ j : Fin r, δ j * boundary G (thr (T i) j) := by
      have hex_ne : ∃ j : Fin r, (thr (T i) j).Nonempty := by
        by_contra hall_emp
        push Not at hall_emp
        have h0 : ∑ j : Fin r, δ j * vol G (thr (T i) j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hemp : thr (T i) j = ∅ := hall_emp j
          simp [hemp, vol]
        linarith only [hvol_pos, h0]
      refine Finset.sum_lt_sum (fun j _ => ?_) ?_
      · by_cases hne : (thr (T i) j).Nonempty
        · exact le_of_lt (mul_lt_mul_of_pos_left (hcontra j hne) (hδ_pos j))
        · have hemp : thr (T i) j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [hemp, vol, boundary]
      · rcases hex_ne with ⟨j0, hj0⟩
        exact ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hcontra j0 hj0) (hδ_pos j0)⟩
    linarith only [hsum_le, hlt]
  let bestJ : Fin (m + 1) → Fin r := fun i => Classical.choose (hex_good i)
  refine ⟨fun i => thr (T i) (bestJ i), ?_, ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (hex_good i)).1
  · intro i j hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hT_disj i j hij)
  · intro i
    have h := (Classical.choose_spec (hex_good i)).2
    have hcast : ((m + 1 : ℕ) : ℝ) = kR := by simp [kR]
    rw [hcast]
    exact h

end HigherOrderCheegerUpper

theorem BR.solution : Boundless.Problems.Zip.HigherOrderCheeger.Upper := by
  refine ⟨54, ?_⟩
  intro n G hni k hk2 _ t ht hlam
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simpa using HigherOrderCheegerUpper.rhoLe_zero_of_lambdaLe_zero G hlam
  · exact HigherOrderCheegerUpper.upper_case_pos G hni hk2 htpos hlam

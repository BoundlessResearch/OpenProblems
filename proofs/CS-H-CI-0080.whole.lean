import Boundless.Problems.Curated.CS_H_CI_0080
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
open Boundless.Curated.CS_H_CI_0080
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
-- CS-H-CI-0080. Each allocation selects a set of unit-treatment cells.
namespace Box
variable {X : Type}
variable {I : Type} [DecidableEq I] (g : X → Finset I)
def poly (A : Finset X) (f : X → ℝ) (w : I → ℝ) :=
  ∑ s ∈ A, f s * ∏ i ∈ g s, w i

lemma affine (A : Finset X) (f : X → ℝ) (w : I → ℝ) (i : I) :
    ∃ b : ℝ, ∀ t : ℝ, poly g A f (Function.update w i t) =
      poly g A f w + b * (t - w i) := by
  refine ⟨∑ s ∈ A, if i ∈ g s then f s * ∏ j ∈ (g s).erase i, w j else 0, ?_⟩
  intro t
  unfold poly
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have same (u : Finset I) (h : i ∉ u) :
      (∏ j ∈ u, Function.update w i t j) = ∏ j ∈ u, w j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj)) _ _
  by_cases h : i ∈ g s
  · rw [ite_eq_left h, ← Finset.prod_erase_mul (g s) (Function.update w i t) h,
      ← Finset.prod_erase_mul (g s) w h, same _ (Finset.notMem_erase _ _), Function.update_self]
    ring
  · rw [ite_eq_right h, same (g s) h]; ring

def inside (l u w : I → ℝ) := ∀ i, l i ≤ w i ∧ w i ≤ u i
lemma improve (A : Finset X) (f : X → ℝ) (l u : I → ℝ)
    (s : Finset I) (w : I → ℝ) (hw : inside l u w) :
    ∃ y, inside l u y ∧ (∀ i ∈ s, y i = l i ∨ y i = u i) ∧ poly g A f w ≤ poly g A f y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, by simp, le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,he,hp⟩ := ih
    obtain ⟨b,hb⟩ := affine g A f y i
    obtain ⟨t,ht,hg⟩ : ∃ t, (t = l i ∨ t = u i) ∧ 0 ≤ b*(t-y i) := by
      rcases le_total 0 b with h|h
      · exact ⟨u i,Or.inr rfl,mul_nonneg h (sub_nonneg.mpr (hy i).2)⟩
      · exact ⟨l i,Or.inl rfl,mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hy i).1)⟩
    refine ⟨Function.update y i t, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j; rw [Function.update_self]; rcases ht with rfl|rfl <;> constructor <;> linarith [(hy i).1,(hy i).2]
      rw [Function.update_of_ne e]; exact hy j
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|h
      · subst j; rw [Function.update_self]; exact ht
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact he j h
    · rw [hb]; linarith

noncomputable def mean (A : Finset X) (f : X → ℝ) (w : I → ℝ) :=
  poly g A f w / poly g A (fun _ => 1) w

omit [DecidableEq I] in
lemma denom (A : Finset X) (ha : A.Nonempty) (w : I → ℝ)
    (h : ∀ i, 0 < w i) : 0 < poly g A (fun _ => 1) w :=
  Finset.sum_pos (fun _ _ => mul_pos one_pos (Finset.prod_pos fun i _ => h i)) ha

omit [DecidableEq I] in
lemma centered (A : Finset X) (f : X → ℝ) (w : I → ℝ) (t : ℝ) :
    poly g A (fun s => f s - t) w = poly g A f w - t * poly g A (fun _ => 1) w := by
  simp only [poly,sub_mul,Finset.sum_sub_distrib,one_mul,Finset.mul_sum]

variable [Fintype I]
def corner (l u : I → ℝ) (b : I → Bool) (i : I) := if b i then u i else l i

theorem sharp (A : Finset X) (ha : A.Nonempty) (f : X → ℝ)
    (l u : I → ℝ) (hl : ∀ i, 0 < l i) (hu : ∀ i, l i ≤ u i) :
    ∃ b : I → Bool, inside l u (corner l u b) ∧
      ∀ w, inside l u w → mean g A f w ≤ mean g A f (corner l u b) := by
  classical
  obtain ⟨b,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun b => mean g A f (corner l u b)) Finset.univ_nonempty
  refine ⟨b, ?_, ?_⟩
  · intro i
    unfold corner
    split
    · exact ⟨hu i, le_rfl⟩
    · exact ⟨le_rfl,hu i⟩
  intro w hw
  let t := mean g A f w
  obtain ⟨y,hy,he,hg⟩ := improve g A (fun s => f s - t) l u Finset.univ w hw
  have hd := denom g A ha w (fun i => (hl i).trans_le (hw i).1)
  have dy := denom g A ha y (fun i => (hl i).trans_le (hy i).1)
  rw [centered,centered] at hg
  have eq : t * poly g A (fun _ => 1) w = poly g A f w := div_mul_cancel₀ _ hd.ne'
  have step : mean g A f w ≤ mean g A f y := by
    change t ≤ _ / _
    rw [le_div_iff₀ dy]
    linarith
  let c := fun i => decide (y i = u i)
  have ec : y = corner l u c := by
    funext i
    by_cases h : y i = u i
    · simp [corner,c,h]
    · simpa [corner,c,h] using (he i (Finset.mem_univ i)).resolve_right h
  rw [ec] at step
  exact step.trans (best c (Finset.mem_univ _))
end Box
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Multi
variable {T : Type} [Fintype T] [Nonempty T]
theorem row (p q : T → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (one : ∑ a, p a = 1) (G : ℝ) :
    (∀ a b, p a * q b ≤ G * p b * q a) ↔
    ∃ w : T → ℝ, (∀ a, q a ≤ w a ∧ w a ≤ G * q a) ∧ p = normRow w := by
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ (fun i => p i / q i)
      Finset.univ_nonempty
    let r := p b / q b
    have hr : 0 < r := div_pos (hp b) (hq b)
    refine ⟨fun a => p a / r, ?_, ?_⟩
    · intro a
      constructor
      · have ha : r ≤ p a / q a := hb a (Finset.mem_univ a)
        rw [le_div_iff₀ hr, mul_comm]
        exact (le_div_iff₀ (hq a)).mp ha
      · rw [div_le_iff₀ hr]
        unfold r
        rw [← mul_div_assoc, le_div_iff₀ (hq b)]
        exact (h a b).trans_eq (by ring)
    · funext a
      unfold normRow
      simp only [div_eq_mul_inv, ← Finset.sum_mul, one]
      field_simp
  · rintro ⟨w, hw, rfl⟩ a b
    have hw' : ∀ i, 0 < w i := fun i => (hq i).trans_le (hw i).1
    have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => hw' i) Finset.univ_nonempty
    unfold normRow
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    calc
      _ ≤ w a * w b := mul_le_mul_of_nonneg_left (hw b).1 (hw' a).le
      _ ≤ G * q a * w b := mul_le_mul_of_nonneg_right (hw a).2 (hw' b).le
      _ = _ := by ring
end Multi

namespace Multi
variable {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
theorem cancellation (A : Finset (I → T)) (f : (I → T) → ℝ) (w : I → T → ℝ)
    (hw : ∀ i a, 0 < w i a) :
    mean A f (fun i => normRow (w i)) = mean A f w := by
  let d := ∏ i, ∑ a, w i a
  have hd : 0 < d := Finset.prod_pos fun i _ =>
    Finset.sum_pos (fun a _ => hw i a) Finset.univ_nonempty
  have e (x : I → T) : mass (fun i => normRow (w i)) x = mass w x * d⁻¹ := by
    unfold mass normRow
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, d]
  unfold mean
  simp only [e, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (inv_ne_zero hd.ne')
end Multi
namespace Multi
variable {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
def graph (x : I → T) := Finset.univ.map (⟨fun i => (i,x i),
  fun _ _ h => congrArg Prod.fst h⟩ : I ↪ I × T)

omit [Fintype T] [Nonempty T] in
lemma convertMean (A : Finset (I → T)) (f : (I → T) → ℝ) (w : I × T → ℝ) :
    Box.mean graph A f w = mean A f (fun i a => w (i,a)) := by
  simp [Box.mean, Box.poly, graph, mean, mass, Finset.prod_map]
  rfl

theorem upper (A : Finset (I → T)) (ha : A.Nonempty) (f : (I → T) → ℝ)
    (q : I → T → ℝ) (hq : ∀ i a, 0 < q i a) (G : ℝ) (hg : 1 ≤ G) :
    ∃ c, allowed q G (vertex q G c) ∧
      ∀ p, allowed q G p → mean A f p ≤ mean A f (vertex q G c) := by
  classical
  let l := fun j : I × T => q j.1 j.2
  let u := fun j => G * l j
  obtain ⟨c,hc,best⟩ := Box.sharp graph A ha f l u (fun j => hq j.1 j.2)
    (fun j => le_mul_of_one_le_left (hq j.1 j.2).le hg)
  let v := fun i a => Box.corner l u c (i,a)
  have pos : ∀ i a, 0 < v i a := fun i a => (hq i a).trans_le (hc (i,a)).1
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hs := Finset.sum_pos (s := Finset.univ) (fun a _ => pos i a) Finset.univ_nonempty
    have hp : ∀ a, 0 < vertex q G c i a := fun a => div_pos (pos i a) hs
    have one : ∑ a, vertex q G c i a = 1 := by
      change ∑ a, v i a / (∑ b, v i b) = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hs.ne']
    exact ⟨hp,one,(row _ _ hp (hq i) one G).mpr ⟨v i, fun a => hc (i,a),rfl⟩⟩
  · intro p hp
    choose w hw he using fun i => (row _ _ (hp i).1 (hq i) (hp i).2.1 G).mp (hp i).2.2
    have h := best (fun j => w j.1 j.2) (fun j => hw j.1 j.2)
    rw [convertMean,convertMean] at h
    change mean A f w ≤ mean A f v at h
    rw [show p = fun i => normRow (w i) from funext he,
      cancellation A f w (fun i a => (hq i a).trans_le (hw i a).1)]
    exact h.trans_eq (cancellation A f v pos).symm
end Multi
namespace Multi
variable {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
theorem sharp (A : Finset (I → T)) (ha : A.Nonempty) (f : (I → T) → ℝ)
    (q : I → T → ℝ) (hq : ∀ i a, 0 < q i a) (G : ℝ) (hg : 1 ≤ G) :
    (∀ p, allowed q G p → 0 < ∑ x ∈ A, mass p x) ∧
    ∃ lo hi, allowed q G (vertex q G lo) ∧ allowed q G (vertex q G hi) ∧
      ∀ p, allowed q G p →
        mean A f (vertex q G lo) ≤ mean A f p ∧ mean A f p ≤ mean A f (vertex q G hi) := by
  obtain ⟨hi,hh,bh⟩ := upper A ha f q hq G hg
  obtain ⟨lo,hl,bl⟩ := upper A ha (fun x => -f x) q hq G hg
  refine ⟨fun p hp => Finset.sum_pos (fun x _ => Finset.prod_pos fun i _ =>
    (hp i).1 (x i)) ha, lo,hi,hl,hh,?_⟩
  intro p hp
  refine ⟨?_,bh p hp⟩
  simpa only [mean,neg_mul,Finset.sum_neg_distrib,neg_div,neg_le_neg_iff] using bl p hp
end Multi
theorem BR.solution : Boundless.Curated.CS_H_CI_0080.OpenProblem := by
  intro I T _ _ _ A ha f q hq G hg
  exact Multi.sharp A ha f q hq G hg
#print axioms BR.solution

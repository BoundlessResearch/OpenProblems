import Boundless.Problems.Curated.CS_H_CI_0092
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0092
namespace Bundle
noncomputable section
variable {d : ℕ}
theorem expand (a : Fin d → ℝ) (v : Group d → ℝ) :
    ∑ S, coeff a S * v S = ∑ i, a i * shap v i := by
  unfold coeff
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  unfold shap
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,sub_mul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_comm]
  simp [Finset.sum_sub_distrib,ite_mul]
variable {I : Type} [Fintype I]
theorem optimal (c s : I → ℝ) (hs : ∀ i, 0 < s i) (b : 0 < budget c s) :
    (∀ i, 0 ≤ alloc c s i) ∧ (∑ i, alloc c s i) = 1 ∧
    (∀ i, alloc c s i * (budget c s * dir (c i) / s i) = c i) ∧
    (∀ q : I → ℝ, (∑ i, q i) = 1 → ∀ t : ℝ, (∀ i, |c i| *s i ≤ t*q i) →
      budget c s ≤ t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (abs_nonneg _) (hs i).le) b.le
  · unfold alloc
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← div_eq_mul_inv]
    exact div_self b.ne'
  · intro i
    have h := hs i
    unfold alloc dir
    split
    · rename_i e
      rw [abs_of_nonneg e];field_simp
    · rename_i e
      rw [abs_of_neg (lt_of_not_ge e)];field_simp
  · intro q eq t h
    have k := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
    rw [← Finset.mul_sum,eq,mul_one] at k
    exact k
end
end Bundle
namespace Bundle
open Real
noncomputable section
lemma loss (p t x : ℝ) (l : 1 ≤ p) (r : p ≤ 2) (h : 0 < t) :
    |trim t x-x| ≤ t*(|x|/t)^p ∧ (trim t x)^2 ≤ t^2*(|x|/t)^p := by
  unfold trim
  split
  · rename_i a
    simp only [sub_self,abs_zero]
    refine ⟨by positivity,?_⟩
    by_cases e : x = 0
    · rw [e];simp;positivity
    have pos := div_pos (abs_pos.mpr e) h
    have k := rpow_le_rpow_of_exponent_ge pos ((div_le_one h).mpr a) r
    rw [rpow_two,div_pow,sq_abs] at k
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < t^2)).mp k
  · rename_i a
    simp only [zero_sub,abs_neg]
    refine ⟨?_,by norm_num;positivity⟩
    have k := rpow_le_rpow_of_exponent_le ((one_le_div h).mpr (le_of_not_ge a)) l
    rw [rpow_one] at k
    rw [mul_comm]
    exact (div_le_iff₀ h).mp k
lemma tuning {n : ℕ} (hn : 0 < n) (p : ℝ) (l : 1 ≤ p) :
    0 < threshold n p ∧ (threshold n p)^p = n ∧
    threshold n p/n = (n:ℝ)^(-((p-1)/p)) := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : 0 < p := by linarith
  unfold threshold
  refine ⟨by positivity,?_,?_⟩
  · rw [← rpow_mul a.le,one_div,inv_mul_cancel₀ b.ne',rpow_one]
  · rw [show -((p-1)/p) = 1/p-1 by field_simp;ring,rpow_sub a,rpow_one]
end
end Bundle
namespace Bundle
open Real MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}
structure Sample (μ : Measure Ω) (X : Fin n → Ω → ℝ) (p t θ : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  first : ∀ i, Integrable (X i) μ
  mean : ∀ i, (∫ w, X i w ∂μ) = θ
  finite : ∀ i, Integrable (fun w => |X i w| ^ p) μ
  moment : ∀ i, (∫ w, |X i w| ^ p ∂μ) ≤ 1
  pair : ∀ i j, i ≠ j →
    (∫ w, clipped X t i w * clipped X t j w ∂μ) =
    (∫ w, clipped X t i w ∂μ)*(∫ w, clipped X t j w ∂μ)
variable {X : Fin n → Ω → ℝ} {p t θ : ℝ} (A : Sample μ X p t θ)
include A
lemma bounded (ht : 0 < t) (i : Fin n) :
    Integrable (clipped X t i) μ ∧ ∀ j, Integrable (fun w => clipped X t i w * clipped X t j w) μ := by
  have m (k : Fin n) : Measurable (clipped X t k) := by
    unfold clipped trim
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (A.meas k)) measurable_const) (A.meas k) measurable_const
  have b (k : Fin n) (w : Ω) : ‖clipped X t k w‖ ≤ t := by
    rw [Real.norm_eq_abs];unfold clipped trim;split
    · assumption
    · simpa using ht.le
  refine ⟨Integrable.of_bound (m i).aestronglyMeasurable t (Filter.Eventually.of_forall (b i)),?_⟩
  intro j
  apply Integrable.of_bound ((m i).mul (m j)).aestronglyMeasurable (t*t)
  exact Filter.Eventually.of_forall fun w => by
    rw [Pi.mul_apply,norm_mul];exact mul_le_mul (b i w) (b j w) (norm_nonneg _) ht.le
lemma control (ht : 0 < t) (eq : t^p = n) (l : 1 ≤ p) (r : p ≤ 2) (i : Fin n) :
    |(∫ w, clipped X t i w ∂μ)-θ| ≤ t/n ∧
    (∫ w, clipped X t i w * clipped X t i w ∂μ) ≤ t^2/n := by
  have aux (a : ℝ) (ha : 0 ≤ a) (f : Ω → ℝ) (hf : Integrable f μ)
      (h : ∀ w, f w ≤ a*(|X i w|/t)^p) : (∫ w, f w ∂μ) ≤ a/n := by
    have d := (A.finite i).const_mul (a/n)
    apply (integral_mono hf d (fun w => (h w).trans_eq ?_)).trans
    · rw [integral_const_mul]
      exact mul_le_of_le_one_right (by positivity) (A.moment i)
    · rw [div_rpow (abs_nonneg _) ht.le,eq];ring
  obtain ⟨b,c⟩ := bounded A ht i
  constructor
  · rw [← A.mean i,← integral_sub b (A.first i)]
    apply (abs_integral_le_integral_abs).trans
    exact aux t ht.le _ (b.sub (A.first i)).abs fun w => (loss p t (X i w) l r ht).1
  · exact aux _ (sq_nonneg t) _ (c i) fun w => by
      simpa only [clipped,sq] using (loss p t (X i w) l r ht).2
end
end Bundle
namespace Bundle
open Real MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}
variable {X : Fin n → Ω → ℝ} {p t θ : ℝ} (A : Sample μ X p t θ)
def resid (X : Fin n → Ω → ℝ) (t θ : ℝ) (i : Fin n) (w : Ω) := clipped X t i w-θ
include A
lemma cross (ht : 0 < t) (eq : t^p = n) (l : 1 ≤ p) (r : p ≤ 2) (i j : Fin n) :
    Integrable (fun w => resid X t θ i w * resid X t θ j w) μ ∧
    (∫ w, resid X t θ i w * resid X t θ j w ∂μ) ≤
      (t/n)^2 + if i=j then t^2/n else 0 := by
  have e : (fun w => resid X t θ i w * resid X t θ j w) =
      fun w => clipped X t i w * clipped X t j w - θ * clipped X t i w -
        θ * clipped X t j w + θ^2 := by funext w;unfold resid;ring
  obtain ⟨a,b⟩ := bounded A ht i
  have c := (bounded A ht j).1
  have u : Integrable (fun w => clipped X t i w * clipped X t j w - θ * clipped X t i w) μ :=
    (b j).sub (a.const_mul θ)
  have v : Integrable (fun w => clipped X t i w * clipped X t j w - θ * clipped X t i w -
        θ * clipped X t j w) μ := u.sub (c.const_mul θ)
  rw [e]
  refine ⟨v.add (integrable_const _),?_⟩
  rw [integral_add v (integrable_const _),integral_sub u (c.const_mul _),
    integral_sub (b j) (a.const_mul _),integral_const_mul,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  have d := control A ht eq l r
  have k := mul_le_mul (d i).1 (d j).1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at k
  have h := (le_abs_self _).trans k
  split
  · subst j
    nlinarith only [h,(d i).2,sq_nonneg (∫ w, clipped X t i w ∂μ)]
  · rename_i z
    rw [A.pair i j z];nlinarith only [h]
theorem risk (hn : 0 < n) (ht : 0 < t) (eq : t^p = n) (l : 1 ≤ p) (r : p ≤ 2) :
    (∫ w, (estimate X t w - θ)^2 ∂μ) ≤ 2*(t/n)^2 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let f := resid X t θ
  have z := cross A ht eq l r
  have g (i : Fin n) : Integrable (fun w => ∑ j, f i w * f j w) μ :=
    integrable_finsetSum _ fun j _ => (z i j).1
  have e : (fun w => (estimate X t w - θ)^2) =
      fun w => (∑ i, ∑ j, f i w * f j w)/(n:ℝ)^2 := by
    funext w
    simp only [← Finset.mul_sum,← Finset.sum_mul,f,resid,estimate,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [e,integral_div,integral_finsetSum _ (fun i _ => g i),div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have b (i : Fin n) : (∫ w, ∑ j, f i w * f j w ∂μ) ≤ n*(t/n)^2+t^2/n := by
    rw [integral_finsetSum _ (fun j _ => (z i j).1)]
    apply (Finset.sum_le_sum (s:=Finset.univ) fun j _ => (z i j).2).trans
    simp [Finset.sum_add_distrib]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => b i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp; nlinarith
end
end Bundle
namespace Bundle
open Real
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ}
def value (n : ℕ) (c s : I → ℝ) (t : ℝ) := ∑ i, c i * (chance n * spike c s t i)
lemma pay (c s : I → ℝ) (t : ℝ) :
    value n c s t = budget c s * (t/n)/2 := by
  unfold value budget chance
  rw [Finset.sum_mul,div_eq_mul_inv _ 2,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold spike dir
  split
  · rename_i h
    rw [abs_of_nonneg h];simp only [div_eq_mul_inv,mul_inv_rev];ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)];simp only [div_eq_mul_inv,mul_inv_rev];ring
omit [Fintype I] in
lemma admissible (hn : 0 < n) (p : ℝ) (l : 1 < p) (c s : I → ℝ)
    (hs : ∀ i, 0 < s i) (i : I) :
    chance n * |spike c s (threshold n p) i|^p ≤ (s i)^p := by
  obtain ⟨a,b,_⟩ := tuning hn p l.le
  have d : |dir (c i)| = 1 := by unfold dir;split <;> simp
  rw [spike,abs_mul,abs_mul,d,one_mul,abs_of_pos (hs i),abs_of_pos a,
    Real.mul_rpow (hs i).le a.le,b]
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h := rpow_pos_of_pos (hs i) p
  unfold chance
  field_simp;linarith
lemma probability (hn : 0 < n) :
    (∀ z, 0 ≤ mass n z) ∧ (∑ z, mass n z) = 1 ∧ 1/2 ≤ mass n (fun _ => false) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : 0 < chance n := by unfold chance;positivity
  have b : chance n ≤ 1 := by unfold chance;rw [div_le_iff₀ (by positivity)];linarith
  refine ⟨?_,?_,?_⟩
  · intro z
    apply Finset.prod_nonneg
    intro i _
    split <;> linarith
  · have h := Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
      (fun _ i => if i then chance n else 1-chance n)
    simpa [mass] using h.symm
  · have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -chance n by linarith) n
    simp [mass,sub_eq_add_neg]
    have e : (n:ℝ)*chance n = 1/2 := by unfold chance;field_simp
    linarith
def err (c s : I → ℝ) (t : ℝ) (g : (Fin n → I → ℝ) → ℝ) :=
  ∑ z, mass n z * (g (table c s t z)-value n c s t)^2
theorem twoSigns (hn : 0 < n) (c s : I → ℝ) (t : ℝ) (g : (Fin n → I → ℝ) → ℝ) :
    (budget c s * (t/n))^2/8 ≤ (err c s t g + err c s (-t) g)/2 := by
  obtain ⟨h,_,a⟩ := probability hn
  have bound (v : ℝ) : (1/2)*(g (fun _ _ => 0)-budget c s * (v/n)/2)^2 ≤ err c s v g := by
    have e : table c s v (fun _ : Fin n => false) = fun _ _ => 0 := by
      funext j i;simp [table]
    have b := Finset.single_le_sum (f:=fun z => mass n z * (g (table c s v z)-value n c s v)^2)
      (fun z _ => mul_nonneg (h z) (sq_nonneg _)) (Finset.mem_univ (fun _ : Fin n => false))
    apply le_trans _ b
    rw [e,pay]
    exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have k := bound (-t)
  rw [neg_div] at k
  nlinarith only [k,bound t,sq_nonneg (g (fun _ _ => 0))]
end
end Bundle
namespace Bundle
open MeasureTheory
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
theorem randomLower (hn : 0 < n) (c s : I → ℝ) (p : ℝ) (l : 1 < p)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → (Fin n → I → ℝ) → ℝ)
    (a : Integrable (fun w => err c s (threshold n p) (g w)) μ)
    (b : Integrable (fun w => err c s (-threshold n p) (g w)) μ) :
    (budget c s * (n:ℝ)^(-((p-1)/p)))^2/8 ≤
      max (∫ w, err c s (threshold n p) (g w) ∂μ)
          (∫ w, err c s (-threshold n p) (g w) ∂μ) := by
  rw [← (tuning hn p l.le).2.2]
  let t := threshold n p
  have h := integral_mono (μ:=μ)
    (integrable_const ((budget c s * (t/n))^2/8)) ((a.add b).div_const 2)
    (fun w => twoSigns hn c s t (g w))
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul] at h
  rw [integral_div,integral_add a b] at h
  apply h.trans
  exact div_le_of_le_mul₀ (by norm_num) (by
    have r : 0 ≤ ∫ w, err c s (threshold n p) (g w) ∂μ := by
      apply integral_nonneg
      intro w
      exact Finset.sum_nonneg fun z _ => mul_nonneg ((probability hn).1 z) (sq_nonneg _)
    exact r.trans (le_max_left _ _)) (by
      rw [mul_two];exact add_le_add (le_max_left _ _) (le_max_right _ _))
end
end Bundle
namespace Bundle
open MeasureTheory
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] {n : ℕ} [MeasurableSpace Ω]
variable {μ : Measure Ω} {J : Fin n → Ω → I}
    {Y : Fin n → Ω → ℝ} {c s v : I → ℝ} {p : ℝ}
lemma partition (i : Fin n) (f : Ω → ℝ) (h : ∀ j, Integrable (cell J i j f) μ) :
    Integrable f μ ∧ (∫ w, f w ∂μ) = ∑ j, ∫ w, cell J i j f w ∂μ := by
  have e : (fun w => ∑ j, cell J i j f w) = f := by funext w;simp [cell]
  exact ⟨e ▸ integrable_finsetSum Finset.univ (fun j _ => h j),
    by simpa only [e] using integral_finsetSum Finset.univ (fun j _ => h j)⟩
theorem link (D : Design μ J Y c s v p) (hs : ∀ j, 0 < s j)
    (b : 0 < budget c s) (t : ℝ) :
    Sample μ (score c s J Y) p t ((∑ j, c j*v j)/budget c s) := by
  obtain ⟨_,one,scale,_⟩ := optimal c s hs b
  refine ⟨D.meas,fun i => (partition i _ (D.first i)).1,?_,
    fun i => (partition i _ (D.finite i)).1,?_,fun i k e => D.pair i k e t⟩
  · intro i
    rw [(partition i _ (D.first i)).2,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have e : cell J i j (score c s J Y i) = fun w => (dir (c j)/s j)*cell J i j (Y i) w := by
      funext w;unfold cell score;split
      · rename_i a;rw [a];ring
      · ring
    rw [e,integral_const_mul,D.mean]
    have z := scale j
    apply mul_right_cancel₀ b.ne'
    calc
      _ = (alloc c s j * (budget c s * dir (c j) / s j))*v j := by ring
      _ = _ := by rw [z];field_simp
  · intro i
    rw [(partition i _ (D.finite i)).2]
    apply le_trans _ one.le
    apply Finset.sum_le_sum
    intro j _
    have e : cell J i j (fun w => |score c s J Y i w| ^ p) =
        fun w => cell J i j (fun u => |Y i u| ^ p) w / (s j)^p := by
      funext w;unfold cell score;split
      · rename_i a
        have h : |dir (c j)| = 1 := by unfold dir;split <;> simp
        dsimp only
        rw [a,abs_div,abs_mul,h,one_mul,abs_of_pos (hs j),Real.div_rpow (abs_nonneg _) (hs j).le]
      · simp
    rw [e,integral_div,div_le_iff₀ (Real.rpow_pos_of_pos (hs j) _)]
    exact D.moment i j
end
end Bundle
namespace Bundle
open MeasureTheory
noncomputable section
variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem upper (hn : 0 < n) (p : ℝ) (l : 1 < p) (r : p ≤ 2)
    (a : Fin d → ℝ) (s v : Group d → ℝ) (hs : ∀ j, 0 < s j) (b : 0 < budget (coeff a) s)
    (J : Fin n → Ω → Group d) (Y : Fin n → Ω → ℝ) (D : Design μ J Y (coeff a) s v p) :
    (∫ w, (report a s p J Y w - contrast a v)^2 ∂μ) ≤
      2*(budget (coeff a) s * (n:ℝ)^(-((p-1)/p)))^2 := by
  obtain ⟨h,e,f⟩ := tuning hn p l.le
  have k := risk (link D hs b _) hn h e l.le r
  rw [expand,f] at k
  let B := budget (coeff a) s
  let U := estimate (score (coeff a) s J Y) (threshold n p)
  have eq : (fun w => (report a s p J Y w - contrast a v)^2) =
      fun w => B^2*(U w - contrast a v/B)^2 := by
    funext w
    change (B * U w - contrast a v)^2 = _
    rw [← mul_pow,mul_sub,mul_div_cancel₀ _ (show B ≠ 0 from b.ne')]
  rw [eq,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left k (sq_nonneg B)).trans_eq
  unfold B;ring
theorem lower (hn : 0 < n) (p : ℝ) (l : 1 < p) (a : Fin d → ℝ) (s : Group d → ℝ)
    (hs : ∀ j, 0 < s j) (g : Ω → (Fin n → Group d → ℝ) → ℝ)
    (u : Integrable (fun w => trial a s (threshold n p) (g w)) μ)
    (v : Integrable (fun w => trial a s (-threshold n p) (g w)) μ) :
    (∀ z, 0 ≤ mass n z) ∧ (∑ z, mass n z) = 1 ∧
    (∀ j, ∀ t : ℝ, |t| = threshold n p →
      chance n * |spike (coeff a) s t j|^p ≤ (s j)^p) ∧
    (budget (coeff a) s * (n:ℝ)^(-((p-1)/p)))^2/8 ≤
      max (∫ w, trial a s (threshold n p) (g w) ∂μ)
          (∫ w, trial a s (-threshold n p) (g w) ∂μ) := by
  refine ⟨(probability hn).1,(probability hn).2.1,?_,?_⟩
  · intro j t h
    have k := admissible hn p l (coeff a) s hs j
    rw [spike,abs_mul,h]
    rw [spike,abs_mul,abs_of_pos (tuning hn p l.le).1] at k
    exact k
  · have e (t : ℝ) (w : Ω) : trial a s t (g w) = err (coeff a) s t (g w) := by
      unfold trial contrast err value
      rw [expand]
    simp_rw [e] at u v ⊢
    exact randomLower hn _ _ _ l μ g u v
end
end Bundle
end Boundless.Curated.CS_H_CI_0092
open Boundless.Curated.CS_H_CI_0092.Bundle
theorem BR.solution : Boundless.Curated.CS_H_CI_0092.OpenProblem := by
  exact ⟨@expand,@optimal,@upper,@lower⟩
#print axioms BR.solution

import Boundless.Problems.CR40.GeometryExtensions
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Proper.Basic

-- === AttainBase.lean ===
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

abbrev CE (p:ℝ) := probabilityLoss .crossEntropy p
abbrev Ω := Fin 3 × Plane

def jointMeasure (data:TorusDistribution) : Measure Ω :=
  Measure.sum (fun i:Fin 3 => Measure.map (fun x:Plane => (i,x)) (data.measure i))

theorem jointMeasure_univ (data:TorusDistribution) : jointMeasure data univ=1 := by
  unfold jointMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  have H (i:Fin 3):(Measure.map (fun x:Plane=>(i,x)) (data.measure i)) univ=data.measure i univ:=by
    have hm : Measurable (fun x:Plane=>(i,x)):=by fun_prop
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  simp_rw [H]
  exact data.totalMass

instance jointMeasure_probability (data:TorusDistribution) : IsProbabilityMeasure (jointMeasure data) :=
  ⟨jointMeasure_univ data⟩

theorem classMeasure_finite (data:TorusDistribution) (i:Fin 3) : IsFiniteMeasure (data.measure i) := by
  have H : data.measure i univ≤∑ j:Fin 3,data.measure j univ:=
    Finset.single_le_sum (f:=fun j:Fin 3=>data.measure j univ) (fun j _=>zero_le) (Finset.mem_univ i)
  rw [data.totalMass] at H
  exact ⟨H.trans_lt (by simp)⟩

theorem joint_lintegral (data:TorusDistribution) (f:Ω→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ x,f x ∂jointMeasure data)=∑ i:Fin 3,∫⁻ x,f (i,x) ∂data.measure i := by
  unfold jointMeasure
  rw [lintegral_sum_measure,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i hi
  exact lintegral_map hf (measurable_const.prodMk measurable_id)

/-- A finite class-indexed family of measurable sections is jointly measurable. -/
theorem measurable_sections {A:Type*} [MeasurableSpace A] (f:Ω→A)
    (hf:∀ i:Fin 3,Measurable (fun x:Plane=>f (i,x))) : Measurable f := by
  intro s hs
  have he:f ⁻¹' s=⋃ i:Fin 3,({i}:Set (Fin 3))×ˢ ((fun x:Plane=>f (i,x)) ⁻¹' s) := by
    ext z
    simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
    constructor
    · intro h; exact ⟨z.1,rfl,h⟩
    · rintro ⟨i,hi,h⟩
      simpa [←hi] using h
  rw [he]
  exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (hf i hs)

theorem joint_ae (data:TorusDistribution) {p:Ω→Prop} (hp:MeasurableSet {z | p z}) :
    (∀ᵐ z ∂jointMeasure data,p z) ↔ ∀ i,∀ᵐ x ∂data.measure i,p (i,x) := by
  rw [ae_iff]
  unfold jointMeasure
  have hm:MeasurableSet {z | ¬p z}:=hp.compl
  rw [Measure.sum_apply _ hm,tsum_fintype,Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  apply forall_congr'
  intro i
  have hm' : Measurable (fun x:Plane=>(i,x)):=by fun_prop
  rw [Measure.map_apply hm' hm]
  exact ae_iff.symm

theorem CE_measurable : Measurable CE := by
  unfold CE probabilityLoss
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    Real.measurable_log.neg.ennreal_ofReal measurable_const

theorem CE_antitone {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) : CE b≤CE a := by
  by_cases h:0<a
  · have h':0<b:=h.trans_le hab
    simp only [CE,probabilityLoss,if_pos h,if_pos h']
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log h hab))
  · simp [CE,probabilityLoss,h]

theorem CE_finite_iff {a:ℝ} : CE a<⊤ ↔ 0<a := by
  by_cases h:0<a <;> simp [CE,probabilityLoss,h]

theorem CE_toReal {a:ℝ} (ha:0<a) (ha':a≤1) : (CE a).toReal = -Real.log a := by
  simp [CE,probabilityLoss,ha,ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ha.le ha'))]

/-- Cross entropy is uniformly strongly convex on the unit probability
interval, including the infinite loss at zero. -/
theorem neglog_mid_gap {a b:ℝ} (ha:0<a) (hb:0<b) (ha1:a≤1) (hb1:b≤1) :
    -Real.log ((a+b)/2)+(a-b)^2/8 ≤ (-Real.log a-Real.log b)/2 := by
  let s:ℝ:=(a+b)/2
  have hs:0<s:=by dsimp [s]; positivity
  have hs1:s≤1:=by dsimp [s]; linarith
  let u:ℝ:=a*b/s^2
  have hu:0<u:=by dsimp [u]; positivity
  have hlog:=Real.log_le_sub_one_of_pos hu
  have hlogu:Real.log u=Real.log a+Real.log b-2*Real.log s:=by
    unfold u
    rw [Real.log_div (mul_pos ha hb).ne' (pow_pos hs 2).ne',Real.log_mul ha.ne' hb.ne',Real.log_pow]
    norm_num
  have he:1-u=(a-b)^2/(4*s^2):=by
    dsimp [u]
    field_simp
    dsimp [s]
    ring
  have hdiv:(a-b)^2/4≤1-u:=by
    rw [he]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4*s^2)).mpr
    have hsq:s^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hs.le]
    nlinarith [mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hsq)]
  rw [hlogu] at hlog
  change -Real.log s+(a-b)^2/8≤_
  linarith

theorem CE_mid_gap {a b:ℝ} (ha:0≤a) (hb:0≤b) (ha1:a≤1) (hb1:b≤1) :
    CE ((a+b)/2)+ENNReal.ofReal ((a-b)^2/8)≤(2:ℝ≥0∞)⁻¹*(CE a+CE b) := by
  by_cases ha':0<a
  · by_cases hb':0<b
    · have hm:0<(a+b)/2:=by linarith
      have hm1:(a+b)/2≤1:=by linarith
      simp only [CE,probabilityLoss,if_pos ha',if_pos hb',if_pos hm]
      rw [←ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos hm.le hm1)) (by positivity),
        ←ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos ha ha1)) (neg_nonneg.mpr (Real.log_nonpos hb hb1)),
        ←ENNReal.ofReal_ofNat,←ENNReal.ofReal_inv_of_pos (by norm_num:(0:ℝ)<2),←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have H:=neglog_mid_gap ha' hb' ha1 hb1
      linarith
    · simp [CE,probabilityLoss,hb']
  · simp [CE,probabilityLoss,ha']

def lowerFromLoss (g:ℝ≥0∞):ℝ := if g=⊤ then 0 else Real.exp (-g.toReal)

theorem lowerFromLoss_measurable : Measurable lowerFromLoss := by
  unfold lowerFromLoss
  apply Measurable.ite (measurableSet_singleton ⊤) measurable_const
  exact Real.continuous_exp.measurable.comp ENNReal.measurable_toReal.neg

theorem lowerFromLoss_bounds (g:ℝ≥0∞) : lowerFromLoss g∈Icc (0:ℝ) 1 := by
  unfold lowerFromLoss
  split
  · simp
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

theorem CE_lowerFromLoss (g:ℝ≥0∞) : CE (lowerFromLoss g)=g := by
  unfold lowerFromLoss
  by_cases h:g=⊤
  · simp [h,CE,probabilityLoss]
  · rw [if_neg h]
    simp [CE,probabilityLoss,Real.exp_pos,Real.log_exp,ENNReal.ofReal_toReal h]

theorem lowerFromLoss_le {g:ℝ≥0∞} {a:ℝ} (ha:0≤a) (ha1:a≤1) (hg:CE a≤g):lowerFromLoss g≤a := by
  unfold lowerFromLoss
  by_cases h:g=⊤
  · simp [h,ha]
  · rw [if_neg h]
    have ha':0<a:=(CE_finite_iff).mp (hg.trans_lt (lt_top_iff_ne_top.mpr h))
    have H:=ENNReal.toReal_mono h hg
    rw [CE_toReal ha' ha1] at H
    calc
      _ ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr (by linarith)
      _ = a := Real.exp_log ha'

def uniformClassifier : ProbabilityClassifier where
  probability _ _:=1/3
  nonnegative _ _:=by norm_num
  atMostOne _ _:=by norm_num
  sumOne _:=by norm_num [Fin.sum_univ_succ]
  borel _:=measurable_const
  periodic _ _ _:=rfl

structure Profile (radius:ℝ) where
  classifier : ProbabilityClassifier
  lower : Ω→ℝ
  meas : Measurable lower
  bounds : ∀ x, lower x∈Icc (0:ℝ) 1
  safe : ∀ (i:Fin 3) (x z:Plane), l2 (sub z x)≤radius→lower (i,x)≤classifier.probability z i

def Profile.cost {radius:ℝ} (P:Profile radius) (data:TorusDistribution):ℝ≥0∞ :=
  ∫⁻ x,CE (P.lower x) ∂jointMeasure data

theorem Profile.cost_meas {radius:ℝ} (P:Profile radius):Measurable (fun x=>CE (P.lower x)) :=
  CE_measurable.comp P.meas

theorem profile_risk_le {radius:ℝ} (P:Profile radius) (data:TorusDistribution) :
    generalPopulationRisk .crossEntropy data radius P.classifier≤P.cost data := by
  unfold generalPopulationRisk Profile.cost
  rw [joint_lintegral data _ P.cost_meas]
  apply Finset.sum_le_sum
  intro i hi
  unfold upperIntegral
  refine iInf_le_of_le (fun x=>CE (P.lower (i,x))) (iInf_le_of_le (P.cost_meas.comp (measurable_const.prodMk measurable_id)) ?_)
  apply iInf_le
  intro x
  unfold worstLoss
  apply iSup_le
  intro z
  split
  · rename_i h
    exact CE_antitone (P.bounds (i,x)).1 (P.safe i x z h) (P.classifier.atMostOne z i)
  · exact zero_le

def midpointClassifier (P Q:ProbabilityClassifier):ProbabilityClassifier where
  probability x i:=(P.probability x i+Q.probability x i)/2
  nonnegative x i:=by linarith [P.nonnegative x i,Q.nonnegative x i]
  atMostOne x i:=by linarith [P.atMostOne x i,Q.atMostOne x i]
  sumOne x:=by
    change (∑ i,(P.probability x i+Q.probability x i)/2)=1
    rw [←Finset.sum_div,Finset.sum_add_distrib,P.sumOne,Q.sumOne]
    norm_num
  borel i:=((P.borel i).add (Q.borel i)).div_const 2
  periodic i x z:=by
    change (P.probability (fun j=>x j+(z j:ℝ)) i+Q.probability (fun j=>x j+(z j:ℝ)) i)/2=_
    have h:=P.periodic i x z
    have h2:=Q.periodic i x z
    change P.probability (fun j=>x j+(z j:ℝ)) i=P.probability x i at h
    change Q.probability (fun j=>x j+(z j:ℝ)) i=Q.probability x i at h2
    rw [h,h2]

def Profile.mid {radius:ℝ} (P Q:Profile radius):Profile radius where
  classifier:=midpointClassifier P.classifier Q.classifier
  lower x:=(P.lower x+Q.lower x)/2
  meas:=(P.meas.add Q.meas).div_const 2
  bounds x:=⟨by linarith [(P.bounds x).1,(Q.bounds x).1],by linarith [(P.bounds x).2,(Q.bounds x).2]⟩
  safe i x z hz:=by
    change (P.lower (i,x)+Q.lower (i,x))/2≤(P.classifier.probability z i+Q.classifier.probability z i)/2
    linarith [P.safe i x z hz,Q.safe i x z hz]

def Profile.gap {radius:ℝ} (P Q:Profile radius) (data:TorusDistribution) : ℝ≥0∞ :=
  ∫⁻ x,ENNReal.ofReal ((P.lower x-Q.lower x)^2/8) ∂jointMeasure data

theorem Profile.cost_mid_gap {radius:ℝ} (P Q:Profile radius) (data:TorusDistribution):
    (P.mid Q).cost data + P.gap Q data ≤ (2:ℝ≥0∞)⁻¹*(P.cost data+Q.cost data) := by
  have hmeas:Measurable (fun x=>ENNReal.ofReal ((P.lower x-Q.lower x)^2/8)):=
    ((((P.meas.sub Q.meas).pow_const 2).div_const 8)).ennreal_ofReal
  unfold Profile.cost Profile.gap
  rw [←lintegral_add_left (P.mid Q).cost_meas,
    ←lintegral_add_left P.cost_meas]
  have hm : Measurable (fun x=>CE (P.lower x)+CE (Q.lower x)):=P.cost_meas.add Q.cost_meas
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  exact CE_mid_gap (P.bounds x).1 (Q.bounds x).1 (P.bounds x).2 (Q.bounds x).2

def constantProfile (radius:ℝ):Profile radius where
  classifier:=uniformClassifier
  lower _:=1/3
  meas:=measurable_const
  bounds _:=by constructor <;> norm_num
  safe _ _ _ _:=le_rfl

theorem constantProfile_finite (radius:ℝ) (data:TorusDistribution) :
    (constantProfile radius).cost data<⊤ := by
  unfold Profile.cost constantProfile
  simp [lintegral_const,CE,probabilityLoss]

end
end CertifiedRobustness20.GeometryExtensions


-- === AttainOpt.lean ===
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

def infCost (radius:ℝ) (data:TorusDistribution):ℝ≥0∞ :=
  ⨅ P:Profile radius,P.cost data

theorem infCost_le {radius:ℝ} (P:Profile radius) (data:TorusDistribution) :
    infCost radius data≤P.cost data := iInf_le _ _

theorem infCost_finite (radius:ℝ) (data:TorusDistribution) : infCost radius data<⊤ :=
  (infCost_le (constantProfile radius) data).trans_lt (constantProfile_finite radius data)

/-- Recover a feasible profile from any measurable upper majorants of a
classifier's cross-entropy losses. No measurability of the worst-loss
function is required. -/
def majorantProfile (radius:ℝ) (C:ProbabilityClassifier) (g:Fin 3→Plane→ℝ≥0∞)
    (hm:∀ i,Measurable (g i)) (hupper:∀ i x,worstLoss .crossEntropy C radius i x≤g i x) :
    Profile radius where
  classifier:=C
  lower z:=lowerFromLoss (g z.1 z.2)
  meas:=measurable_sections _ (fun i=>lowerFromLoss_measurable.comp (hm i))
  bounds z:=lowerFromLoss_bounds _
  safe i x z hz:=by
    apply lowerFromLoss_le (C.nonnegative z i) (C.atMostOne z i)
    have H:=le_iSup (fun z:Plane=>if l2 (sub z x)≤radius then CE (C.probability z i) else 0) z
    rw [if_pos hz] at H
    exact H.trans (hupper i x)

theorem majorantProfile_cost (radius:ℝ) (data:TorusDistribution) (C:ProbabilityClassifier)
    (g:Fin 3→Plane→ℝ≥0∞) (hm:∀ i,Measurable (g i))
    (hupper:∀ i x,worstLoss .crossEntropy C radius i x≤g i x):
    (majorantProfile radius C g hm hupper).cost data=∑ i,∫⁻ x,g i x ∂data.measure i := by
  unfold Profile.cost
  simp only [majorantProfile,CE_lowerFromLoss]
  exact joint_lintegral data _ (measurable_sections _ hm)

theorem infCost_le_risk (radius:ℝ) (data:TorusDistribution) (C:ProbabilityClassifier):
    infCost radius data≤generalPopulationRisk .crossEntropy data radius C := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ hfin
  let R:=fun i:Fin 3=>upperIntegral (data.measure i) (worstLoss .crossEntropy C radius i)
  change (∑ i,R i)<⊤ at hfin
  have hR (i:Fin 3):R i<⊤:=
    (Finset.single_le_sum (f:=R) (fun j _=>zero_le) (Finset.mem_univ i)).trans_lt hfin
  let e:ℝ≥0∞ := (δ:ℝ≥0∞)/3
  have he:0<e:=by
    dsimp [e]
    rw [div_eq_mul_inv]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.coe_pos.mpr hδ,by simp⟩
  have H (i:Fin 3):∃ g:Plane→ℝ≥0∞,Measurable g ∧
      (∀ x,worstLoss .crossEntropy C radius i x≤g x) ∧
      (∫⁻ x,g x ∂data.measure i)<R i+e := by
    have hlt:=ENNReal.lt_add_right (hR i).ne he.ne'
    change (⨅ (g:Plane→ℝ≥0∞) (_:Measurable g) (_:∀ x,worstLoss .crossEntropy C radius i x≤g x),
      ∫⁻ x,g x ∂data.measure i)<R i+e at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨g,hm,hh,h⟩:=hlt
    exact ⟨g,hm,hh,h⟩
  choose g hm hu hG using H
  let P:=majorantProfile radius C g hm hu
  calc
    _ ≤ P.cost data := infCost_le P data
    _ = ∑ i,∫⁻ x,g i x ∂data.measure i := majorantProfile_cost radius data C g hm hu
    _ ≤ ∑ i,(R i+e) := Finset.sum_le_sum (fun i _=>(hG i).le)
    _ = _ := by
      change (∑ i,(R i+e))=(∑ i,R i)+↑δ
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      congr 1
      dsimp [e]
      rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel (by norm_num) (by simp),mul_one]

theorem nearOpt (radius:ℝ) (data:TorusDistribution) (e:ℝ) (he:0<e) :
    ∃ P:Profile radius, P.cost data < infCost radius data + ENNReal.ofReal e := by
  have H:=ENNReal.lt_add_right (infCost_finite radius data).ne (ENNReal.ofReal_pos.mpr he).ne'
  exact iInf_lt_iff.mp H

def Profile.toL2 {radius:ℝ} (P:Profile radius) (data:TorusDistribution):Lp ℝ 2 (jointMeasure data) :=
  (MemLp.of_bound P.meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (P.bounds x).1]; exact (P.bounds x).2))).toLp P.lower

theorem Profile.toL2_ae {radius:ℝ} (P:Profile radius) (data:TorusDistribution):
    (P.toL2 data:Ω→ℝ)=ᵐ[jointMeasure data] P.lower := MemLp.coeFn_toLp _

theorem gap_finite {radius:ℝ} (P Q:Profile radius) (data:TorusDistribution):
    P.gap Q data<⊤ := by
  unfold Profile.gap
  have H : ∀ x,ENNReal.ofReal ((P.lower x-Q.lower x)^2/8)≤1 := by
    intro x
    have hp:=P.bounds x
    have hq:=Q.bounds x
    have h : |P.lower x-Q.lower x|≤1 := abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_abs (P.lower x-Q.lower x),mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (P.lower x-Q.lower x))]
  refine (lintegral_mono H).trans_lt ?_
  simp

theorem norm_sq_eq_gap {radius:ℝ} (P Q:Profile radius) (data:TorusDistribution):
    ‖P.toL2 data-Q.toL2 data‖^2=8*(P.gap Q data).toReal := by
  let W:=P.toL2 data-Q.toL2 data
  have he: ‖W‖^2 = ∫ x,(W x)^2 ∂jointMeasure data := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.inner_apply,pow_two,mul_comm]
  have hW:(W:Ω→ℝ)=ᵐ[jointMeasure data] (fun x=>P.lower x-Q.lower x):=by
    filter_upwards [Lp.coeFn_sub (P.toL2 data) (Q.toL2 data),P.toL2_ae data,Q.toL2_ae data] with x h hp hq
    change W x=P.lower x-Q.lower x
    rw [show W x=(P.toL2 data) x-(Q.toL2 data) x from h,hp,hq]
  have he2:(∫ x,(W x)^2 ∂jointMeasure data)=(∫ x,(P.lower x-Q.lower x)^2 ∂jointMeasure data) :=
    integral_congr_ae (hW.mono (fun x h=>congrArg (fun r:ℝ=>r^2) h))
  have hm:Measurable (fun x=>(P.lower x-Q.lower x)^2/8):=((P.meas.sub Q.meas).pow_const 2).div_const 8
  have hG:(P.gap Q data).toReal=∫ x,(P.lower x-Q.lower x)^2/8 ∂jointMeasure data := by
    unfold Profile.gap
    exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x=>by positivity)) hm.aestronglyMeasurable).symm
  change ‖W‖^2=_
  rw [he,he2,hG,integral_div]
  ring

theorem nearOpt_gap_bound {radius:ℝ} (data:TorusDistribution) (P Q:Profile radius) {e f:ℝ}
    (he:0≤e) (hf:0≤f)
    (hP:P.cost data≤ infCost radius data + ENNReal.ofReal e)
    (hQ:Q.cost data≤ infCost radius data + ENNReal.ofReal f) :
    ‖P.toL2 data-Q.toL2 data‖^2 ≤ 4*(e+f) := by
  have hr := infCost_finite radius data
  have hp:P.cost data<⊤:=hP.trans_lt (ENNReal.add_lt_top.mpr ⟨hr,ENNReal.ofReal_lt_top⟩)
  have hq:Q.cost data<⊤:=hQ.trans_lt (ENNReal.add_lt_top.mpr ⟨hr,ENNReal.ofReal_lt_top⟩)
  have H:=P.cost_mid_gap Q data
  have hmid:(P.mid Q).cost data<⊤:=((le_add_right (le_refl ((P.mid Q).cost data))).trans H).trans_lt
    (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hp,hq⟩))
  have H1:=ENNReal.toReal_mono (by exact (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hp.ne,hq.ne⟩))) H
  rw [ENNReal.toReal_add hmid.ne (gap_finite P Q data).ne,ENNReal.toReal_mul,ENNReal.toReal_add hp.ne hq.ne,ENNReal.toReal_inv] at H1
  norm_num at H1
  have H2:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hr.ne,ENNReal.ofReal_ne_top⟩) hP
  have H3:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hr.ne,ENNReal.ofReal_ne_top⟩) hQ
  rw [ENNReal.toReal_add hr.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he] at H2
  rw [ENNReal.toReal_add hr.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hf] at H3
  have H4:=ENNReal.toReal_mono hmid.ne (infCost_le (P.mid Q) data)
  rw [norm_sq_eq_gap]
  linarith

end
end CertifiedRobustness20.GeometryExtensions


-- === AttainRecover.lean ===
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology Classical
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

theorem inverseNat_tendsto : Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem compact_cover_ae {μ:Measure Plane} [IsFiniteMeasure μ] (S:Set Plane) (hS:MeasurableSet S) :
    ∃ K:ℕ→Set Plane,(∀ n,IsCompact (K n)) ∧ (∀ n,K n⊆S) ∧
      ∀ᵐ x ∂μ,x∈S→∃ n,x∈K n := by
  have H(n:ℕ):∃ K,K⊆S ∧ IsCompact K ∧ μ (S\K)<ENNReal.ofReal (((n:ℝ)+1)⁻¹) :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top μ S) (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
  choose K hsub hcomp hsmall using H
  refine ⟨K,hcomp,hsub,?_⟩
  have he:μ (S\⋃ n,K n)=0:=by
    have hle(n:ℕ):μ (S\⋃ n,K n)≤ENNReal.ofReal (((n:ℝ)+1)⁻¹):=
      (measure_mono (Set.diff_subset_diff_right (Set.subset_iUnion K n))).trans (hsmall n).le
    have hl:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp inverseNat_tendsto
    have hz:μ (S\⋃ n,K n)≤0:=by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (show Tendsto _ atTop (𝓝 (0:ℝ≥0∞)) by simpa using hl)
      exact Filter.Eventually.of_forall hle
    exact le_antisymm hz zero_le
  rw [ae_iff]
  have hs:{x | ¬(x∈S→∃ n,x∈K n)}=S\⋃ n,K n:=by ext x; simp
  rw [hs,he]

abbrev RatUnit := {q:ℚ // q∈Icc (0:ℚ) 1}

def qval (q:RatUnit):ℝ := (q.val:ℝ)

theorem qval_bounds (q:RatUnit):qval q∈Icc (0:ℝ) 1 :=
  by
  unfold qval
  exact ⟨by exact_mod_cast q.property.1,by exact_mod_cast q.property.2⟩

def intShift (k:Fin 2→ℤ):Plane := fun j=>(k j:ℝ)

def translate (x:Plane) (k:Fin 2→ℤ):Plane := fun j=>x j+intShift k j

theorem translate_zero (x:Plane):translate x 0=x:=by funext j; simp [translate,intShift]

theorem translate_comp (x:Plane) (k h:Fin 2→ℤ):translate (translate x k) h=translate x (k+h):=by
  funext j
  simp [translate,intShift,Int.cast_add]
  ring

theorem sub_translate (x y:Plane) (k:Fin 2→ℤ):
    sub (translate x k) (translate y k)=sub x y := by
  funext j
  simp [sub,translate]

def thick (radius:ℝ) (K:Set Plane) (k:Fin 2→ℤ):Set Plane :=
  {z | ∃ x∈K,l2 (sub z (translate x k))≤radius}

theorem thick_closed {radius:ℝ} {K:Set Plane} (hK:IsCompact K) (k:Fin 2→ℤ) :
    IsClosed (thick radius K k) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A:Set (K×Plane):={p | l2 (sub p.2 (translate p.1 k))≤radius}
  have hc:Continuous (fun p:K×Plane=>l2 (sub p.2 (translate p.1 k))):=by
    unfold l2 sub translate intShift
    apply Real.continuous_sqrt.comp
    apply continuous_finsetSum Finset.univ
    intro j hj
    have h1 : Continuous (fun p:K×Plane=>p.2 j):=(continuous_apply j).comp continuous_snd
    have h2 : Continuous (fun p:K×Plane=>(p.1:Plane) j):=((continuous_apply j).comp continuous_subtype_val).comp continuous_fst
    exact (h1.sub (h2.add continuous_const)).pow 2
  have hA:IsClosed A:=isClosed_le hc continuous_const
  have hE:thick radius K k=Prod.snd '' A:=by
    ext z
    constructor
    · rintro ⟨x,hx,hxz⟩
      exact ⟨(⟨x,hx⟩,z),hxz,rfl⟩
    · rintro ⟨⟨x,y⟩,h,he⟩
      change y=z at he
      subst y
      exact ⟨x,x.property,h⟩
  rw [hE]
  exact isClosedMap_snd_of_compactSpace A hA

theorem thick_translate {radius:ℝ} {K:Set Plane} (k h:Fin 2→ℤ) (z:Plane) :
    translate z h∈thick radius K (k+h) ↔ z∈thick radius K k := by
  constructor
  · rintro ⟨x,hx,hxz⟩
    refine ⟨x,hx,?_⟩
    rw [←translate_comp,sub_translate] at hxz
    exact hxz
  · rintro ⟨x,hx,hxz⟩
    refine ⟨x,hx,?_⟩
    rw [←translate_comp,sub_translate]
    exact hxz

abbrev WitnessIndex := RatUnit × ℕ × (Fin 2→ℤ)

def envelopeTerm (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (i:Fin 3) (w:WitnessIndex) (z:Plane):ℝ :=
  if z∈thick radius (K i w.1 w.2.1) w.2.2 then qval w.1 else 0

theorem envelopeTerm_bounds (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (i:Fin 3) (w:WitnessIndex) (z:Plane) :
    envelopeTerm radius K i w z∈Icc (0:ℝ) 1 := by
  unfold envelopeTerm
  split
  · exact qval_bounds _
  · simp

def envelope (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane) (i:Fin 3) (z:Plane):ℝ :=
  ⨆ w:WitnessIndex,envelopeTerm radius K i w z

theorem envelopeTerm_le (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane) (i:Fin 3) (z:Plane) (w:WitnessIndex) :
    envelopeTerm radius K i w z≤envelope radius K i z :=
  by
    unfold envelope
    have hb : BddAbove (Set.range (fun j:WitnessIndex=>envelopeTerm radius K i j z)):=by
      refine ⟨1,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (envelopeTerm_bounds radius K i j z).2
    exact le_ciSup hb w

theorem envelope_bounds (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane) (i:Fin 3) (z:Plane):
    envelope radius K i z∈Icc (0:ℝ) 1 := by
  let w:WitnessIndex := (⟨0,by simp⟩,0,0)
  exact ⟨(envelopeTerm_bounds radius K i w z).1.trans (envelopeTerm_le radius K i z w),
    ciSup_le (fun w=>(envelopeTerm_bounds radius K i w z).2)⟩

theorem envelope_meas (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (hK:∀ i q n,IsCompact (K i q n)) (i:Fin 3) : Measurable (envelope radius K i) := by
  apply Measurable.iSup
  intro w
  unfold envelopeTerm
  exact Measurable.ite (thick_closed (hK i w.1 w.2.1) w.2.2).measurableSet measurable_const measurable_const

theorem envelope_periodic (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane) (i:Fin 3):
    Periodic (envelope radius K i) := by
  intro z h
  change envelope radius K i (translate z h)=envelope radius K i z
  apply le_antisymm
  · apply ciSup_le
    intro w
    have he:envelopeTerm radius K i w (translate z h)=
        envelopeTerm radius K i (w.1,w.2.1,w.2.2-h) z := by
      unfold envelopeTerm
      have H:=thick_translate (K:=K i w.1 w.2.1) (radius:=radius) (w.2.2-h) h z
      rw [sub_add_cancel] at H
      simp only [H]
    rw [he]
    exact envelopeTerm_le radius K i z _
  · apply ciSup_le
    intro w
    have he:envelopeTerm radius K i w z=
        envelopeTerm radius K i (w.1,w.2.1,w.2.2+h) (translate z h) := by
      unfold envelopeTerm
      rw [thick_translate]
    rw [he]
    exact envelopeTerm_le radius K i (translate z h) _

theorem envelope_sum_le (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (hs:∀ z:Plane,∀ w:Fin 3→WitnessIndex,∑ i,envelopeTerm radius K i (w i) z≤1) (z:Plane) :
    (∑ i,envelope radius K i z)≤1 := by
  by_contra! H
  let e:ℝ:=((∑ i,envelope radius K i z)-1)/6
  have he:0<e:=by dsimp [e]; linarith
  have hchoose (i:Fin 3):∃ w:WitnessIndex,envelope radius K i z-e<envelopeTerm radius K i w z := by
    apply exists_lt_of_lt_ciSup
    change envelope radius K i z-e<envelope radius K i z
    linarith
  choose w hw using hchoose
  have hsum:=Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty: (Finset.univ:Finset (Fin 3)).Nonempty)
    (fun i _=>hw i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  norm_num at hsum
  have H2:=hs z w
  dsimp [e] at hsum
  linarith

def envelopeClassifier (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (hK:∀ i q n,IsCompact (K i q n)) (hs:∀ z,∑ i,envelope radius K i z≤1) :
    ProbabilityClassifier where
  probability z i:=envelope radius K i z+(1-∑ j,envelope radius K j z)/3
  nonnegative z i:=by linarith [(envelope_bounds radius K i z).1,hs z]
  atMostOne z i:=by
    have hL:envelope radius K i z≤∑ j,envelope radius K j z :=
      Finset.single_le_sum (fun j _=>(envelope_bounds radius K j z).1) (Finset.mem_univ i)
    linarith [hs z]
  sumOne z:=by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; ring
  borel i:=(envelope_meas radius K hK i).add
    ((measurable_const.sub (Finset.measurable_sum _ (fun j _=>envelope_meas radius K hK j))).div_const 3)
  periodic i z h:=by
    change envelope radius K i (translate z h)+ (1-∑ j,envelope radius K j (translate z h))/3=_
    simp_rw [show ∀ j:Fin 3,envelope radius K j (translate z h)=envelope radius K j z from fun j=>envelope_periodic radius K j z h]

theorem envelopeClassifier_ge (radius:ℝ) (K:Fin 3→RatUnit→ℕ→Set Plane)
    (hK:∀ i q n,IsCompact (K i q n)) (hs:∀ z,∑ i,envelope radius K i z≤1) (i:Fin 3) (z:Plane):
    envelope radius K i z≤(envelopeClassifier radius K hK hs).probability z i := by
  change _≤_+(1-∑ j,envelope radius K j z)/3
  linarith [hs z]

/-- Borel gluing: almost-everywhere limits of feasible profiles possess an
actual globally Borel periodic classifier. The level-set compact exhaustion
avoids projections of arbitrary Borel sets. -/
theorem recoverProfile {radius:ℝ} (data:TorusDistribution) (P:ℕ→Profile radius)
    (a:Ω→ℝ) (ha:Measurable a) (haB:∀ x,a x∈Icc (0:ℝ) 1)
    (hconv:∀ᵐ x ∂jointMeasure data,Tendsto (fun n=>(P n).lower x) atTop (𝓝 (a x))) :
    ∃ R:Profile radius,R.lower=ᵐ[jointMeasure data] a := by
  let G:Fin 3→Set Plane:=fun i=>{x | Tendsto (fun n=>(P n).lower (i,x)) atTop (𝓝 (a (i,x)))}
  have hGm(i:Fin 3):MeasurableSet (G i):=
    measurableSet_tendsto_fun (fun n=>(P n).meas.comp (measurable_const.prodMk measurable_id))
      (ha.comp (measurable_const.prodMk measurable_id))
  have hGjoint:MeasurableSet {z:Ω | Tendsto (fun n=>(P n).lower z) atTop (𝓝 (a z))}:=
    measurableSet_tendsto_fun (fun n=>(P n).meas) ha
  have hG(i:Fin 3):∀ᵐ x ∂data.measure i,x∈G i:=(joint_ae data hGjoint).mp hconv i
  let S:Fin 3→RatUnit→Set Plane:=fun i q=>G i ∩ {x | qval q≤a (i,x)}
  have hSm(i:Fin 3)(q:RatUnit):MeasurableSet (S i q):=
    (hGm i).inter (measurableSet_le measurable_const (ha.comp (measurable_const.prodMk measurable_id)))
  have H(i:Fin 3)(q:RatUnit):∃ K:ℕ→Set Plane,(∀ n,IsCompact (K n)) ∧ (∀ n,K n⊆S i q) ∧
      ∀ᵐ x ∂data.measure i,x∈S i q→∃ n,x∈K n := by
    letI:=classMeasure_finite data i
    exact compact_cover_ae _ (hSm i q)
  choose K hK hsub hcover using H
  have hwrap : ∀ z:Plane,∀ w:Fin 3→WitnessIndex,∑ i,envelopeTerm radius K i (w i) z≤1 := by
    intro z w
    have ht(i:Fin 3):∃ x:ℕ→ℝ, (∀ n,x n≤(P n).classifier.probability z i)∧
        ∃ c:ℝ,Tendsto x atTop (𝓝 c) ∧ envelopeTerm radius K i (w i) z≤c := by
      by_cases hz:z∈thick radius (K i (w i).1 (w i).2.1) (w i).2.2
      · have hz0:=hz
        obtain ⟨x,hx,hxz⟩:=hz
        have hS:=hsub i (w i).1 (w i).2.1 hx
        refine ⟨fun n=>(P n).lower (i,x),?_,a (i,x),hS.1,?_⟩
        · intro n
          let h:= (w i).2.2
          have he:z=translate (translate z (-h)) h:=by rw [translate_comp,neg_add_cancel,translate_zero]
          have hh:l2 (sub (translate z (-h)) x)≤radius:=by
            rw [he,sub_translate] at hxz
            exact hxz
          have H:=(P n).safe i x (translate z (-h)) hh
          rw [show (P n).classifier.probability (translate z (-h)) i=(P n).classifier.probability z i from
            (P n).classifier.periodic i z (-h)] at H
          exact H
        · rw [envelopeTerm,if_pos hz0]
          exact hS.2
      · refine ⟨fun _=>0,fun n=>(P n).classifier.nonnegative z i,0,tendsto_const_nhds,?_⟩
        simp [envelopeTerm,hz]
    choose b hb c hc hbnd using ht
    have hlim:Tendsto (fun n=>∑ i,b i n) atTop (𝓝 (∑ i,c i)) :=
      tendsto_finsetSum _ (fun i _=>(hc i))
    have hle:∀ n,∑ i,b i n≤1:=fun n=>
      (Finset.sum_le_sum (fun i _=>hb i n)).trans ((P n).classifier.sumOne z).le
    have H:=le_of_tendsto hlim (Filter.Eventually.of_forall hle)
    exact (Finset.sum_le_sum (fun i _=>hbnd i)).trans H
  let C:=envelopeClassifier radius K hK (fun z=>envelope_sum_le radius K hwrap z)
  let G' : Fin 3→Set Plane:=fun i=>G i ∩ ⋂ q:RatUnit,({x | a (i,x)<qval q} ∪ ⋃ n,K i q n)
  have hG'm(i:Fin 3):MeasurableSet (G' i):=by
    unfold G'
    refine (hGm i).inter (MeasurableSet.iInter fun q=>?_ )
    exact (measurableSet_lt (ha.comp (measurable_const.prodMk measurable_id)) measurable_const).union
      (MeasurableSet.iUnion fun n=>(hK i q n).measurableSet)
  have hG' (i:Fin 3):∀ᵐ x ∂data.measure i,x∈G' i:=by
    have hall:∀ᵐ x ∂data.measure i,∀ q:RatUnit,x∈S i q→∃ n,x∈K i q n:=by
      rw [ae_all_iff]
      exact hcover i
    filter_upwards [hG i,hall] with x hx hh
    refine ⟨hx,Set.mem_iInter.mpr (fun q=>?_ )⟩
    by_cases h:a (i,x)<qval q
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr (hh q ⟨hx,le_of_not_gt h⟩))
  let lower:Ω→ℝ:=fun z=>if z.2∈G' z.1 then a z else 0
  have hlm:Measurable lower:=by
    apply measurable_sections
    intro i
    change Measurable (fun x:Plane=>if x∈G' i then a (i,x) else 0)
    exact Measurable.ite (hG'm i) (ha.comp (show Measurable (fun x:Plane=>(i,x)) by fun_prop)) measurable_const
  let R:Profile radius:={
    classifier:=C
    lower:=lower
    meas:=hlm
    bounds:=fun x=>by
      dsimp [lower]
      split
      · exact haB x
      · simp
    safe:=by
      intro i x z hz
      change (if x∈G' i then a (i,x) else 0)≤C.probability z i
      split
      · rename_i hx
        have hEnv:envelope radius K i z≤C.probability z i:=
          envelopeClassifier_ge radius K hK _ i z
        refine le_trans ?_ hEnv
        by_contra! hn
        obtain ⟨q,hql,hqu⟩:=exists_rat_btwn hn
        have hq0:(0:ℚ)≤q:=by exact_mod_cast ((envelope_bounds radius K i z).1.trans hql.le)
        have hq1:q≤1:=by exact_mod_cast (hqu.le.trans (haB (i,x)).2)
        let q':RatUnit:=⟨q,hq0,hq1⟩
        have hxq: x∈({x | a (i,x)<qval q'} ∪ ⋃ n,K i q' n):=(Set.mem_iInter.mp hx.2) q'
        have hxK:∃ n,x∈K i q' n := by
          rcases hxq with h|h
          · exact False.elim (not_lt_of_ge hqu.le h)
          · exact mem_iUnion.mp h
        obtain ⟨n,hnK⟩:=hxK
        let w:WitnessIndex:=(q',n,0)
        have hthick:z∈thick radius (K i q' n) 0:=⟨x,hnK,by rwa [translate_zero]⟩
        have H:=envelopeTerm_le radius K i z w
        change (if z∈thick radius (K i q' n) 0 then qval q' else 0)≤_ at H
        rw [if_pos hthick] at H
        exact (not_le_of_gt hql) H
      · exact C.nonnegative z i
    }
  refine ⟨R,?_⟩
  have hM:MeasurableSet {z:Ω | z.2∈G' z.1}:=by
    have he:{z:Ω | z.2∈G' z.1}=⋃ i:Fin 3,({i}:Set (Fin 3))×ˢ G' i:=by
      ext z
      simp only [mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff]
      constructor
      · intro h; exact ⟨z.1,rfl,h⟩
      · rintro ⟨i,hi,h⟩; simpa [←hi] using h
    rw [he]
    exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (hG'm i)
  have hAE:∀ᵐ z ∂jointMeasure data,z.2∈G' z.1 :=(joint_ae data hM).mpr hG'
  filter_upwards [hAE] with z hz
  change (if z.2∈G' z.1 then a z else 0)=a z
  exact if_pos hz

end
end CertifiedRobustness20.GeometryExtensions


-- === AttainFinal.lean ===
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

theorem CE_tendsto {f:ℕ→ℝ} {a:ℝ} (hf:∀ n,f n∈Icc (0:ℝ) 1) (ha:a∈Icc (0:ℝ) 1)
    (h:Tendsto f atTop (𝓝 a)):Tendsto (fun n=>CE (f n)) atTop (𝓝 (CE a)) := by
  by_cases h0:0<a
  · have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log h0.ne').tendsto.comp h).neg
    have hpos:∀ᶠ n in atTop,0<f n:=h.eventually (Ioi_mem_nhds h0)
    simp only [CE,probabilityLoss,if_pos h0]
    refine H.congr' ?_
    filter_upwards [hpos] with n hn
    simp [probabilityLoss,hn]
  · have he:a=0:=le_antisymm (le_of_not_gt h0) ha.1
    subst a
    have ht:CE 0=⊤:=by simp [CE,probabilityLoss]
    rw [ht]
    apply tendsto_order.mpr
    constructor
    · intro b hb
      let c:=lowerFromLoss (b+1)
      have hfin:b+1<⊤:=ENNReal.add_lt_top.mpr ⟨hb,by simp⟩
      have hc:0<c:=by unfold c lowerFromLoss; rw [if_neg hfin.ne]; positivity
      have H:∀ᶠ n in atTop,f n<c:=h.eventually (Iio_mem_nhds hc)
      filter_upwards [H] with n hn
      have hle:=CE_antitone (hf n).1 hn.le (lowerFromLoss_bounds (b+1)).2
      rw [show CE c=b+1 from CE_lowerFromLoss _] at hle
      exact (ENNReal.lt_add_right hb.ne (by simp)).trans_le hle
    · intro b hb
      exact False.elim (not_lt_of_ge le_top hb)

theorem exists_min_profile (radius:ℝ) (data:TorusDistribution) :
    ∃ R:Profile radius,R.cost data≤ infCost radius data := by
  let e:ℕ→ℝ:=fun n=>((n:ℝ)+1)⁻¹
  have he(n:ℕ):0<e n:=inv_pos.mpr (by positivity)
  choose P hP using (fun n=>nearOpt radius data (e n) (he n))
  have hc:CauchySeq (fun n=>(P n).toL2 data):=by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hlim: Tendsto e atTop (𝓝 0):=inverseNat_tendsto
    obtain ⟨N,hN⟩:=eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (show 0<ε^2/8 by positivity)))
    refine ⟨N,?_⟩
    intro n hn m hm
    have H:=nearOpt_gap_bound data (P n) (P m) (he n).le (he m).le (hP n).le (hP m).le
    rw [dist_eq_norm]
    have hn':e n<ε^2/8:=hN n hn
    have hm':e m<ε^2/8:=hN m hm
    have H1:‖(P n).toL2 data-(P m).toL2 data‖^2<ε^2:=H.trans_lt (by linarith)
    by_contra! h
    nlinarith [sq_nonneg (‖(P n).toL2 data-(P m).toL2 data‖-ε)]
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete hc
  obtain ⟨ns,hns,hae⟩:=(tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let uM:Ω→ℝ:=(Lp.aestronglyMeasurable u).aemeasurable.mk u
  have huM:Measurable uM:=(Lp.aestronglyMeasurable u).aemeasurable.measurable_mk
  have huM' : (u:Ω→ℝ)=ᵐ[jointMeasure data] uM :=(Lp.aestronglyMeasurable u).aemeasurable.ae_eq_mk
  let a:Ω→ℝ:=fun x=>max 0 (min 1 (uM x))
  have ha:Measurable a:=measurable_const.max (measurable_const.min huM)
  have haB(x:Ω):a x∈Icc (0:ℝ) 1:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hAE:∀ᵐ x ∂jointMeasure data, Tendsto (fun n=>(P (ns n)).lower x) atTop (𝓝 (a x)) := by
    have hall:∀ᵐ x ∂jointMeasure data,∀ n,(P (ns n)).toL2 data x=(P (ns n)).lower x:=by
      rw [ae_all_iff]
      exact fun n=>(P (ns n)).toL2_ae data
    filter_upwards [hae,hall,huM'] with x hx hseq hm
    have H:Tendsto (fun n=>(P (ns n)).lower x) atTop (𝓝 (uM x)):=by
      rw [←hm]
      exact hx.congr (fun n=>hseq n)
    have hbounded: uM x∈Icc (0:ℝ) 1:=isClosed_Icc.mem_of_tendsto H
      (Filter.Eventually.of_forall (fun n=>(P (ns n)).bounds x))
    have heq:a x=uM x:=by dsimp [a]; rw [min_eq_right hbounded.2,max_eq_right hbounded.1]
    rwa [heq]
  obtain ⟨R,hR⟩:=recoverProfile data (fun n=>P (ns n)) a ha haB hAE
  refine ⟨R,?_⟩
  have hcost: Tendsto (fun n=>(P (ns n)).cost data) atTop (𝓝 (infCost radius data)):=by
    have hlim : Tendsto (fun n=>ENNReal.ofReal (e (ns n))) atTop (𝓝 0) := by
      have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (inverseNat_tendsto.comp hns.tendsto_atTop)
      simpa [e,Function.comp_def] using H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n=>infCost radius data+ENNReal.ofReal (e (ns n))) atTop (𝓝 (infCost radius data)) by
        simpa using tendsto_const_nhds.add hlim)
      (Filter.Eventually.of_forall (fun n=>infCost_le (P (ns n)) data))
      (Filter.Eventually.of_forall (fun n=>(hP (ns n)).le))
  have hFatou:=lintegral_liminf_le (u:=(atTop:Filter ℕ)) (μ:=jointMeasure data) (fun n=>(P (ns n)).cost_meas)
  have ht:∀ᵐ x ∂jointMeasure data,liminf (fun n=>CE ((P (ns n)).lower x)) atTop=CE (R.lower x) := by
    filter_upwards [hAE,hR] with x hx hr
    rw [hr]
    exact (CE_tendsto (fun n=>(P (ns n)).bounds x) (haB x) hx).liminf_eq
  rw [lintegral_congr_ae ht] at hFatou
  change R.cost data≤liminf (fun n=>(P (ns n)).cost data) atTop at hFatou
  rw [hcost.liminf_eq] at hFatou
  exact hFatou

theorem solution : HardBallCrossEntropyBorelAttainment := by
  intro data radius h0 h1
  obtain ⟨R,hR⟩:=exists_min_profile radius data
  refine ⟨R.classifier,?_ ,?_⟩
  · exact ((profile_risk_le R data).trans hR).trans_lt (infCost_finite radius data)
  · intro competitor
    exact ((profile_risk_le R data).trans hR).trans (infCost_le_risk radius data competitor)

end
end CertifiedRobustness20.GeometryExtensions
theorem BR.solution : CertifiedRobustness20.GeometryExtensions.HardBallCrossEntropyBorelAttainment :=
  CertifiedRobustness20.GeometryExtensions.solution

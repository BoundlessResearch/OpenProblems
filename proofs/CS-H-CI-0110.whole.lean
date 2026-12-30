import Boundless.Problems.Curated.CS_H_CI_0110
/- CS-H-CI-0110. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0110
open MeasureTheory ProbabilityTheory Set Real
variable {I : Type} [Fintype I] [DecidableEq I]

def joint (I : Type) [Fintype I] (μ : Measure ℝ) : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => μ)

def shift (i : I) (t : ℝ) (x : I → ℝ) (j : I) := x j + if j = i then t else 0

def visible (I : Type) [Fintype I] (μ : Measure ℝ) (f : (I → ℝ) → I → ℝ) :=
  (joint I μ).map f

def after (μ : Measure ℝ) (f : (I → ℝ) → I → ℝ) (i : I) (t : ℝ) :=
  (joint I μ).map (f ∘ shift i t)

def examplePair (I : Type) [Fintype I] [DecidableEq I] (μ ν : Measure ℝ)
    (f : (I → ℝ) ≃ₜ (I → ℝ)) (t : ℝ) :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  μ.IsOpenPosMeasure ∧ ν.IsOpenPosMeasure ∧ 0 < t ∧ Differentiable ℝ f ∧ Differentiable ℝ f.symm ∧
  visible I μ f = visible I ν id ∧
  (∀ i, after μ f i t = after ν id i t ∧ after μ f i t ≠ visible I μ f ∧
    after μ id i t ≠ visible I μ id ∧ after ν id i t ≠ visible I ν id) ∧
  ¬ ∃ (σ : Equiv.Perm I) (c b : I → ℝ), ∀ x i, f x i = c i * x (σ i) + b i

def wave (x : ℝ) := x + sin x / 2

theorem slope (x : ℝ) : HasDerivAt wave (1 + cos x / 2) x :=
  (hasDerivAt_id' x).add ((Real.hasDerivAt_sin x).div_const 2)

theorem smooth : Differentiable ℝ wave := fun x => (slope x).differentiableAt

theorem rising : StrictMono wave := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(slope x).deriv]
  linarith [neg_one_le_cos x]

theorem onto : Function.Surjective wave := by
  intro y
  have h : y ∈ Icc (wave (y-1)) (wave (y+1)) := by
    unfold wave
    constructor <;> linarith [sin_le_one (y-1),neg_one_le_sin (y+1)]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : y-1 ≤ y+1)
    smooth.continuous.continuousOn h
  exact ⟨x,hx⟩

theorem nonlinear (a b : ℝ) (h : ∀ x, wave x = a*x+b) : False := by
  have h0 := h 0
  have h1 := h π
  have h2 := h (π/2)
  simp [wave] at h0 h1 h2
  linarith

theorem strictMass (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    StrictMono (fun x => μ (Iio x)) := by
  intro x y h
  have hd : Disjoint (Iio x) (Ioo x y) :=
    Set.disjoint_left.mpr fun _ h1 h2 => (lt_asymm h1 h2.1)
  have hs : Iio x ∪ Ioo x y ⊆ Iio y := by
    rintro z (hz|hz)
    · exact lt_trans hz h
    exact hz.2
  have hm := measure_mono (μ := μ) hs
  rw [measure_union hd measurableSet_Ioo] at hm
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top μ _)
    (isOpen_Ioo.measure_pos μ (Set.nonempty_Ioo.mpr h)).ne') hm

theorem moved (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (i : I) (t : ℝ) (ht : 0 < t) : after μ id i t ≠ visible I μ id := by
  have hm : Measurable (shift i t) :=
    Measurable.of_eval fun j => (measurable_pi_apply j).add_const _
  intro he
  change (joint I μ).map (shift i t) = (joint I μ).map id at he
  rw [Measure.map_id] at he
  have proj : (joint I μ).map (Function.eval i) = μ :=
    (measurePreserving_eval (fun _ : I => μ) i).map_eq
  have e := congrArg (Measure.map (Function.eval i)) he
  rw [proj,Measure.map_map (measurable_pi_apply i) hm] at e
  have mt : Measurable (fun x : ℝ => x+t) := measurable_id.add_const t
  have ee : μ.map (fun x => x+t) = μ := by
    conv => lhs; arg 2; rw [← proj]
    rw [Measure.map_map mt (measurable_pi_apply i)]
    convert e using 2
    funext x
    simp [Function.comp,Function.eval,shift]
  have eq := congrArg (fun ν : Measure ℝ => ν (Iio t)) ee
  change μ.map (fun x => x+t) (Iio t) = μ (Iio t) at eq
  rw [Measure.map_apply mt measurableSet_Iio] at eq
  rw [show (fun x : ℝ => x+t) ⁻¹' Iio t = Iio 0 by ext; simp] at eq
  exact (strictMass μ ht).ne eq

def liftWave (I : Type) : (I → ℝ) ≃ₜ (I → ℝ) :=
  Homeomorph.piCongrRight (fun _ : I => (rising.orderIsoOfSurjective wave onto).toHomeomorph)

theorem construction (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    examplePair I μ (μ.map wave) (liftWave I) (2*π) := by
  have hm := smooth.continuous.measurable
  have : IsProbabilityMeasure (μ.map wave) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
  have : (μ.map wave).IsOpenPosMeasure := smooth.continuous.isOpenPosMeasure_map onto
  have hp : 0 < 2 * π := by linarith [Real.pi_pos]
  have eq : (joint I μ).map (liftWave I) = joint I (μ.map wave) :=
    Measure.pi_map_pi (μ := fun _ : I => μ) (f := fun _ => wave) (fun _ => hm.aemeasurable)
  have eo : visible I μ (liftWave I) = visible I (μ.map wave) id := by
    unfold visible
    rw [Measure.map_id,eq]
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,hp,?_,?_,eo,?_,?_⟩
  · exact differentiable_pi.mpr fun i => smooth.comp (differentiable_apply i)
  · let e := (rising.orderIsoOfSurjective wave onto).toHomeomorph
    have hinv : Differentiable ℝ e.symm := by
      intro y
      exact (HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
        (slope (e.symm y)) (by linarith [neg_one_le_cos (e.symm y)])
        (Filter.Eventually.of_forall fun z => e.apply_symm_apply z)).differentiableAt
    exact differentiable_pi.mpr fun i => hinv.comp (differentiable_apply i)
  · intro i
    have hs : Measurable (shift i (2*π)) :=
      Measurable.of_eval fun j => (measurable_pi_apply j).add_const _
    have ei : after μ (liftWave I) i (2*π) = after (μ.map wave) id i (2*π) := by
      unfold after
      rw [← eq,Function.id_comp,Measure.map_map hs (liftWave I).continuous.measurable]
      congr 1
      funext x j
      change wave (x j + if j = i then 2*π else 0) = wave (x j) + if j = i then 2*π else 0
      by_cases hj : j = i
      · simp [hj,wave,Real.sin_add_two_pi]
        ring
      simp [hj]
    refine ⟨ei,?_,moved μ i _ hp,moved _ i _ hp⟩
    rw [ei,eo]
    exact moved _ i _ hp
  rintro ⟨σ,c,b,h⟩
  let i := Classical.arbitrary I
  exact nonlinear (c i) (b i) (fun x => h (fun _ => x) i)

theorem witness (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ μ ν f t, examplePair I μ ν f t := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact ⟨_,_,_,_,construction I (gaussianReal 0 1)⟩

def translation (t : ℝ) (x : ℝ) := x + t

theorem criterion (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (h : ℝ ≃o ℝ) (t : ℝ) :
    μ.map (h ∘ translation t) = (μ.map h).map (translation t) ↔
      ∀ x, h (x+t) = h x + t := by
  have mt : Measurable (translation t) := measurable_id.add_const _
  have mh := h.continuous.measurable
  rw [Measure.map_map mt mh]
  constructor
  · intro he x
    let y := h.symm (h (x+t)-t)
    have hy : h y = h (x+t)-t := h.apply_symm_apply _
    have h1 : (h ∘ translation t) ⁻¹' Iio (h (x+t)) = Iio x := by
      ext z
      simp [translation]
    have h2 : (translation t ∘ h) ⁻¹' Iio (h (x+t)) = Iio y := by
      ext z
      change h z + t < h (x+t) ↔ z < y
      rw [← lt_sub_iff_add_lt,← hy,h.lt_iff_lt]
    have e := congrArg (fun η : Measure ℝ => η (Iio (h (x+t)))) he
    change (μ.map (h ∘ translation t)) (Iio (h (x+t))) =
      (μ.map (translation t ∘ h)) (Iio (h (x+t))) at e
    rw [Measure.map_apply (mh.comp mt) measurableSet_Iio,
      Measure.map_apply (mt.comp mh) measurableSet_Iio,h1,h2] at e
    have heq : x = y := (strictMass μ).injective e
    rw [← heq] at hy
    linarith
  intro e
  exact congrArg (fun f : ℝ → ℝ => μ.map f) (funext e)

def emptyModel (n : ℕ) (μ : Measure ℝ) (f : Vec n → Vec n) (t : ℝ) : SCM n n where
  A := fun _ _ => 0
  noise := fun _ => μ
  target := Equiv.refl _
  scale := fun _ => 1
  offset := fun _ => t
  mix := f
  base := id
  post := fun k => shift k t

theorem emptyOK (n : ℕ) (μ : Measure ℝ) (f : Vec n → Vec n) (t : ℝ)
    (hμ : IsProbabilityMeasure μ) (hs : μ.IsOpenPosMeasure)
    (hf : Topology.IsEmbedding f) (hd : Differentiable ℝ f)
    (hn : ∀ k : Fin n, after μ id k t ≠ visible (Fin n) μ id) :
    admissible (emptyModel n μ f t) := by
  refine ⟨⟨fun _ => 0, by simp [emptyModel]⟩,fun _ => ⟨hμ,hs⟩,hf,hd,
    measurable_id,by simp [emptyModel],fun k => ⟨zero_lt_one,?_,?_,hn k⟩⟩
  · exact Measurable.of_eval fun j => (measurable_pi_apply j).add_const _
  intro e i
  by_cases h : i = k <;> simp [emptyModel,shift,h]

theorem solve : OpenProblem := by
  obtain ⟨μ,ν,f,t,hm,hn,sm,sn,_,df,_,eq,post,ne⟩ := witness (Fin 2)
  refine ⟨2,2,by decide,by decide,emptyModel 2 μ f t,emptyModel 2 ν id t,
    emptyOK 2 μ f t hm sm f.isEmbedding df (fun k => (post k).2.2.1),
    emptyOK 2 ν id t hn sn .id differentiable_id (fun k => (post k).2.2.2),
    ⟨eq,fun k => (post k).1⟩,?_⟩
  rintro ⟨σ,c,_,_,hf,_⟩
  apply ne
  refine ⟨σ.symm,c,fun _ => 0,fun x i => ?_⟩
  rw [add_zero]
  exact (congrFun (hf x) i).symm

end Boundless.Curated.CS_H_CI_0110

theorem BR.solution : Boundless.Curated.CS_H_CI_0110.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0110.solve

#print axioms BR.solution

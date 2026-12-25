import Boundless.Problems.OL.AnytimeConstant
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace CS_H_OL_0057_Upper

open MeasureTheory ProbabilityTheory Finset
open Boundless.Problems.OL.AnytimeConstant

private lemma isMarkov_ofFun {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) :
    IsMarkovKernel (Kernel.ofFunOfCountable ν) :=
  ⟨fun a => by simp [Kernel.ofFunOfCountable]; exact hν a⟩

private lemma isProb_law {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π : Policy K) (t : ℕ) :
    IsProbabilityMeasure (law ν π t) := by
  induction t with
  | zero => dsimp [law]; infer_instance
  | succ t ih =>
    dsimp [law]
    have _ := ih
    have _ := π.markov t
    have _ := isMarkov_ofFun ν hν
    infer_instance

private lemma measurable_snoc {K t : ℕ} :
    Measurable (fun p : Hist K t × (Fin K × ℝ) =>
      Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private def prefixProj {K : ℕ} (t d : ℕ) (h : Hist K (t + d)) : Hist K t :=
  fun i => h ⟨i.1, by omega⟩

private lemma measurable_prefixProj {K t d : ℕ} :
    Measurable (prefixProj (K := K) t d) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨i.1, by omega⟩ : Fin (t + d))

private lemma prefixProj_snoc {K t d : ℕ} (h : Hist K (t + d)) (x : Fin K × ℝ) :
    prefixProj t (d + 1) (Fin.snoc (α := fun _ => Fin K × ℝ) h x) = prefixProj t d h := by
  funext i
  dsimp [prefixProj]
  have hcast : (⟨i.1, by omega⟩ : Fin (t + d + 1)) =
      (⟨i.1, by omega⟩ : Fin (t + d)).castSucc := Fin.ext rfl
  rw [hcast, Fin.snoc_castSucc]

private lemma law_map_prefixProj {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π : Policy K) (t d : ℕ) :
    (law ν π (t + d)).map (prefixProj t d) = law ν π t := by
  induction d with
  | zero =>
    have hid : prefixProj (K := K) t 0 = id := by
      funext h i; rfl
    rw [hid, Measure.map_id]
    rfl
  | succ d ih =>
    have _ : IsProbabilityMeasure (law ν π (t + d)) := isProb_law ν hν π (t + d)
    have _ : IsMarkovKernel (π.κ (t + d)) := π.markov (t + d)
    have _ : IsMarkovKernel (Kernel.ofFunOfCountable ν) := isMarkov_ofFun ν hν
    let κ := π.κ (t + d) ⊗ₖ Kernel.prodMkLeft (Hist K (t + d)) (Kernel.ofFunOfCountable ν)
    change (((law ν π (t + d) ⊗ₘ κ).map
      (fun p => Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2)).map
        (prefixProj (K := K) t (d + 1))) = law ν π t
    rw [Measure.map_map (measurable_prefixProj (K := K) (t := t) (d := d + 1))
      (measurable_snoc (K := K) (t := t + d))]
    have hcomp : (prefixProj (K := K) t (d + 1) ∘
        fun p : Hist K (t + d) × (Fin K × ℝ) =>
          Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) =
        prefixProj t d ∘ Prod.fst := by
      funext p
      exact prefixProj_snoc p.1 p.2
    rw [hcomp, ← Measure.map_map (measurable_prefixProj (K := K) (t := t) (d := d)) measurable_fst]
    change ((law ν π (t + d) ⊗ₘ κ).fst).map (prefixProj t d) = law ν π t
    rw [Measure.fst_compProd, ih]

private def tailProj {K : ℕ} (a s : ℕ) (h : Hist K (a + s)) : Hist K s :=
  fun i => h ⟨a + i.1, by omega⟩

private lemma measurable_tailProj {K a s : ℕ} :
    Measurable (tailProj (K := K) a s) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨a + i.1, by omega⟩ : Fin (a + s))

private lemma tailProj_snoc {K a s : ℕ} (h : Hist K (a + s)) (x : Fin K × ℝ) :
    tailProj a (s + 1) (Fin.snoc (α := fun _ => Fin K × ℝ) h x) =
      Fin.snoc (α := fun _ => Fin K × ℝ) (tailProj a s h) x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · dsimp [tailProj]
    have hlast : (⟨a + s, by omega⟩ : Fin (a + s + 1)) = Fin.last (a + s) := Fin.ext rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]
  · intro j
    dsimp [tailProj]
    have hcast : (⟨a + j.1, by omega⟩ : Fin (a + s + 1)) =
        (⟨a + j.1, by omega⟩ : Fin (a + s)).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

private lemma compProd_kernel_apply_eq {K t : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π : Policy K) (h : Hist K t)
    {S : Set (Hist K t × (Fin K × ℝ))} (hS : MeasurableSet S) :
    (π.κ t ⊗ₖ Kernel.prodMkLeft (Hist K t) (Kernel.ofFunOfCountable ν)) h (Prod.mk h ⁻¹' S) =
      ∫⁻ b : Fin K, ν b {y | (h, (b, y)) ∈ S} ∂(π.κ t h) := by
  have _ := π.markov t
  have _ := isMarkov_ofFun ν hν
  rw [Kernel.compProd_apply (measurable_prodMk_left hS)]
  refine lintegral_congr fun b => ?_
  rw [Kernel.prodMkLeft_apply']
  change (ν b) (Prod.mk b ⁻¹' (Prod.mk h ⁻¹' S)) = _
  congr 1

private lemma law_map_tailProj {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π π_base : Policy K) (a m : ℕ)
    (hagree : ∀ u < m, ∀ h : Hist K (a + u),
      π.κ (a + u) h = π_base.κ u (tailProj a u h)) :
    ∀ s ≤ m, (law ν π (a + s)).map (tailProj a s) = law ν π_base s := by
  intro s hs
  induction s with
  | zero =>
    have _ : IsProbabilityMeasure (law ν π (a + 0)) := isProb_law ν hν π (a + 0)
    have _ : IsProbabilityMeasure (law ν π_base 0) := isProb_law ν hν π_base 0
    ext S hS
    let x0 : Hist K 0 := fun i => i.elim0
    by_cases hx : x0 ∈ S
    · have hS_univ : S = Set.univ := by
        ext x; constructor
        · intro _; trivial
        · intro _; have heq : x = x0 := funext fun i => i.elim0; rwa [heq]
      rw [hS_univ, Measure.map_apply measurable_tailProj MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
      symm
      exact measure_univ
    · have hS_emp : S = ∅ := by
        ext x; constructor
        · intro hmem; have heq : x = x0 := funext fun i => i.elim0; exact hx (heq ▸ hmem)
        · intro hmem; exact False.elim hmem
      rw [hS_emp, Measure.map_apply measurable_tailProj MeasurableSet.empty, Set.preimage_empty,
        measure_empty, measure_empty]
  | succ s ih =>
    have _ : IsProbabilityMeasure (law ν π (a + s)) := isProb_law ν hν π (a + s)
    have _ : IsProbabilityMeasure (law ν π_base s) := isProb_law ν hν π_base s
    have _ : IsMarkovKernel (π.κ (a + s)) := π.markov (a + s)
    have _ : IsMarkovKernel (π_base.κ s) := π_base.markov s
    have _ : IsMarkovKernel (Kernel.ofFunOfCountable ν) := isMarkov_ofFun ν hν
    let κ₁ := π.κ (a + s) ⊗ₖ Kernel.prodMkLeft (Hist K (a + s)) (Kernel.ofFunOfCountable ν)
    let κ₂ := π_base.κ s ⊗ₖ Kernel.prodMkLeft (Hist K s) (Kernel.ofFunOfCountable ν)
    have hprod_map :
        ((law ν π (a + s)) ⊗ₘ κ₁).map (Prod.map (tailProj a s) id) =
          (law ν π_base s) ⊗ₘ κ₂ := by
      ext S hS
      have hm_map : Measurable (Prod.map (tailProj (K := K) a s) (id : Fin K × ℝ → Fin K × ℝ)) :=
        (measurable_tailProj (K := K) (a := a) (s := s)).prodMap measurable_id
      rw [Measure.map_apply hm_map hS, Measure.compProd_apply (hm_map hS),
        Measure.compProd_apply hS]
      have hker : ∀ h : Hist K (a + s),
          κ₁ h (Prod.mk h ⁻¹' ((Prod.map (tailProj a s) id) ⁻¹' S)) =
            κ₂ (tailProj a s h) (Prod.mk (tailProj a s h) ⁻¹' S) := fun h => by
        rw [compProd_kernel_apply_eq ν hν π h (hm_map hS),
          compProd_kernel_apply_eq ν hν π_base (tailProj a s h) hS, hagree s (by omega) h]
        refine lintegral_congr fun b => ?_
        congr 1
      simp_rw [hker]
      have hg : Measurable (fun h' : Hist K s => κ₂ h' (Prod.mk h' ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left hS
      rw [← lintegral_map hg (measurable_tailProj (K := K) (a := a) (s := s)), ih (by omega)]
    change (((law ν π (a + s) ⊗ₘ κ₁).map
      (fun p => Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2)).map
        (tailProj (K := K) a (s + 1))) =
      (law ν π_base s ⊗ₘ κ₂).map
        (fun p => Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2)
    rw [Measure.map_map (measurable_tailProj (K := K) (a := a) (s := s + 1))
      (measurable_snoc (K := K) (t := a + s))]
    have hcomp : (tailProj (K := K) a (s + 1) ∘
        fun p : Hist K (a + s) × (Fin K × ℝ) =>
          Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) =
        (fun p : Hist K s × (Fin K × ℝ) =>
          Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) ∘
          Prod.map (tailProj a s) id := by
      funext p
      exact tailProj_snoc p.1 p.2
    rw [hcomp, ← Measure.map_map (measurable_snoc (K := K) (t := s))
      ((measurable_tailProj (K := K) (a := a) (s := s)).prodMap measurable_id), hprod_map]

private noncomputable def armGap {K : ℕ} (ν : Fin K → Measure ℝ) (a : Fin K) : ℝ :=
  (⨆ b, mean ν b) - mean ν a

private lemma armGap_nonneg {K : ℕ} (hK : 1 ≤ K) (ν : Fin K → Measure ℝ) (a : Fin K) :
    0 ≤ armGap ν a := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact sub_nonneg.mpr (le_ciSup (Finite.bddAbove_range (mean ν)) a)

private lemma integrable_armGap_coord {K T : ℕ} (ν : Fin K → Measure ℝ)
    (μ : Measure (Hist K T)) [IsProbabilityMeasure μ] (j : Fin T) :
    Integrable (fun h : Hist K T => armGap ν (h j).1) μ := by
  let M : ℝ := ∑ b : Fin K, ‖armGap ν b‖
  refine (integrable_const M).mono' ?_ (ae_of_all _ fun h => ?_)
  · exact ((measurable_of_finite (armGap ν)).comp
      (measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable
  · exact Finset.single_le_sum (fun b _ => norm_nonneg (armGap ν b)) (Finset.mem_univ (h j).1)

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hfs, heq⟩ := ih fun j hj => hf j (mem_insert_of_mem hj)
    have hfi : Integrable (f i) μ := hf i (mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [sum_insert hi]
      exact hfi.add hfs
    · simp only [sum_insert hi]
      rw [integral_add hfi hfs, heq]

private lemma regret_eq_sum {K : ℕ} (ν : Fin K → Measure ℝ) (hν : Instance ν)
    (π : Policy K) (T : ℕ) :
    regret ν π T = ∑ j : Fin T, ∫ h : Hist K T, armGap ν (h j).1 ∂(law ν π T) := by
  have _ := isProb_law ν (fun a => (hν a).1) π T
  dsimp [regret, armGap]
  have hm : ∀ j ∈ (univ : Finset (Fin T)),
      Integrable (fun h : Hist K T => armGap ν (h j).1) (law ν π T) :=
    fun j _ => integrable_armGap_coord ν (law ν π T) j
  exact (integral_finset_sum_local univ _ hm).2

private lemma integral_armGap_prefix {K : ℕ} (ν : Fin K → Measure ℝ) (hν : Instance ν)
    (π : Policy K) (t d : ℕ) (j : Fin t) :
    ∫ h : Hist K (t + d), armGap ν (h ⟨j.1, by omega⟩).1 ∂(law ν π (t + d)) =
      ∫ h : Hist K t, armGap ν (h j).1 ∂(law ν π t) := by
  have _ : IsProbabilityMeasure (law ν π (t + d)) := isProb_law ν (fun a => (hν a).1) π (t + d)
  have hmap := law_map_prefixProj ν (fun a => (hν a).1) π t d
  have hm_f : Measurable (fun h : Hist K t => armGap ν (h j).1) :=
    (measurable_of_finite (armGap ν)).comp (measurable_fst.comp (measurable_pi_apply j))
  have hint : ∫ h : Hist K t, armGap ν (h j).1 ∂((law ν π (t + d)).map (prefixProj t d)) =
      ∫ h : Hist K (t + d), armGap ν ((prefixProj t d h j).1) ∂(law ν π (t + d)) :=
    integral_map measurable_prefixProj.aemeasurable hm_f.aestronglyMeasurable
  rw [← hmap, hint]
  rfl

private lemma regret_mono_horizon {K : ℕ} (hK : 1 ≤ K) (ν : Fin K → Measure ℝ) (hν : Instance ν)
    (π : Policy K) {T U : ℕ} (hTU : T ≤ U) :
    regret ν π T ≤ regret ν π U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hTU
  rw [regret_eq_sum ν hν π T, regret_eq_sum ν hν π (T + d), Fin.sum_univ_add]
  have hpref : ∑ j : Fin T, ∫ h : Hist K (T + d), armGap ν (h (Fin.castAdd d j)).1
      ∂(law ν π (T + d)) =
      ∑ j : Fin T, ∫ h : Hist K T, armGap ν (h j).1 ∂(law ν π T) := by
    refine sum_congr rfl fun j _ => ?_
    exact integral_armGap_prefix ν hν π T d j
  have htail : 0 ≤ ∑ j : Fin d, ∫ h : Hist K (T + d), armGap ν (h (Fin.natAdd T j)).1
      ∂(law ν π (T + d)) :=
    sum_nonneg fun j _ => integral_nonneg fun h => armGap_nonneg hK ν _
  linarith [hpref, htail]

private lemma sum_epoch_regret_eq {K : ℕ} (ν : Fin K → Measure ℝ) (hν : Instance ν)
    (π π_base : Policy K) (a m : ℕ)
    (hagree : ∀ u < m, ∀ h : Hist K (a + u),
      π.κ (a + u) h = π_base.κ u (tailProj a u h)) :
    ∑ j : Fin m, ∫ h : Hist K (a + m), armGap ν (h (Fin.natAdd a j)).1 ∂(law ν π (a + m)) =
      regret ν π_base m := by
  rw [regret_eq_sum ν hν π_base m]
  have hmap := law_map_tailProj ν (fun b => (hν b).1) π π_base a m hagree m (le_refl m)
  refine sum_congr rfl fun j _ => ?_
  have _ : IsProbabilityMeasure (law ν π (a + m)) := isProb_law ν (fun b => (hν b).1) π (a + m)
  have hm_f : Measurable (fun h : Hist K m => armGap ν (h j).1) :=
    (measurable_of_finite (armGap ν)).comp (measurable_fst.comp (measurable_pi_apply j))
  have hint : ∫ h : Hist K m, armGap ν (h j).1 ∂((law ν π (a + m)).map (tailProj a m)) =
      ∫ h : Hist K (a + m), armGap ν ((tailProj a m h j).1) ∂(law ν π (a + m)) :=
    integral_map measurable_tailProj.aemeasurable hm_f.aestronglyMeasurable
  rw [← hmap, hint]
  rfl

private def epStart (k : ℕ) : ℕ := 2 ^ k - 1

private lemma epStart_zero : epStart 0 = 0 := rfl

private lemma epStart_succ (k : ℕ) : epStart (k + 1) = epStart k + 2 ^ k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  dsimp [epStart]
  rw [pow_succ']
  omega

private def dropPrefix {K : ℕ} (a₀ : Fin K) (a t : ℕ) (h : Hist K t) : Hist K (t - a) :=
  fun i => if hlt : a + i.1 < t then h ⟨a + i.1, hlt⟩ else (a₀, 0)

private lemma measurable_dropPrefix {K : ℕ} (a₀ : Fin K) (a t : ℕ) :
    Measurable (dropPrefix a₀ a t) := by
  rw [measurable_pi_iff]
  intro i
  dsimp [dropPrefix]
  split_ifs with hlt
  · exact measurable_pi_apply (⟨a + i.1, hlt⟩ : Fin t)
  · exact measurable_const

private def doublePolicy {K : ℕ} (a₀ : Fin K) (π_ep : ℕ → Policy K) : Policy K where
  κ t :=
    let k := Nat.log 2 (t + 1)
    ((π_ep k).κ (t - epStart k)).comap (dropPrefix a₀ (epStart k) t)
      (measurable_dropPrefix a₀ (epStart k) t)
  markov t := by
    let k := Nat.log 2 (t + 1)
    have _ := (π_ep k).markov (t - epStart k)
    infer_instance

private lemma doublePolicy_kappa_eq {K : ℕ} (a₀ : Fin K) (π_ep : ℕ → Policy K) (t k : ℕ)
    (hk : Nat.log 2 (t + 1) = k) (h : Hist K t) :
    (doublePolicy a₀ π_ep).κ t h =
      ((π_ep k).κ (t - epStart k)) (dropPrefix a₀ (epStart k) t h) := by
  dsimp [doublePolicy]
  generalize Nat.log 2 (t + 1) = k' at hk ⊢
  subst hk
  rfl

private lemma doublePolicy_agree {K : ℕ} (a₀ : Fin K) (π_ep : ℕ → Policy K) (k u : ℕ)
    (hu : u < 2 ^ k) (h : Hist K (epStart k + u)) :
    (doublePolicy a₀ π_ep).κ (epStart k + u) h = (π_ep k).κ u (tailProj (epStart k) u h) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hlog : Nat.log 2 (epStart k + u + 1) = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, Nat.succ_ne_zero _⟩)]
    dsimp [epStart]
    rw [pow_succ']
    omega
  rw [doublePolicy_kappa_eq a₀ π_ep (epStart k + u) k hlog h]
  have H : ∀ (m : ℕ) (hm : m = u) (g : Hist K m)
      (hg : ∀ (i : Fin m) (j : Fin u), i.1 = j.1 → g i = tailProj (epStart k) u h j),
      (π_ep k).κ m g = (π_ep k).κ u (tailProj (epStart k) u h) := by
    rintro m rfl g hg
    congr 1
    funext j
    exact hg j j rfl
  refine H (epStart k + u - epStart k) (Nat.add_sub_cancel_left _ _) _ fun i j hij => ?_
  dsimp [dropPrefix, tailProj]
  have hlt : epStart k + i.1 < epStart k + u := by omega
  rw [dite_eq_left hlt]
  congr 1
  exact Fin.ext (by simp [hij])

private lemma regret_doublePolicy_epStart {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : Instance ν) (a₀ : Fin K) (π_ep : ℕ → Policy K) (m : ℕ) :
    regret ν (doublePolicy a₀ π_ep) (epStart m) =
      ∑ k ∈ range m, regret ν (π_ep k) (2 ^ k) := by
  induction m with
  | zero =>
    rw [epStart_zero, range_zero, sum_empty, regret_eq_sum ν hν]
    simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, epStart_succ m]
    rw [regret_eq_sum ν hν _ (epStart m + 2 ^ m), Fin.sum_univ_add]
    have hpref : ∑ j : Fin (epStart m),
        ∫ h : Hist K (epStart m + 2 ^ m),
          armGap ν (h (Fin.castAdd (2 ^ m) j)).1
            ∂(law ν (doublePolicy a₀ π_ep) (epStart m + 2 ^ m)) =
        regret ν (doublePolicy a₀ π_ep) (epStart m) := by
      rw [regret_eq_sum ν hν]
      refine sum_congr rfl fun j _ => integral_armGap_prefix ν hν _ (epStart m) (2 ^ m) j
    have hsuf := sum_epoch_regret_eq ν hν (doublePolicy a₀ π_ep) (π_ep m)
      (epStart m) (2 ^ m)
      fun u hu h => doublePolicy_agree a₀ π_ep m u hu h
    linarith [hpref, hsuf]

private lemma sqrt_two_pow (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma geo_sqrt2_bound (m : ℕ) :
    ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k ≤ (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ m) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (Real.sqrt 2 - 1) * (∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k) =
      (Real.sqrt 2) ^ (m + 1) - 1 := by
    rw [mul_sum]
    calc
      ∑ k ∈ range (m + 1), (Real.sqrt 2 - 1) * (Real.sqrt 2) ^ k
          = ∑ k ∈ range (m + 1), ((Real.sqrt 2) ^ (k + 1) - (Real.sqrt 2) ^ k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [pow_succ']
            ring
      _ = (Real.sqrt 2) ^ (m + 1) - (Real.sqrt 2) ^ 0 := sum_range_sub (fun k => (Real.sqrt 2) ^ k) (m + 1)
      _ = (Real.sqrt 2) ^ (m + 1) - 1 := by rw [pow_zero]
  have hle_rhs : (Real.sqrt 2) ^ (m + 1) - 1 ≤ Real.sqrt 2 * (Real.sqrt 2) ^ m := by
    rw [pow_succ']
    linarith
  have hsum_le : ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k ≤
      (Real.sqrt 2 + 1) * (Real.sqrt 2 * (Real.sqrt 2) ^ m) := by
    have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
      linarith [hs2_sq]
    have hm1 := mul_le_mul_of_nonneg_left (hmul.le.trans hle_rhs) (by positivity : 0 ≤ Real.sqrt 2 + 1)
    calc
      ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k
          = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) * ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k := by
            rw [hprod, one_mul]
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k) := by ring
      _ ≤ (Real.sqrt 2 + 1) * (Real.sqrt 2 * (Real.sqrt 2) ^ m) := hm1
  have halg : (Real.sqrt 2 + 1) * (Real.sqrt 2 * (Real.sqrt 2) ^ m) =
      (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ m) := by
    calc
      (Real.sqrt 2 + 1) * (Real.sqrt 2 * (Real.sqrt 2) ^ m)
          = (Real.sqrt 2 ^ 2 + Real.sqrt 2) * (Real.sqrt 2) ^ m := by ring
      _ = (2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ m) := by rw [hs2_sq, sqrt_two_pow m]
  linarith [hsum_le, halg]

theorem goal_solution : Goal := by
  intro K hK c hc hfix
  classical
  have a₀ : Fin K := ⟨0, hK⟩
  let π_ep : ℕ → Policy K := fun k =>
    Classical.choose (hfix (2 ^ k) (Nat.one_le_pow k 2 (by decide)))
  have hπ_ep : ∀ k ν, Instance ν → regret ν (π_ep k) (2 ^ k) ≤ c * Real.sqrt (K * (2 ^ k : ℕ)) :=
    fun k ν hν => Classical.choose_spec (hfix (2 ^ k) (Nat.one_le_pow k 2 (by decide))) ν hν
  refine ⟨doublePolicy a₀ π_ep, fun ν hν T hT => ?_⟩
  let m := Nat.log 2 T
  have hm_pow : 2 ^ m ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : T < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) T
  have hT_le : T ≤ epStart (m + 1) := by
    dsimp [epStart]
    omega
  have hmono := regret_mono_horizon hK ν hν (doublePolicy a₀ π_ep) hT_le
  rw [regret_doublePolicy_epStart ν hν a₀ π_ep (m + 1)] at hmono
  have hstep1 : ∑ k ∈ range (m + 1), regret ν (π_ep k) (2 ^ k) ≤
      ∑ k ∈ range (m + 1), c * Real.sqrt (K * (2 ^ k : ℕ)) :=
    sum_le_sum fun k _ => hπ_ep k ν hν
  have hstep2 : ∑ k ∈ range (m + 1), c * Real.sqrt (K * (2 ^ k : ℕ)) =
      c * Real.sqrt K * ∑ k ∈ range (m + 1), (Real.sqrt 2) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (Nat.cast_nonneg K), sqrt_two_pow k]
    ring
  have hgeo := mul_le_mul_of_nonneg_left (geo_sqrt2_bound m) (by positivity : 0 ≤ c * Real.sqrt K)
  have hm_sqrt : Real.sqrt ((2 : ℝ) ^ m) ≤ Real.sqrt T := by
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast hm_pow
  have hcomb : c * Real.sqrt K * ((2 + Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ m)) ≤
      (2 + Real.sqrt 2) * c * Real.sqrt (K * T) := by
    have hrhs : (2 + Real.sqrt 2) * c * Real.sqrt (K * T) =
        c * Real.sqrt K * ((2 + Real.sqrt 2) * Real.sqrt T) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg K)]
      ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_sqrt (by positivity))
      (by positivity)
  linarith [hmono, hstep1, hstep2, hgeo, hcomb]

end CS_H_OL_0057_Upper

theorem BR.solution : Boundless.Problems.OL.AnytimeConstant.Goal :=
  CS_H_OL_0057_Upper.goal_solution

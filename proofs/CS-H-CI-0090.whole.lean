import Boundless.Problems.Curated.CS_H_CI_0090
/- CS-H-CI-0090. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0090
open Finset
variable {I : Type} [Fintype I]

def above (c r : I → ℝ) (t : ℝ) := ∑ i, if t < r i then c i else 0
def tied (c r : I → ℝ) (t : ℝ) := ∑ i, if r i = t then c i else 0

variable {c r : I → ℝ} {B : ℝ}
theorem cutoff (hr : ∀ i, 0 ≤ r i)
    (hb : 0 ≤ B) (hu : B ≤ ∑ i, c i) :
    ∃ t : ℝ, 0 ≤ t ∧ above c r t ≤ B ∧ B ≤ above c r t + tied c r t := by
  let s := insert (0:ℝ) (univ.image r)
  have h0 : (0:ℝ) ∈ s := mem_insert_self _ _
  have h (i : I) : r i ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have hs : s.Nonempty := ⟨0,h0⟩
  let m := s.max' hs
  have hm : above c r m ≤ B := by
    have e (i : I) : ¬ m < r i := not_lt.mpr (le_max' s _ (h i))
    simpa [above,e] using hb
  let a := s.filter (fun t => above c r t ≤ B)
  have ha : a.Nonempty := ⟨m,mem_filter.mpr ⟨max'_mem s hs,hm⟩⟩
  let t := a.min' ha
  obtain ⟨ht,he⟩ := mem_filter.mp (show t ∈ a from min'_mem a ha)
  have ht0 : 0 ≤ t := by
    rcases mem_insert.mp ht with e|e
    · exact e.ge
    obtain ⟨i,_,hi⟩ := mem_image.mp e
    exact hi ▸ hr i
  refine ⟨t,ht0,he,?_⟩
  unfold above tied
  rw [← sum_add_distrib]
  rcases ht0.eq_or_lt with e|e
  · apply hu.trans
    apply sum_le_sum
    intro i _
    rcases (hr i).eq_or_lt with u|u
    · rw [← e,← u]; simp
    · simp [← e,u,ne_of_gt u]
  let d := s.filter (fun v => v < t)
  have hd : d.Nonempty := ⟨0,mem_filter.mpr ⟨h0,e⟩⟩
  let v := d.max' hd
  obtain ⟨hv,lt⟩ := mem_filter.mp (show v ∈ d from max'_mem d hd)
  have hvb : B < above c r v := by
    by_contra! hu'
    exact lt.not_ge (min'_le _ _ (show v ∈ a from mem_filter.mpr ⟨hv,hu'⟩))
  apply hvb.le.trans
  apply sum_le_sum
  intro i _
  rcases lt_trichotomy (r i) t with l|l|l
  · have u : r i ≤ v := le_max' d _ (mem_filter.mpr ⟨h i,l⟩)
    simp [not_lt.mpr u,l.ne,l.not_gt]
  · simp [l,lt]
  · simp [l,lt.trans l,l.ne']

theorem fill (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 ≤ r i)
    (hb : 0 ≤ B) (hu : B ≤ ∑ i, c i) :
    ∃ t u : ℝ, 0 ≤ t ∧ u ∈ Set.Icc (0:ℝ) 1 ∧
      feasible c B (allocation r t u) ∧ cost c (allocation r t u) = B := by
  obtain ⟨t,ht,ha,hb'⟩ := cutoff hr hb hu
  have ne : 0 ≤ tied c r t := sum_nonneg fun i _ => by split; exact (hc i).le; exact le_rfl
  have v : ∃ u ∈ Set.Icc (0:ℝ) 1, above c r t + u*tied c r t = B := by
    rcases ne.eq_or_lt with h|h
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    exact ⟨(B-above c r t)/tied c r t,
      ⟨div_nonneg (sub_nonneg.mpr ha) h.le,(div_le_one h).mpr (by linarith)⟩,
      by rw [div_mul_cancel₀ _ h.ne']; ring⟩
  obtain ⟨u,h,e⟩ := v
  have pay : cost c (allocation r t u) = B := by
    rw [← e]
    unfold above tied cost
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (r i) t with a|a|a
    · simp [allocation,a.ne,a.not_gt]
    · simp [allocation,a,mul_comm]
    · simp [allocation,a,a.ne']
  refine ⟨t,u,ht,h,⟨fun i => ?_,pay.le⟩,pay⟩
  unfold allocation
  split
  · exact ⟨zero_le_one,le_rfl⟩
  split
  · exact h
  exact ⟨le_rfl,zero_le_one⟩

theorem weak {d a : I → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : feasible c B a) :
    gain d a ≤ dual c d B t := by
  have v := mul_le_mul_of_nonneg_left ha.2 ht
  have k : gain d a - t*cost c a ≤ ∑ i, max 0 (d i-t*c i) := by
    unfold gain cost
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc,← sub_mul]
    rcases le_total (d i-t*c i) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (ha.1 i).1).trans (le_max_left _ _)
    exact (mul_le_of_le_one_right h (ha.1 i).2).trans (le_max_right _ _)
  unfold dual
  linarith

theorem strong {d : I → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 ≤ d i)
    (hb : 0 ≤ B) (hu : B ≤ ∑ i, c i) :
    let r := fun i => d i / c i
    ∃ t u : ℝ, 0 ≤ t ∧ u ∈ Set.Icc (0:ℝ) 1 ∧ feasible c B (allocation r t u) ∧
      cost c (allocation r t u) = B ∧ gain d (allocation r t u) = dual c d B t := by
  intro r
  obtain ⟨t,u,ht,h,hf,e⟩ := fill hc (fun i => div_nonneg (hd i) (hc i).le) hb hu
  refine ⟨t,u,ht,h,hf,e,?_⟩
  unfold dual
  rw [← e,← sub_eq_iff_eq_add']
  unfold gain cost
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← sub_mul]
  rcases lt_trichotomy (r i) t with a|a|a
  · have b := (div_lt_iff₀ (hc i)).mp a
    simp [allocation,a.ne,a.not_gt,max_eq_left (sub_nonpos.mpr b.le)]
  · have b := (div_eq_iff (hc i).ne').mp a
    simp [b]
  · have b := (lt_div_iff₀ (hc i)).mp a
    simp [allocation,a,max_eq_right (sub_nonneg.mpr b.le)]

variable {Z : Type}

variable {D : Audit I Z}
theorem decompose (D : Audit I Z) (z : I → Z) (a : I → ℝ) :
    expected D z a = baseline D - gain (savings D z) a := by
  unfold expected baseline gain savings
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem worst [Fintype Z] [Nonempty Z] (h : valid D) :
    ∃ z : I → Z, (∀ i v, span D i v ≤ span D i (z i)) ∧ (∀ i, 0 ≤ savings D z i) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∀ u : I → Z, expected D u a ≤ expected D z a := by
  have v (i : I) := exists_max_image univ (span D i) univ_nonempty
  choose z hz using v
  refine ⟨z,fun i v => (hz i).2 v (mem_univ _),fun i => ?_,?_⟩
  · unfold savings span base
    obtain ⟨l,_,r⟩ := h.2.2.1 i (z i)
    exact mul_nonneg (h.1 i) (by linarith)
  intro a ha u
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (h.1 i)
  linarith [mul_le_mul_of_nonneg_left ((hz i).2 (u i) (mem_univ _)) (ha i)]

def edge (D : Audit I Z) (z : I → Z) (s b : I → Bool) (i : I) :=
  if b i then (if s i then D.high i (z i) else D.priorH i)
  else (if s i then D.low i (z i) else D.priorL i)

theorem attain (h : valid D) (z : I → Z) (s b : I → Bool) :
    possible D z s (edge D z s b) := by
  choose l hl using h.2.2.2.1
  choose r hr using h.2.2.2.2
  refine ⟨fun i => if s i then z i else if b i then r i else l i,
    fun i e => by simp [e],?_⟩
  intro i
  have k (v : Z) := (h.2.2.1 i v).2.1
  cases a : s i <;> cases c : b i <;>
    simp [edge,a,c,← hl i,← hr i,k]

theorem sharp (h : valid D) (z : I → Z) (s : I → Bool) :
    (∃ l r, possible D z s l ∧ possible D z s r ∧
      effect D r - effect D l = realized D z s) ∧
    ∀ l r, possible D z s l → possible D z s r →
      effect D r - effect D l ≤ realized D z s := by
  constructor
  · refine ⟨_,_,attain h z s D.treated,attain h z s (fun i => !(D.treated i)),?_⟩
    unfold effect realized
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases a : s i <;> cases b : D.treated i <;> simp [edge,a,b,span,base] <;> ring
  have range (q : I → ℝ) (hq : possible D z s q) (i : I) :
      q i ∈ Set.Icc (if s i then D.low i (z i) else D.priorL i)
        (if s i then D.high i (z i) else D.priorH i) := by
    obtain ⟨u,hu,hb⟩ := hq
    split
    · rename_i e
      rw [← hu i e]
      exact hb i
    exact ⟨(h.2.2.1 i (u i)).1.trans (hb i).1,(hb i).2.trans (h.2.2.1 i (u i)).2.2⟩
  intro l r hl hr
  unfold effect realized
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (h.1 i)
  obtain ⟨a,b⟩ := range l hl i
  obtain ⟨c,d⟩ := range r hr i
  cases e : s i <;> cases f : D.treated i <;>
    simp only [e,f,Bool.false_eq_true,ite_false,ite_true,base,span] at * <;> linarith

theorem average {K : Type} [Fintype K] (p : K → ℝ) (sp : ∑ k, p k = 1)
    (s : K → I → Bool) (z : I → Z) :
    ∑ k, p k*realized D z (s k) = expected D z (marginal p s) := by
  unfold realized expected
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e (k : K) : p k*(D.weight i*(if s k i then span D i (z i) else base D i)) =
      p k*(D.weight i*base D i) - p k*(if s k i then 1 else 0 : ℝ)*savings D z i := by
    cases s k i <;> simp [savings]; ring
  simp only [e,sum_sub_distrib,← sum_mul,sp,marginal]
  unfold savings
  ring

omit [Fintype I] in
theorem implement (r : I → ℝ) (t u : ℝ) :
    marginal (coin u) (masks r t) = allocation r t u := by
  funext i
  rcases lt_trichotomy (r i) t with a|a|a
  · simp [marginal,coin,masks,allocation,a.ne,a.not_gt]
  · simp [marginal,coin,masks,allocation,a]
  · simp [marginal,coin,masks,allocation,a]

theorem pilot {d f a b : I → ℝ} (ha : feasible c B a) (hb : feasible c B b)
    (h : gain f a ≤ gain f b) :
    gain d a - gain d b ≤ ∑ i, |d i-f i| := by
  have e : gain d a - gain d b - (gain f a - gain f b) ≤ ∑ i, |d i-f i| := by
    unfold gain
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have v : |a i-b i| ≤ 1 := abs_le.mpr
      ⟨by linarith [(ha.1 i).1,(hb.1 i).2],by linarith [(ha.1 i).2,(hb.1 i).1]⟩
    have k := le_abs_self ((d i-f i)*(a i-b i))
    rw [abs_mul] at k
    linarith [mul_le_of_le_one_right (abs_nonneg (d i-f i)) v]
  linarith


end Boundless.Curated.CS_H_CI_0090
open Boundless.Curated.CS_H_CI_0090 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0090.OpenProblem := by
  intro J L _ _ _ D c B h hc hb hu
  refine ⟨sharp h,?_,?_⟩
  · intro K _ p s _ sp z
    exact average p sp s z
  obtain ⟨z,hz,hd,hw⟩ := worst h
  refine ⟨z,hz,?_⟩
  intro d r
  obtain ⟨t,u,ht,hf,ha,ec,eg⟩ := strong hc hd hb hu
  refine ⟨t,u,ht,hf,?_⟩
  intro a V
  have eq : expected D z a = V := by
    rw [decompose]
    exact congrArg (fun x => baseline D - x) eg
  refine ⟨ha,ec,?_,by simp [coin],implement r t u,eq,?_,?_,?_⟩
  · intro k
    cases k
    · exact sub_nonneg.mpr hf.2
    exact hf.1
  · intro v
    exact (hw a (fun i => (ha.1 i).1) v).trans eq.le
  · intro b hfe
    rw [decompose]
    exact sub_le_sub_left (weak (d:=d) ht hfe) _
  intro f b hfe opt v
  apply (hw b (fun i => (hfe.1 i).1) v).trans
  rw [← eq,decompose,decompose]
  have e := pilot (d:=savings D z) ha hfe (opt a ha)
  change gain (savings D z) a - gain (savings D z) b ≤ _ at e
  unfold d
  linarith

#print axioms BR.solution

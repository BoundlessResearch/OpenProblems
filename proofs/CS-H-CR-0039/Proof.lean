import Boundless.Problems.CR40.GeometryExtensions
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.List.Chain
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Integral.Pi

-- === GaussianSort.lean ===
open Set MeasureTheory
open scoped BigOperators
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

/-- One-dimensional robust-safe interval, not the classifier region itself. -/
structure SafeBlock where
  lo : ℝ
  hi : ℝ
  label : Fin 3

def blockScore (g:Fin 3→ℝ→ℝ) (b:SafeBlock):ℝ :=
  ∫ x in b.lo..b.hi,g b.label x

def blockListScore (g:Fin 3→ℝ→ℝ) (B:List SafeBlock):ℝ :=
  (B.map (blockScore g)).sum

def validBlocks (r:ℝ) (B:List SafeBlock):Prop :=
  (∀ b∈B,b.lo≤b.hi) ∧ B.Pairwise (fun a b=>a.hi+2*r≤b.lo)

/-- For ordered labels, the ratio of the higher-label density to the
lower-label density is increasing in the scalar observation. Only the
resulting single-crossing implication is required. -/
def SingleCrossing (g:Fin 3→ℝ→ℝ):Prop :=
  ∀ i j:Fin 3,j ≤ i → ∀ s t:ℝ, s ≤ t → g j s ≤ g i s → g j t ≤ g i t

def mergeBlocks (a b:SafeBlock) (i:Fin 3):SafeBlock := ⟨a.lo,b.hi,i⟩

theorem merged_block_score (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x)
    (hInt:∀ i a b,IntervalIntegrable (g i) volume a b)
    (hCross:SingleCrossing g) (r:ℝ) (hr:0≤r) (a b:SafeBlock)
    (ha:a.lo≤a.hi) (hb:b.lo≤b.hi) (hab:a.hi+2*r≤b.lo)
    (hinv:b.label≤a.label) :
    ∃ i:Fin 3,blockScore g a+blockScore g b≤blockScore g (mergeBlocks a b i) := by
  have hmid:a.hi≤b.lo:=by linarith
  have merge_bound (i:Fin 3) : (∫ x in a.lo..a.hi,g i x)+(∫ x in b.lo..b.hi,g i x) ≤
      blockScore g (mergeBlocks a b i) := by
    have H1:=intervalIntegral.integral_add_adjacent_intervals (hInt i a.lo a.hi) (hInt i a.hi b.lo)
    have H2:=intervalIntegral.integral_add_adjacent_intervals (hInt i a.lo b.lo) (hInt i b.lo b.hi)
    have H0:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) hmid (hg i)
    change _≤∫ x in a.lo..b.hi,g i x
    linarith
  by_cases h:g b.label a.hi≤g a.label a.hi
  · refine ⟨a.label,?_⟩
    have H:=intervalIntegral.integral_mono_on hb (hInt b.label _ _) (hInt a.label _ _)
      (fun t ht=>hCross a.label b.label hinv a.hi t (hmid.trans ht.1) h)
    exact (add_le_add le_rfl H).trans (merge_bound a.label)
  · refine ⟨b.label,?_⟩
    have H:=intervalIntegral.integral_mono_on ha (hInt a.label _ _) (hInt b.label _ _)
      (fun t ht=>by
        by_contra! hp
        exact h (hCross a.label b.label hinv t a.hi ht.2 hp.le))
    exact (add_le_add H le_rfl).trans (merge_bound b.label)

theorem merge_valid_blocks (r:ℝ) (hr:0≤r) (pre post:List SafeBlock)
    (a b:SafeBlock) (i:Fin 3)
    (H:validBlocks r (pre++a::b::post)):
    validBlocks r (pre++mergeBlocks a b i::post) := by
  have ha := H.1 a (by simp)
  have hb := H.1 b (by simp)
  have ha_b : a.hi+2*r≤b.lo:=by
    have G:=List.pairwise_append.mp H.2
    exact (List.pairwise_cons.mp G.2.1).1 b (by simp)
  refine ⟨?_,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hx|rfl|hx
    · exact H.1 x (by simp [hx])
    · change a.lo≤b.hi
      linarith
    · exact H.1 x (by simp [hx])
  · have G:=List.pairwise_append.mp H.2
    have Htail:=List.pairwise_cons.mp G.2.1
    have Htail2:=List.pairwise_cons.mp Htail.2
    apply List.pairwise_append.mpr
    refine ⟨G.1,List.pairwise_cons.mpr ⟨?_,Htail2.2⟩,?_⟩
    · intro x hx
      exact Htail2.1 x hx
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact G.2.2 x hx a (by simp)
      · exact G.2.2 x hx y (by simp [hy])

theorem merge_score_list (g:Fin 3→ℝ→ℝ) (pre post:List SafeBlock) (a b:SafeBlock) (i:Fin 3)
    (h:blockScore g a+blockScore g b≤blockScore g (mergeBlocks a b i)):
    blockListScore g (pre++a::b::post)≤blockListScore g (pre++mergeBlocks a b i::post) := by
  simp only [blockListScore,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  linarith

/-- Any finite separated interval family can be replaced by a separated
family with strictly increasing class labels and no smaller success mass.
The proof eliminates an adjacent inversion (or equal-label pair), merging
the pair into one interval, and uses length induction. -/
theorem sort_safe_blocks (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x)
    (hInt:∀ i a b,IntervalIntegrable (g i) volume a b)
    (hc:SingleCrossing g) (r:ℝ) (hr:0≤r) (B:List SafeBlock) (hB:validBlocks r B):
    ∃ D:List SafeBlock,validBlocks r D ∧ D.Pairwise (fun a b=>a.label<b.label) ∧
      blockListScore g B≤blockListScore g D ∧ D.length≤B.length := by
  classical
  induction hLen:B.length using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hSorted:B.Pairwise (fun a b=>a.label<b.label)
    · exact ⟨B,hB,hSorted,le_rfl,hLen.le⟩
    · let R:SafeBlock→SafeBlock→Prop:=fun a b=>a.label<b.label
      haveI:IsTrans SafeBlock R:=⟨fun a b c h1 h2=>lt_trans h1 h2⟩
      have hChain:¬B.IsChain R:=by
        intro h
        exact hSorted (List.isChain_iff_pairwise.mp h)
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hChain
      push_neg at hChain
      obtain ⟨a,b,pre,post,hEq,hInv⟩:=hChain
      have hi:b.label≤a.label:=le_of_not_gt hInv
      subst B
      have ha:=hB.1 a (by simp)
      have hb:=hB.1 b (by simp)
      have hab:a.hi+2*r≤b.lo:=by
        have hh:=List.pairwise_append.mp hB.2
        exact (List.pairwise_cons.mp hh.2.1).1 b (by simp)
      obtain ⟨i,him⟩:=merged_block_score g hg hInt hc r hr a b ha hb hab hi
      let B':=pre++mergeBlocks a b i::post
      have hvalid:validBlocks r B':=merge_valid_blocks r hr pre post a b i hB
      have hlen:B'.length<n:=by
        simp [B',List.length_append] at hLen ⊢
        omega
      obtain ⟨D,hD,hDs,hScore,hL⟩:=ih B'.length hlen B' hvalid rfl
      refine ⟨D,hD,hDs,(merge_score_list g pre post a b i him).trans hScore,?_⟩
      exact hL.trans hlen.le


/-- Actual Gaussian one-dimensional weighted densities; normalization
cancels in all pairwise likelihood comparisons. -/
def g1 (left right:ℝ) (prior:Fin 3→ℝ) (i:Fin 3) (x:ℝ):ℝ :=
  let m:=if i.val=0 then left else if i.val=1 then 0 else right
  prior i * Real.exp (-(x-m)^2/2) / Real.sqrt (2*Real.pi)

def means1 (left right:ℝ) (i:Fin 3):ℝ :=
  if i.val=0 then left else if i.val=1 then 0 else right

theorem means_monotone (left right:ℝ) (hl:left≤0) (hr:0≤right) :
    Monotone (means1 left right) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [means1] <;> try linarith <;> omega

theorem gaussian_single_crossing (left right:ℝ) (hl:left≤0) (hr:0≤right)
    (prior:Fin 3→ℝ) (hp:∀ i,0<prior i):SingleCrossing (g1 left right prior) := by
  intro i j hij s t hst hh
  let m:=means1 left right i
  let n:=means1 left right j
  let Z:=Real.sqrt (2*Real.pi)
  have hZ:0<Z:=Real.sqrt_pos.mpr (by positivity)
  have hm:n≤m:=means_monotone left right hl hr hij
  change prior j*Real.exp (-(s-n)^2/2)/Z≤prior i*Real.exp (-(s-m)^2/2)/Z at hh
  change prior j*Real.exp (-(t-n)^2/2)/Z≤prior i*Real.exp (-(t-m)^2/2)/Z
  apply (div_le_div_iff_of_pos_right hZ).mpr
  have hS:prior j*Real.exp (-(s-n)^2/2)≤prior i*Real.exp (-(s-m)^2/2):=
    (div_le_div_iff_of_pos_right hZ).mp hh
  have H1:-(t-n)^2/2+(s-n)^2/2≤-(t-m)^2/2+(s-m)^2/2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hm)]
  have H:=mul_le_mul hS (Real.exp_le_exp.mpr H1) (Real.exp_pos _).le (mul_nonneg (hp i).le (Real.exp_pos _).le)
  calc
    _ = (prior j*Real.exp (-(s-n)^2/2))*Real.exp (-(t-n)^2/2+(s-n)^2/2) := by
      rw [mul_assoc,←Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ _ := H
    _ = _ := by
      rw [mul_assoc,←Real.exp_add]
      congr 1
      congr 1
      ring

theorem gaussian_safe_blocks_ordered (left right:ℝ) (hl:left≤0) (hr:0≤right)
    (prior:Fin 3→ℝ) (hp:∀ i,0<prior i) (r:ℝ) (hr0:0≤r)
    (B:List SafeBlock) (hB:validBlocks r B):
    ∃ D:List SafeBlock,validBlocks r D ∧ D.Pairwise (fun a b=>a.label<b.label) ∧
      blockListScore (g1 left right prior) B≤blockListScore (g1 left right prior) D ∧ D.length≤B.length := by
  apply sort_safe_blocks (g1 left right prior)
  · intro i x
    unfold g1
    positivity [hp i]
  · intro i a b
    exact (show Continuous (g1 left right prior i) by unfold g1; fun_prop).intervalIntegrable _ _
  · exact gaussian_single_crossing left right hl hr prior hp
  · exact hr0
  · exact hB

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianCover.lean ===
open Set MeasureTheory
open scoped BigOperators
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

def compactSeparated (r:ℝ) (K:Fin 3→Set ℝ):Prop :=
  ∀ i j:Fin 3, i≠j → ∀ x∈K i,∀ y∈K j,2*r < |x-y|

def covers (K:Fin 3→Set ℝ) (B:List SafeBlock):Prop :=
  ∀ i,∀ x∈K i,∃ b∈B,b.label=i∧x∈Icc b.lo b.hi

/-- Finitely many safe blocks cover three compact sets on a bounded line.
The next block starts at least two threat radii farther to the right.
This avoids any assumption about the number of components of a classifier. -/
theorem cover_compact_aux (r:ℝ) (hr:0<r) (N:ℕ) (L U:ℝ) (K:Fin 3→Set ℝ)
    (hwidth:U-L≤2*r*(N:ℝ))
    (hK:∀ i,IsCompact (K i)) (hbound:∀ i,K i⊆Icc L U) (hsep:compactSeparated r K) :
    ∃ B:List SafeBlock, validBlocks r B ∧ (∀ b∈B,L≤b.lo∧b.hi≤U) ∧ covers K B := by
  classical
  induction N using Nat.strong_induction_on generalizing L U K with
  | ind N ih =>
    let A:Set ℝ:=⋃ i,K i
    have hA : IsCompact A:=isCompact_iUnion hK
    have hAb:A⊆Icc L U:=by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact hbound i hi
    by_cases hA0:A=∅
    · refine ⟨[],⟨by simp,by simp⟩,by simp,?_⟩
      intro i x hx
      have H:x∈A:=mem_iUnion.mpr ⟨i,hx⟩
      simp [hA0] at H
    have hAn:A.Nonempty:=Set.nonempty_iff_ne_empty.mpr hA0
    obtain ⟨m,hm⟩:=hA.exists_isLeast hAn
    obtain ⟨i,hi⟩:=mem_iUnion.mp hm.1
    let O:Set ℝ:=⋃ j:Fin 3,if j=i then ∅ else K j
    have hO:IsCompact O:=isCompact_iUnion (fun j=>by split <;> simp [hK j])
    have hOsub:O⊆A:=by
      intro x hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      by_cases hj':j=i
      · simp [hj'] at hj
      · exact mem_iUnion.mpr ⟨j,by simpa [hj'] using hj⟩
    by_cases hO0:O=∅
    · obtain ⟨M,hM⟩:=hA.exists_isGreatest hAn
      let b:SafeBlock:=⟨m,M,i⟩
      refine ⟨[b],⟨?_,by simp⟩,?_,?_⟩
      · intro x hx
        have he:x=b:=by simpa using hx
        subst x
        exact hm.2 hM.1
      · intro x hx
        have he:x=b:=by simpa using hx
        subst x
        exact ⟨(hAb hm.1).1,(hAb hM.1).2⟩
      · intro j x hx
        have hj:j=i:=by
          by_contra hne
          have hh:x∈O:=mem_iUnion.mpr ⟨j,by simpa [hne] using hx⟩
          simp [hO0] at hh
        have hxA:x∈A:=mem_iUnion.mpr ⟨j,hx⟩
        exact ⟨b,by simp,hj.symm,⟨hm.2 hxA,hM.2 hxA⟩⟩
    have hOn:O.Nonempty:=Set.nonempty_iff_ne_empty.mpr hO0
    obtain ⟨b,hb⟩:=hO.exists_isLeast hOn
    obtain ⟨j,hj0⟩:=mem_iUnion.mp hb.1
    have hji:j≠i:=by intro he; simp [he] at hj0
    have hj:b∈K j:=by simpa [hji] using hj0
    have hmb:m≤b:=hm.2 (hOsub hb.1)
    have hdiff:=hsep i j (Ne.symm hji) m hi b hj
    rw [abs_of_nonpos (sub_nonpos.mpr hmb)] at hdiff
    have hmb':m+2*r<b:=by linarith
    have hL: L≤m:=(hAb hm.1).1
    have hU:b≤U:=(hAb (hOsub hb.1)).2
    have hN:0<N:=by
      by_contra! h
      have hn:N=0:=by omega
      rw [hn,Nat.cast_zero,mul_zero] at hwidth
      linarith
    let T:=K i ∩ Iic (b-2*r)
    have hT:IsCompact T:=(hK i).inter_right isClosed_Iic
    have hmT:m∈T:=⟨hi,by change m≤b-2*r; linarith⟩
    obtain ⟨a,ha⟩:=hT.exists_isGreatest ⟨m,hmT⟩
    let w:SafeBlock:=⟨m,a,i⟩
    let K':Fin 3→Set ℝ:=fun j=>K j∩Ici b
    have hK'(j:Fin 3):IsCompact (K' j):=(hK j).inter_right isClosed_Ici
    have hbound'(j:Fin 3):K' j⊆Icc b U:=fun x hx=>⟨hx.2,(hbound j hx.1).2⟩
    have hsep':compactSeparated r K':=fun i j hij x hx y hy=>hsep i j hij x hx.1 y hy.1
    have hwidth':U-b≤2*r*((N-1:ℕ):ℝ):=by
      rw [Nat.cast_sub (by omega : 1≤N)]
      push_cast
      nlinarith
    obtain ⟨B,hB,hBb,hBc⟩:=ih (N-1) (by omega) b U K' hwidth' hK' hbound' hsep'
    refine ⟨w::B,⟨?_,List.pairwise_cons.mpr ⟨?_,hB.2⟩⟩,?_ ,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ha.2 hmT
      · exact hB.1 d hd
    · intro d hd
      change a+2*r≤d.lo
      have H:a≤b-2*r:=ha.1.2
      linarith [(hBb d hd).1]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ⟨hL,(hbound i ha.1.1).2⟩
      · have H:=hBb d hd
        exact ⟨by linarith [H.1],H.2⟩
    · intro k x hx
      have hxA:x∈A:=mem_iUnion.mpr ⟨k,hx⟩
      by_cases hk:b≤x
      · obtain ⟨d,hd,hdk,hdx⟩:=hBc k x ⟨hx,hk⟩
        exact ⟨d,List.mem_cons_of_mem _ hd,hdk,hdx⟩
      · have hki:k=i:=by
          by_contra hne
          have hxO:x∈O:=mem_iUnion.mpr ⟨k,by simpa [hne] using hx⟩
          exact hk (hb.2 hxO)
        subst k
        have hh:=hsep i j (Ne.symm hji) x hx b hj
        rw [abs_of_nonpos (by linarith : x-b≤0)] at hh
        have hxT:x∈T:=⟨hx,by change x≤b-2*r; linarith⟩
        exact ⟨w,by simp,rfl,⟨hm.2 hxA,ha.2 hxT⟩⟩

theorem cover_compact_separated (r:ℝ) (hr:0<r) (K:Fin 3→Set ℝ) (hK:∀ i,IsCompact (K i))
    (hsep:compactSeparated r K) : ∃ B:List SafeBlock,validBlocks r B ∧ covers K B := by
  let A:Set ℝ:=⋃ i,K i
  have hA:IsCompact A:=isCompact_iUnion hK
  obtain ⟨M,hM⟩:=hA.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun x:ℝ=>x) A)
  let U:=max 0 M
  have hbound(i:Fin 3):K i⊆Icc (-U) U:=by
    intro x hx
    have H:x∈A:=mem_iUnion.mpr ⟨i,hx⟩
    have H2:|x|≤U:=(hM x H).trans (le_max_right 0 M)
    exact abs_le.mp H2
  obtain ⟨N,hN⟩:=exists_nat_gt ((U-(-U))/(2*r))
  have hw:U-(-U)≤2*r*(N:ℝ):=by
    have H:=(div_lt_iff₀ (by positivity : 0<2*r)).mp hN
    linarith
  obtain ⟨B,hB,_,hBc⟩:=cover_compact_aux r hr N (-U) U K hw hK hbound hsep
  exact ⟨B,hB,hBc⟩

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianScores.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

theorem g1_nonneg (l r:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3) (x:ℝ):
    0≤g1 l r prior i x := by unfold g1; positivity [hp i]

theorem g1_cont (l r:ℝ) (prior:Fin 3→ℝ) (i:Fin 3):
    Continuous (g1 l r prior i) := by unfold g1; fun_prop

theorem g1_integrable (l r:ℝ) (prior:Fin 3→ℝ) (i:Fin 3):
    Integrable (g1 l r prior i) volume := by
  let m:=means1 l r i
  have H:=integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)
  have h:=H.comp_sub_right m
  have h':Integrable (fun x:ℝ=>prior i*Real.exp (-(1/2)*(x-m)^2)/Real.sqrt (2*Real.pi)) volume :=
    (h.const_mul (prior i)).div_const _
  convert h' using 1
  funext x
  unfold g1
  change _*_/_=prior i*Real.exp (-(1/2)*(x-m)^2)/_
  congr 2
  congr 1
  dsimp [m,means1]
  ring

theorem blockScore_eq_set (g:Fin 3→ℝ→ℝ) (b:SafeBlock) (h:b.lo≤b.hi):
    blockScore g b=∫ x in Icc b.lo b.hi,g b.label x := by
  rw [blockScore,intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]

/-- Covering a set by positively weighted labelled intervals bounds its
integral by the sum of the interval integrals, even if intervals overlap. -/
theorem integral_cover_score (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x)
    (hInt:∀ i,Integrable (g i) volume) (K:Fin 3→Set ℝ) (B:List SafeBlock)
    (hKm:∀ i,MeasurableSet (K i)) (hB:∀ b∈B,b.lo≤b.hi) (hcover:covers K B):
    (∑ i,∫ x in K i,g i x)≤blockListScore g B := by
  classical
  let f : Fin 3→SafeBlock→ℝ→ℝ := fun i b=>if b.label=i then (Icc b.lo b.hi).indicator (g i) else 0
  have hfInt (i:Fin 3) (b:SafeBlock):Integrable (f i b) volume:=by
    unfold f
    split
    · exact (hInt i).indicator measurableSet_Icc
    · exact integrable_zero _ _ _
  have hfpos (i:Fin 3) (b:SafeBlock) (x:ℝ):0≤f i b x:=by
    unfold f
    split
    · exact indicator_nonneg (fun t _=>hg i t) x
    · exact le_rfl
  have hIntB (i:Fin 3) (D:List SafeBlock):Integrable (fun x=>(D.map (fun b=>f i b x)).sum) volume:=by
    induction D with
    | nil => simpa using (integrable_zero ℝ ℝ volume)
    | cons b D ih =>
      change Integrable ((f i b)+(fun x=>(D.map (fun b=>f i b x)).sum)) volume
      exact (hfInt i b).add ih
  have hNonneg (i:Fin 3) (D:List SafeBlock) (x:ℝ):0≤(D.map (fun b=>f i b x)).sum :=by
    induction D with
    | nil => simp
    | cons b D ih => simpa using add_nonneg (hfpos i b x) ih
  have hSingle (i:Fin 3) (D:List SafeBlock) (b:SafeBlock) (hb:b∈D) (x:ℝ):
      f i b x≤(D.map (fun b=>f i b x)).sum := by
    induction D with
    | nil => simp at hb
    | cons c D ih =>
      rcases List.mem_cons.mp hb with rfl|hb
      · simp only [List.map_cons,List.sum_cons]
        linarith [hNonneg i D x]
      · have H:=ih hb
        simp only [List.map_cons,List.sum_cons]
        linarith [hfpos i c x]
  have he (i:Fin 3) (D:List SafeBlock):
      (∫ x,(D.map (fun b=>f i b x)).sum)=
        (D.map (fun b=>∫ x,f i b x)).sum := by
    induction D with
    | nil => simp
    | cons b D ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [integral_add (hfInt i b) (hIntB i D),ih]
  have hdom (i:Fin 3) (x:ℝ):(K i).indicator (g i) x≤(B.map (fun b=>f i b x)).sum:=by
    by_cases hx:x∈K i
    · obtain ⟨b,hb,hbi,hbx⟩:=hcover i x hx
      rw [indicator_of_mem hx]
      have H:=hSingle i B b hb x
      simpa [f,hbi,hbx] using H
    · rw [indicator_of_notMem hx]
      exact hNonneg i B x
  have hI(i:Fin 3): (∫ x in K i,g i x)≤(B.map (fun b=>∫ x,f i b x)).sum := by
    rw [←integral_indicator (hKm i),←he]
    exact integral_mono ((hInt i).indicator (hKm i)) (hIntB i B) (hdom i)
  have hfi(i:Fin 3)(b:SafeBlock)(hb:b∈B):(∫ x,f i b x)=
      if b.label=i then blockScore g b else 0:=by
    unfold f
    by_cases h:b.label=i
    · simp only [h,if_true,integral_indicator measurableSet_Icc]
      rw [blockScore_eq_set g b (hB b hb),h]
    · simp [h]
  have hCalc(D:List SafeBlock)(hd:∀ b∈D,b∈B):
      (∑ i:Fin 3,(D.map (fun b=>∫ x,f i b x)).sum)=blockListScore g D := by
    induction D with
    | nil => simp [blockListScore]
    | cons b D ih =>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,blockListScore]
      rw [show (∑ i:Fin 3,∫ x,f i b x)=blockScore g b by
        simp_rw [hfi _ b (hd b (by simp))]
        simp]
      have H:=ih (fun d h=>hd d (List.mem_cons_of_mem _ h))
      rw [H]
      rfl
  exact (Finset.sum_le_sum (fun i _=>hI i)).trans_eq (hCalc B (fun _ h=>h))

def closedSafeInterval (r a b:ℝ) (i:Fin 3):Set ℝ :=
  if i=0 then Iic (a-r) else if i=1 then Icc (a+r) (b-r) else Ici (b+r)

def thresholdScore (g:Fin 3→ℝ→ℝ) (r a b:ℝ):ℝ :=
  ∑ i:Fin 3,∫ x in closedSafeInterval r a b i,g i x

theorem safeInterval_meas (r a b:ℝ) (i:Fin 3):MeasurableSet (closedSafeInterval r a b i) := by
  fin_cases i <;> norm_num [closedSafeInterval] <;> exacts [measurableSet_Iic,measurableSet_Icc,measurableSet_Ici]

theorem ordered_gap {r:ℝ} {D:List SafeBlock}
    (hD:validBlocks r D) (hs:D.Pairwise (fun a b=>a.label<b.label)) {a b:SafeBlock}
    (ha:a∈D) (hb:b∈D) (hlab:a.label<b.label):
    a.hi+2*r≤b.lo := by
  obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb
  subst a; subst b
  have hij:i<j:=by
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · exact False.elim (lt_irrefl _ hlab)
    · exact False.elim (not_lt_of_ge hlab.le ((List.pairwise_iff_getElem.mp hs) j i hj hi h))
  exact (List.pairwise_iff_getElem.mp hD.2) i j hi hj hij

theorem ordered_unique {D:List SafeBlock}
    (hs:D.Pairwise (fun a b=>a.label<b.label)) {a b:SafeBlock}
    (ha:a∈D) (hb:b∈D) (hlab:a.label=b.label):a=b := by
  obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb
  subst a; subst b
  rcases lt_trichotomy i j with h|rfl|h
  · exact False.elim (ne_of_lt ((List.pairwise_iff_getElem.mp hs) i j hi hj h) hlab)
  · rfl
  · exact False.elim (ne_of_lt ((List.pairwise_iff_getElem.mp hs) j i hj hi h) hlab.symm)

theorem ordered_blocks_threshold {r:ℝ} (hr:0≤r) (D:List SafeBlock)
    (hD:validBlocks r D) (hs:D.Pairwise (fun a b=>a.label<b.label)):
    ∃ a b:ℝ,a≤b ∧ ∀ d∈D,Icc d.lo d.hi⊆closedSafeInterval r a b d.label := by
  classical
  by_cases h1:∃ d∈D,d.label=1
  · obtain ⟨c,hc,hc1⟩:=h1
    refine ⟨c.lo-r,c.hi+r,by linarith [hD.1 c hc],?_⟩
    intro d hd x hx
    rcases Fin.eq_zero_or_eq_succ d.label with h0|⟨k,hk⟩
    · have H:=ordered_gap hD hs hd hc (by rw [h0,hc1]; decide)
      rw [closedSafeInterval,h0,if_pos rfl]
      change x≤c.lo-r-r
      linarith [hx.2]
    · fin_cases k
      · have hd1:d.label=1:=by simpa using hk
        have he:=ordered_unique hs hd hc (hd1.trans hc1.symm)
        subst d
        simp [closedSafeInterval,hc1]
        exact hx
      · have hd2:d.label=2:=by simpa using hk
        have H:=ordered_gap hD hs hc hd (by rw [hc1,hd2]; decide)
        rw [closedSafeInterval,hd2]
        norm_num
        change c.hi+r+r≤x
        linarith [hx.1]
  · by_cases h0:∃ d∈D,d.label=0
    · obtain ⟨c,hc,hc0⟩:=h0
      refine ⟨c.hi+r,c.hi+r,le_rfl,?_⟩
      intro d hd x hx
      by_cases hd0:d.label=0
      · have he:=ordered_unique hs hd hc (hd0.trans hc0.symm)
        subst d
        simp [closedSafeInterval,hc0,hx.2]
      · have hd1:d.label≠1:=fun he=>h1 ⟨d,hd,he⟩
        have hd2:d.label=2:=by
          apply Fin.ext
          have h0:d.label.val≠0:=fun h=>hd0 (Fin.ext h)
          have h1:d.label.val≠1:=fun h=>hd1 (Fin.ext h)
          have h2:=d.label.isLt
          omega
        have H:=ordered_gap hD hs hc hd (by rw [hc0,hd2]; decide)
        rw [closedSafeInterval,hd2]
        norm_num
        change c.hi+r+r≤x
        linarith [hx.1]
    · by_cases h2:∃ d∈D,d.label=2
      · obtain ⟨c,hc,hc2⟩:=h2
        refine ⟨c.lo-r,c.lo-r,le_rfl,?_⟩
        intro d hd x hx
        have hd0:d.label≠0:=fun he=>h0 ⟨d,hd,he⟩
        have hd1:d.label≠1:=fun he=>h1 ⟨d,hd,he⟩
        have hd2:d.label=2:=by
          apply Fin.ext
          have h0:d.label.val≠0:=fun h=>hd0 (Fin.ext h)
          have h1:d.label.val≠1:=fun h=>hd1 (Fin.ext h)
          have h2:=d.label.isLt
          omega
        have he:=ordered_unique hs hd hc (hd2.trans hc2.symm)
        subst d
        simp [closedSafeInterval,hc2,hx.1]
      · refine ⟨0,0,le_rfl,?_⟩
        intro d hd
        exfalso
        have hd0:d.label≠0:=fun he=>h0 ⟨d,hd,he⟩
        have hd1:d.label≠1:=fun he=>h1 ⟨d,hd,he⟩
        have hd2:d.label≠2:=fun he=>h2 ⟨d,hd,he⟩
        have h0v:d.label.val≠0:=fun h=>hd0 (Fin.ext h)
        have h1v:d.label.val≠1:=fun h=>hd1 (Fin.ext h)
        have h2v:d.label.val≠2:=fun h=>hd2 (Fin.ext h)
        omega

theorem blockListScore_le_threshold (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x)
    (hInt:∀ i,Integrable (g i) volume) (r:ℝ) (hr:0≤r) (D:List SafeBlock)
    (hD:validBlocks r D) (hs:D.Pairwise (fun a b=>a.label<b.label)):
    ∃ a b:ℝ,a≤b∧blockListScore g D≤thresholdScore g r a b := by
  obtain ⟨a,b,hab,hcover⟩:=ordered_blocks_threshold hr D hD hs
  refine ⟨a,b,hab,?_⟩
  let W:Fin 3→ℝ:=fun i=>∫ x in closedSafeInterval r a b i,g i x
  have hW(i:Fin 3):0≤W i:=integral_nonneg (fun x=>hg i x)
  have hscore(d:SafeBlock)(hd:d∈D):blockScore g d≤W d.label:=by
    rw [blockScore_eq_set _ _ (hD.1 d hd)]
    exact setIntegral_mono_set (hInt _).integrableOn
      (Filter.Eventually.of_forall (hg _)) (Filter.Eventually.of_forall (hcover d hd))
  have hmono:(D.map (blockScore g)).sum≤(D.map (fun d=>W d.label)).sum := List.sum_le_sum hscore
  have hnodup:(D.map SafeBlock.label).Nodup:=by
    have H:(D.map SafeBlock.label).Pairwise (·<·):=(hs.map _) (fun _ _ h=>h)
    exact H.imp (fun hab=>ne_of_lt hab)
  have hsum:(D.map (fun d=>W d.label)).sum≤∑ i,W i:=by
    change (D.map (W ∘ SafeBlock.label)).sum≤_
    rw [←List.map_map]
    rw [←List.sum_toFinset W hnodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hW i)
  exact hmono.trans hsum

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianThreshold.lean ===
open Set MeasureTheory
open scoped BigOperators
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

def Fmass (g:Fin 3→ℝ→ℝ) (i:Fin 3) (t:ℝ):ℝ := ∫ x in Iic t,g i x
def Mmass (g:Fin 3→ℝ→ℝ) (i:Fin 3):ℝ := ∫ x,g i x

theorem Fmass_mono (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x) (hInt:∀ i,Integrable (g i) volume)
    (i:Fin 3):Monotone (Fmass g i) := by
  intro s t h
  exact setIntegral_mono_set (hInt i).integrableOn (Filter.Eventually.of_forall (hg i))
    (Filter.Eventually.of_forall (Iic_subset_Iic.mpr h))

theorem Fmass_diff (g:Fin 3→ℝ→ℝ) (hInt:∀ i,Integrable (g i) volume) (i:Fin 3) (s t:ℝ):
    Fmass g i t-Fmass g i s=∫ x in s..t,g i x :=
  intervalIntegral.integral_Iic_sub_Iic (hInt i).integrableOn (hInt i).integrableOn

theorem thresholdScore_formula (g:Fin 3→ℝ→ℝ) (hInt:∀ i,Integrable (g i) volume) (r a b:ℝ):
    thresholdScore g r a b = Fmass g 0 (a-r) +
      (if a+r≤b-r then Fmass g 1 (b-r)-Fmass g 1 (a+r) else 0) +
      (Mmass g 2-Fmass g 2 (b+r)) := by
  have hR:(∫ x in Ici (b+r),g 2 x)=Mmass g 2-Fmass g 2 (b+r):=by
    rw [integral_Ici_eq_integral_Ioi]
    have H:=integral_add_compl (μ:=volume) (f:=g 2) (s:=Iic (b+r)) measurableSet_Iic (hInt 2)
    rw [compl_Iic] at H
    unfold Mmass Fmass
    linarith
  have hM:(∫ x in Icc (a+r) (b-r),g 1 x)=
      if a+r≤b-r then Fmass g 1 (b-r)-Fmass g 1 (a+r) else 0 := by
    by_cases h:a+r≤b-r
    · rw [if_pos h,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,←Fmass_diff g hInt]
    · rw [if_neg h,Set.Icc_eq_empty_of_lt (lt_of_not_ge h),setIntegral_empty]
  unfold thresholdScore
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num [closedSafeInterval] at *
  change Fmass g 0 (a-r)+((∫ x in Icc (a+r) (b-r),g 1 x)+(∫ x in Ici (b+r),g 2 x))=_
  rw [hM,hR]
  ring

def diffScore (g:Fin 3→ℝ→ℝ) (i j:Fin 3) (r t:ℝ):ℝ :=
  Fmass g i (t-r)-Fmass g j (t+r)

theorem threshold_small (g:Fin 3→ℝ→ℝ) (hg:∀ i x,0≤g i x) (hInt:∀ i,Integrable (g i) volume)
    (r:ℝ) (hr:0<r) (a b:ℝ) (hab:a≤b) (hsep:b≤a+2*r):
    thresholdScore g r a b≤Mmass g 2+diffScore g 0 2 r a := by
  rw [thresholdScore_formula g hInt]
  have H:=Fmass_mono g hg hInt 2 (show a+r≤b+r by linarith)
  unfold diffScore
  by_cases h:a+r≤b-r
  · rw [if_pos h,show b-r=a+r by linarith,sub_self]
    linarith
  · rw [if_neg h]
    linarith

theorem threshold_twoclass (g:Fin 3→ℝ→ℝ) (hInt:∀ i,Integrable (g i) volume)
    (r:ℝ) (hr:0<r) (a:ℝ):
    thresholdScore g r a a=Mmass g 2+diffScore g 0 2 r a := by
  rw [thresholdScore_formula g hInt,if_neg (by linarith : ¬a+r≤a-r)]
  unfold diffScore
  ring

theorem threshold_big (g:Fin 3→ℝ→ℝ) (hInt:∀ i,Integrable (g i) volume)
    (r a b:ℝ) (hsep:a+2*r≤b):
    thresholdScore g r a b=Mmass g 2+diffScore g 0 1 r a+diffScore g 1 2 r b := by
  rw [thresholdScore_formula g hInt,if_pos (by linarith : a+r≤b-r)]
  unfold diffScore
  ring

theorem diffScore_delta (g:Fin 3→ℝ→ℝ) (hInt:∀ i,Integrable (g i) volume)
    (i j:Fin 3) (r s t:ℝ):
    diffScore g i j r t-diffScore g i j r s =
      (∫ x in s..t,g i (x-r))-(∫ x in s..t,g j (x+r)) := by
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,
    ←Fmass_diff g hInt,←Fmass_diff g hInt]
  unfold diffScore
  ring

/-- Crossing of two positive Gaussian densities with the same variance
and ordered means. This is useful after shifting neighbouring classes
toward each other by a perturbation radius. -/
def weightedGaussian (w m x:ℝ):ℝ := w*Real.exp (-(x-m)^2/2)/Real.sqrt (2*Real.pi)

def crossing (w v m n:ℝ):ℝ := (Real.log w-Real.log v+(n^2-m^2)/2)/(n-m)

theorem gaussian_crossing_iff {w v m n:ℝ} (hw:0<w) (hv:0<v) (hmn:m<n) (x:ℝ):
    weightedGaussian v n x≤weightedGaussian w m x ↔ x≤crossing w v m n := by
  unfold weightedGaussian crossing
  rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<2*Real.pi)),
    ←Real.log_le_log_iff (mul_pos hv (Real.exp_pos _)) (mul_pos hw (Real.exp_pos _)),
    Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_mul hw.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,le_div_iff₀ (sub_pos.mpr hmn)]
  constructor <;> intro h <;> nlinarith

theorem shifted_compare (left right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (i j:Fin 3) (r:ℝ)
    (hsep:means1 left right i+r<means1 left right j-r) (x:ℝ):
    g1 left right prior j (x+r)≤g1 left right prior i (x-r) ↔
      x≤crossing (prior i) (prior j) (means1 left right i+r) (means1 left right j-r) := by
  have he1:g1 left right prior i (x-r)=weightedGaussian (prior i) (means1 left right i+r) x:=by
    change prior i*Real.exp (-(x-r-means1 left right i)^2/2)/Real.sqrt (2*Real.pi)=
      prior i*Real.exp (-(x-(means1 left right i+r))^2/2)/Real.sqrt (2*Real.pi)
    rw [show x-r-means1 left right i=x-(means1 left right i+r) by ring]
  have he2:g1 left right prior j (x+r)=weightedGaussian (prior j) (means1 left right j-r) x:=by
    change prior j*Real.exp (-(x+r-means1 left right j)^2/2)/Real.sqrt (2*Real.pi)=
      prior j*Real.exp (-(x-(means1 left right j-r))^2/2)/Real.sqrt (2*Real.pi)
    rw [show x+r-means1 left right j=x-(means1 left right j-r) by ring]
  rw [he1,he2]
  exact gaussian_crossing_iff (hp i) (hp j) hsep x

theorem diffScore_unimodal (left right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (i j:Fin 3) (r:ℝ)
    (hsep:means1 left right i+r<means1 left right j-r) :
    let c:=crossing (prior i) (prior j) (means1 left right i+r) (means1 left right j-r)
    MonotoneOn (diffScore (g1 left right prior) i j r) (Iic c) ∧
      AntitoneOn (diffScore (g1 left right prior) i j r) (Ici c) := by
  dsimp only
  let g:=g1 left right prior
  let c:=crossing (prior i) (prior j) (means1 left right i+r) (means1 left right j-r)
  have hInt(k:Fin 3):Integrable (g k) volume:=g1_integrable left right prior k
  have hcmp(x:ℝ):g j (x+r)≤g i (x-r) ↔ x≤c:=shifted_compare left right prior hp i j r hsep x
  constructor
  · intro s hs t ht hst
    have H:=diffScore_delta g hInt i j r s t
    have hi:IntervalIntegrable (fun x=>g i (x-r)) volume s t:=(hInt i).comp_sub_right r |>.intervalIntegrable
    have hj:IntervalIntegrable (fun x=>g j (x+r)) volume s t:=(hInt j).comp_add_right r |>.intervalIntegrable
    have hmon:=intervalIntegral.integral_mono_on hst hj hi
      (fun x hx=>(hcmp x).mpr (hx.2.trans ht))
    linarith
  · intro s hs t ht hst
    have H:=diffScore_delta g hInt i j r s t
    have hi:IntervalIntegrable (fun x=>g i (x-r)) volume s t:=(hInt i).comp_sub_right r |>.intervalIntegrable
    have hj:IntervalIntegrable (fun x=>g j (x+r)) volume s t:=(hInt j).comp_add_right r |>.intervalIntegrable
    have hmon:=intervalIntegral.integral_mono_on_of_le_Ioo hst hi hj (fun x hx=>by
      have hs':c≤s:=hs
      have hc':c<x:=hs'.trans_lt hx.1
      exact le_of_not_ge (fun h=>(not_le_of_gt hc') ((hcmp x).mp h)))
    linarith

theorem global_of_unimodal {f:ℝ→ℝ} {c:ℝ} (h:MonotoneOn f (Iic c) ∧ AntitoneOn f (Ici c)) (t:ℝ):
    f t≤f c := by
  rcases le_total t c with ht|ht
  · exact h.1 ht (le_rfl:c≤c) ht
  · exact h.2 (le_rfl:c≤c) ht ht

/-- For three ordered means separated by more than twice the radius,
a finite threshold pair maximizes the exact one-dimensional interval
score. If the two adjacent crossing points have insufficient gap, the
separated middle-class region can be improved to a boundary (empty core). -/
theorem optimum_threshold (left right:ℝ) (hl:left<0) (hr:right>0) (r:ℝ) (hr0:0<r)
    (hgap:2*r<min (-left) right) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i):
    ∃ a b:ℝ,a≤b∧∀ s t:ℝ,s≤t→thresholdScore (g1 left right prior) r s t≤
      thresholdScore (g1 left right prior) r a b := by
  let g:=g1 left right prior
  have hInt(k:Fin 3):Integrable (g k) volume:=g1_integrable left right prior k
  have hg(k:Fin 3)(x:ℝ):0≤g k x:=g1_nonneg left right prior (fun i=>(hp i).le) k x
  have h01:means1 left right 0+r<means1 left right 1-r:=by
    norm_num [means1]
    linarith [lt_min_iff.mp hgap |>.1]
  have h12:means1 left right 1+r<means1 left right 2-r:=by
    norm_num [means1]
    linarith [lt_min_iff.mp hgap |>.2]
  have h02:means1 left right 0+r<means1 left right 2-r:=by
    norm_num [means1]
    linarith [lt_min_iff.mp hgap |>.1]
  let c:=crossing (prior 0) (prior 2) (means1 left right 0+r) (means1 left right 2-r)
  let a:=crossing (prior 0) (prior 1) (means1 left right 0+r) (means1 left right 1-r)
  let b:=crossing (prior 1) (prior 2) (means1 left right 1+r) (means1 left right 2-r)
  have hc:MonotoneOn (diffScore g 0 2 r) (Iic c)∧AntitoneOn (diffScore g 0 2 r) (Ici c):=
    diffScore_unimodal left right prior hp 0 2 r h02
  have ha:MonotoneOn (diffScore g 0 1 r) (Iic a)∧AntitoneOn (diffScore g 0 1 r) (Ici a):=
    diffScore_unimodal left right prior hp 0 1 r h01
  have hb:MonotoneOn (diffScore g 1 2 r) (Iic b)∧AntitoneOn (diffScore g 1 2 r) (Ici b):=
    diffScore_unimodal left right prior hp 1 2 r h12
  have hsmall(s t:ℝ)(hst:s≤t)(hs:t≤s+2*r):thresholdScore g r s t≤thresholdScore g r c c:=by
    rw [threshold_twoclass g hInt r hr0]
    have H:=threshold_small g hg hInt r hr0 s t hst hs
    linarith [global_of_unimodal hc s]
  by_cases hab:a+2*r≤b
  · have H(s t:ℝ)(hst:s+2*r≤t):thresholdScore g r s t≤thresholdScore g r a b:=by
      rw [threshold_big g hInt r s t hst,threshold_big g hInt r a b hab]
      linarith [global_of_unimodal ha s,global_of_unimodal hb t]
    by_cases hcomp:thresholdScore g r c c≤thresholdScore g r a b
    · refine ⟨a,b,by linarith,?_⟩
      intro s t hst
      rcases le_total t (s+2*r) with h|h
      · exact (hsmall s t hst h).trans hcomp
      · exact H s t h
    · refine ⟨c,c,le_rfl,?_⟩
      intro s t hst
      rcases le_total t (s+2*r) with h|h
      · exact hsmall s t hst h
      · exact (H s t h).trans (le_of_not_ge hcomp)
  · refine ⟨c,c,le_rfl,?_⟩
    intro s t hst
    by_cases hs:t≤s+2*r
    · exact hsmall s t hst hs
    have hst':s+2*r≤t:=le_of_not_ge hs
    by_cases ht:t≤a+2*r
    · have hsa:s≤t-2*r:=by linarith
      have hta:t-2*r≤a:=by linarith
      have H1:=ha.1 (show s∈Iic a from hsa.trans hta) hta hsa
      have H2:thresholdScore g r s t≤thresholdScore g r (t-2*r) t:=by
        rw [threshold_big g hInt _ _ _ hst',threshold_big g hInt _ _ _ (by linarith : t-2*r+2*r≤t)]
        linarith
      exact H2.trans (hsmall (t-2*r) t (by linarith) (by linarith))
    · let d:=max s a
      have had:a≤d:=le_max_right _ _
      have hsd:s≤d:=le_max_left _ _
      have hdt:d+2*r≤t:=by
        dsimp [d]
        rcases le_total s a with h|h
        · rw [max_eq_right h]; exact le_of_not_ge ht
        · rw [max_eq_left h]; exact hst'
      have H1:diffScore g 0 1 r s≤diffScore g 0 1 r d:=by
        dsimp [d]
        rcases le_total s a with h|h
        · rw [max_eq_right h]; exact global_of_unimodal ha s
        · rw [max_eq_left h]
      have hdb:b≤d+2*r:=by linarith [lt_of_not_ge hab]
      have H2:diffScore g 1 2 r t≤diffScore g 1 2 r (d+2*r):=hb.2 hdb (hdb.trans hdt) hdt
      have H3:thresholdScore g r s t≤thresholdScore g r d (d+2*r):=by
        rw [threshold_big g hInt _ _ _ hst',threshold_big g hInt _ _ _ le_rfl]
        linarith
      exact H3.trans (hsmall d (d+2*r) (by linarith) le_rfl)

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianOneD.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section

def gMeasure (l r:ℝ) (prior:Fin 3→ℝ) (i:Fin 3):Measure ℝ :=
  volume.withDensity (fun x=>ENNReal.ofReal (g1 l r prior i x))

theorem gMeasure_finite (l r:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3):
    IsFiniteMeasure (gMeasure l r prior i) := by
  apply isFiniteMeasure_withDensity
  rw [←ofReal_integral_eq_lintegral_ofReal (g1_integrable l r prior i)
    (Filter.Eventually.of_forall (g1_nonneg l r prior hp i))]
  exact ENNReal.ofReal_ne_top

theorem gMeasure_set_real (l r:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3)
    (S:Set ℝ) (hS:MeasurableSet S):
    (gMeasure l r prior i S).toReal=∫ x in S,g1 l r prior i x := by
  unfold gMeasure
  rw [withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (g1_nonneg l r prior hp i))
    (g1_cont l r prior i).aestronglyMeasurable).symm

theorem separated_family_bound (left right:ℝ) (hl:left<0) (hr:right>0) (r:ℝ) (hr0:0<r)
    (hgap:2*r<min (-left) right) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (a b:ℝ) (hopt:∀ s t:ℝ,s≤t→thresholdScore (g1 left right prior) r s t≤
      thresholdScore (g1 left right prior) r a b)
    (S:Fin 3→Set ℝ) (hS:∀ i,MeasurableSet (S i)) (hsep:compactSeparated r S):
    (∑ i,∫ x in S i,g1 left right prior i x)≤thresholdScore (g1 left right prior) r a b := by
  classical
  let g:=g1 left right prior
  have hg(i:Fin 3)(x:ℝ):0≤g i x:=g1_nonneg left right prior (fun i=>(hp i).le) i x
  have hInt(i:Fin 3):Integrable (g i) volume:=g1_integrable left right prior i
  have hs (δ:ℝ) (hδ:0<δ):
      (∑ i,∫ x in S i,g i x)≤thresholdScore g r a b+δ := by
    have H(i:Fin 3):∃ K⊆S i,IsCompact K ∧
        (∫ x in S i,g i x)≤(∫ x in K,g i x)+δ/3 := by
      let μi:=gMeasure left right prior i
      letI:IsFiniteMeasure μi:=gMeasure_finite left right prior (fun i=>(hp i).le) i
      obtain ⟨K,hKS,hK,hgt⟩:=(hS i).exists_isCompact_lt_add (μ:=μi) (measure_ne_top μi _) (ε:=ENNReal.ofReal (δ/3))
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      refine ⟨K,hKS,hK,?_⟩
      have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μi _,ENNReal.ofReal_ne_top⟩) hgt.le
      rw [ENNReal.toReal_add (measure_ne_top μi _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at H
      change (gMeasure left right prior i (S i)).toReal≤(gMeasure left right prior i K).toReal+δ/3 at H
      rw [gMeasure_set_real left right prior (fun i=>(hp i).le) i _ (hS i),
        gMeasure_set_real left right prior (fun i=>(hp i).le) i _ hK.measurableSet] at H
      exact H
    choose K hKS hK hdiff using H
    have hKsep:compactSeparated r K:=fun i j hij x hx y hy=>hsep i j hij x (hKS i hx) y (hKS j hy)
    obtain ⟨B,hB,hBc⟩:=cover_compact_separated r hr0 K hK hKsep
    have H1:=integral_cover_score g hg hInt K B (fun i=>(hK i).measurableSet) hB.1 hBc
    obtain ⟨D,hD,hDs,hDscore,_⟩:=gaussian_safe_blocks_ordered left right hl.le hr.le prior hp r hr0.le B hB
    obtain ⟨a',b',hab,H2⟩:=blockListScore_le_threshold g hg hInt r hr0.le D hD hDs
    have H3:=hopt a' b' hab
    have H4: (∑ i,∫ x in S i,g i x)≤∑ i,((∫ x in K i,g i x)+δ/3):=
      Finset.sum_le_sum (fun i _=>hdiff i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H4
    norm_num at H4
    linarith
  by_contra! H
  let δ:ℝ:=((∑ i,∫ x in S i,g i x)-thresholdScore g r a b)/2
  have hδ:0<δ:=by dsimp [δ]; linarith
  have H2:=hs δ hδ
  dsimp [δ] at H2
  linarith

theorem oneD_measure_bound (left right:ℝ) (hl:left<0) (hr:right>0) (r:ℝ) (hr0:0<r)
    (hgap:2*r<min (-left) right) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (a b:ℝ) (hopt:∀ s t:ℝ,s≤t→thresholdScore (g1 left right prior) r s t≤
      thresholdScore (g1 left right prior) r a b)
    (S:Fin 3→Set ℝ) (hS:∀ i,MeasurableSet (S i)) (hsep:compactSeparated r S):
    (∑ i,gMeasure left right prior i (S i))≤∑ i,gMeasure left right prior i (closedSafeInterval r a b i) := by
  classical
  haveI (i:Fin 3):IsFiniteMeasure (gMeasure left right prior i):=gMeasure_finite left right prior (fun i=>(hp i).le) i
  apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top _ _))
    (ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top _ _))).mp
  rw [ENNReal.toReal_sum (fun i _=>measure_ne_top _ _),ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)]
  simp_rw [gMeasure_set_real left right prior (fun i=>(hp i).le) _ _ (hS _)]
  -- The RHS sets are also measurable; write the two sum equalities explicitly.
  change (∑ i,∫ x in S i,g1 left right prior i x)≤_
  have he:(∑ i,(gMeasure left right prior i (closedSafeInterval r a b i)).toReal)=
      thresholdScore (g1 left right prior) r a b:=by
    unfold thresholdScore
    apply Finset.sum_congr rfl
    intro i hi
    exact gMeasure_set_real left right prior (fun j=>(hp j).le) i _ (safeInterval_meas r a b i)
  rw [he]
  exact separated_family_bound left right hl hr r hr0 hgap prior hp a b hopt S hS hsep

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianCoordinates.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section
set_option maxHeartbeats 500000

def splitFirst (d:ℕ):Vec (d+1) ≃ᵐ (ℝ×Vec d) :=
  MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0

theorem splitFirst_apply (d:ℕ) (x:Vec (d+1)):
    splitFirst d x=(x 0,fun j=>x j.succ) := rfl

theorem splitFirst_cons (d:ℕ) (t:ℝ) (y:Vec d):splitFirst d (Fin.cons t y)=(t,y) := by
  rw [splitFirst_apply]
  simp

theorem splitFirst_symm (d:ℕ) (t:ℝ) (y:Vec d):(splitFirst d).symm (t,y)=Fin.cons t y := by
  apply (splitFirst d).injective
  rw [MeasurableEquiv.apply_symm_apply,splitFirst_cons]

theorem splitFirst_volume (d:ℕ):MeasurePreserving (splitFirst d) :=
  volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianProduct.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section
set_option maxHeartbeats 500000

def transverseDensity (d:ℕ) (y:Vec d):ℝ :=
  Real.sqrt (2*Real.pi)*Real.exp (-(∑ j,y j^2)/2)/Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2)

theorem transverseDensity_nonneg (d:ℕ) (y:Vec d):0≤transverseDensity d y := by
  unfold transverseDensity
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (Real.rpow_nonneg (by positivity) _)

theorem transverseDensity_cont (d:ℕ):Continuous (transverseDensity d) := by
  unfold transverseDensity
  fun_prop

theorem transverseDensity_integrable (d:ℕ):Integrable (transverseDensity d) volume := by
  have hG:Integrable (fun x:ℝ=>Real.exp (-(1/2)*x^2)) volume:=integrable_exp_neg_mul_sq (by norm_num)
  have hi:Integrable (fun y:Vec d=>∏ j,Real.exp (-(1/2)*(y j)^2)) volume := by
    change Integrable (fun y:Fin d→ℝ=>∏ j,Real.exp (-(1/2)*(y j)^2))
      (Measure.pi (fun _:Fin d=>(volume:Measure ℝ)))
    exact Integrable.fintype_prod (f:=fun (_:Fin d) (x:ℝ)=>Real.exp (-(1/2)*x^2))
      (μ:=fun _:Fin d=>(volume:Measure ℝ)) (fun _=>hG)
  have H:Integrable (fun y:Vec d=>Real.sqrt (2*Real.pi)*(∏ j,Real.exp (-(1/2)*(y j)^2)) /
      Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2)) volume:=
    (hi.const_mul _).div_const _
  have he : (fun y:Vec d=>Real.sqrt (2*Real.pi)*(∏ j,Real.exp (-(1/2)*(y j)^2)) /
      Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2)) = transverseDensity d := by
    funext y
    unfold transverseDensity
    rw [←Real.exp_sum,←Finset.mul_sum]
    have he' : -(1/2:ℝ)*(∑ j,y j^2)=-(∑ j,y j^2)/2 := by ring
    rw [he']
  rwa [he] at H

def transverseMeasure (d:ℕ):Measure (Vec d):=volume.withDensity (fun y=>ENNReal.ofReal (transverseDensity d y))

instance transverseMeasure_finite (d:ℕ):IsFiniteMeasure (transverseMeasure d):=by
  apply isFiniteMeasure_withDensity
  rw [←ofReal_integral_eq_lintegral_ofReal (transverseDensity_integrable d)
    (Filter.Eventually.of_forall (transverseDensity_nonneg d))]
  exact ENNReal.ofReal_ne_top

theorem normalDensity_nonneg' {d:ℕ} (mean x:Vec d):0≤normalDensity mean x:=by
  unfold normalDensity
  exact div_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem normalDensity_measurable {d:ℕ} (mean:Vec d):Measurable (normalDensity mean):=by
  unfold normalDensity
  fun_prop

def weightedNormal (d:ℕ) (left right:ℝ) (prior:Fin 3→ℝ) (i:Fin 3):Measure (Vec (d+1)):=
  ENNReal.ofReal (prior i) • normalMeasure (collinearMean d left right i)

theorem weightedNormal_density (d:ℕ) (left right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3):
    weightedNormal d left right prior i=
      volume.withDensity (fun x=>ENNReal.ofReal (prior i*normalDensity (collinearMean d left right i) x)) := by
  unfold weightedNormal normalMeasure
  rw [←withDensity_smul _ ((normalDensity_measurable _).ennreal_ofReal)]
  congr 1
  funext x
  change ENNReal.ofReal (prior i)*ENNReal.ofReal (normalDensity (collinearMean d left right i) x)=_
  rw [ENNReal.ofReal_mul (hp i)]

theorem normal_density_factor (d:ℕ) (left right:ℝ) (prior:Fin 3→ℝ) (i:Fin 3) (x:Vec (d+1)):
    prior i*normalDensity (collinearMean d left right i) x =
      g1 left right prior i (splitFirst d x).1 * transverseDensity d (splitFirst d x).2 := by
  rw [splitFirst_apply]
  unfold normalDensity g1 transverseDensity
  have hsum:(∑ j:Fin (d+1),(x j-collinearMean d left right i j)^2) =
      (x 0-means1 left right i)^2+(∑ j:Fin d,(x j.succ)^2):=by
    rw [Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hz:collinearMean d left right i j.succ=0:=by simp [collinearMean]
    rw [hz,sub_zero]
  rw [hsum,show -((x 0-means1 left right i)^2+∑ j:Fin d,(x j.succ)^2)/2=
      -(x 0-means1 left right i)^2/2+ -(∑ j:Fin d,(x j.succ)^2)/2 by ring,Real.exp_add]
  change prior i*(Real.exp (-(x 0-means1 left right i)^2/2)*Real.exp (-(∑ j:Fin d,(x j.succ)^2)/2)/
    Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2))=
    (prior i*Real.exp (-(x 0-means1 left right i)^2/2)/Real.sqrt (2*Real.pi))*
      (Real.sqrt (2*Real.pi)*Real.exp (-(∑ j:Fin d,(x j.succ)^2)/2)/
      Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2))
  have hZ:0<Real.sqrt (2*Real.pi):=Real.sqrt_pos.mpr (by positivity)
  have hD:0<Real.rpow (2*Real.pi) (((d+1:ℕ):ℝ)/2):=Real.rpow_pos_of_pos (by positivity) _
  field_simp [hZ.ne',hD.ne']

theorem weightedNormal_split (d:ℕ) (left right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3):
    Measure.map (splitFirst d) (weightedNormal d left right prior i)=
      (gMeasure left right prior i).prod (transverseMeasure d) := by
  let e:=splitFirst d
  let F:ℝ×Vec d→ℝ≥0∞:=fun z=>ENNReal.ofReal (g1 left right prior i z.1)*ENNReal.ofReal (transverseDensity d z.2)
  have hF:Measurable F:=((g1_cont left right prior i).measurable.ennreal_ofReal.comp measurable_fst).mul
    ((transverseDensity_cont d).measurable.ennreal_ofReal.comp measurable_snd)
  have hP:(gMeasure left right prior i).prod (transverseMeasure d)=(volume:Measure (ℝ×Vec d)).withDensity F:=by
    unfold gMeasure transverseMeasure
    rw [prod_withDensity (g1_cont left right prior i).measurable.ennreal_ofReal
      (transverseDensity_cont d).measurable.ennreal_ofReal]
    rfl
  rw [hP,weightedNormal_density d left right prior hp i]
  ext S hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ (e.measurable hS),withDensity_apply _ hS]
  have he(x:Vec (d+1)):ENNReal.ofReal (prior i*normalDensity (collinearMean d left right i) x)=F (e x):=by
    rw [normal_density_factor,ENNReal.ofReal_mul (g1_nonneg left right prior hp i _)]
  simp_rw [he]
  exact (splitFirst_volume d).setLIntegral_comp_preimage hS hF

theorem weightedNormal_finite (d:ℕ) (l r:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (i:Fin 3):
    IsFiniteMeasure (weightedNormal d l r prior i) := by
  letI := gMeasure_finite l r prior hp i
  have H:=congrArg (fun μ:Measure (ℝ×Vec d)=>μ univ) (weightedNormal_split d l r prior hp i)
  have he:((Measure.map (splitFirst d) (weightedNormal d l r prior i)) univ)=(weightedNormal d l r prior i) univ:=by
    rw [Measure.map_apply (splitFirst d).measurable MeasurableSet.univ]
    simp
  rw [he] at H
  exact ⟨H.symm ▸ measure_lt_top _ _⟩

/-- Actual measure identity on measurable original-coordinate sets. -/
theorem weightedNormal_set_split (d:ℕ) (l r:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i)
    (i:Fin 3) (S:Set (Vec (d+1))) (hS:MeasurableSet S):
    weightedNormal d l r prior i S=
      (gMeasure l r prior i).prod (transverseMeasure d) (splitFirst d '' S) := by
  rw [←weightedNormal_split d l r prior hp i,Measure.map_apply (splitFirst d).measurable
    ((splitFirst d).measurableEmbedding.measurableSet_image.mpr hS),
    Set.preimage_image_eq _ (splitFirst d).injective]

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianSafety.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section
set_option maxHeartbeats 1500000

def safeSet {d:ℕ} (C:Vec (d+1)→Fin 3) (r:ℝ) (i:Fin 3):Set (Vec (d+1)) :=
  {x | ∀ z, l2 (sub z x)≤r→C z=i}

def failSet {d:ℕ} (C:Vec (d+1)→Fin 3) (r:ℝ) (i:Fin 3):Set (Vec (d+1)) :=
  {x | ∃ z,l2 (sub z x)≤r∧C z≠i}

theorem safeSet_compl {d:ℕ} (C:Vec (d+1)→Fin 3) (r:ℝ) (i:Fin 3):
    safeSet C r i=(failSet C r i)ᶜ := by
  ext x
  simp [safeSet,failSet]

theorem l2_abs_coordinate {d:ℕ} (x:Vec d) (i:Fin d):|x i|≤l2 x := by
  unfold l2
  have H:x i^2≤∑ j,x j^2:=Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
  have H0:0≤∑ j,x j^2:=Finset.sum_nonneg (fun j _=>sq_nonneg (x j))
  have H1:=Real.sq_sqrt H0
  have H2:=Real.sqrt_nonneg (∑ j,x j^2)
  by_contra! h
  nlinarith [sq_abs (x i),mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos H2 (lt_of_le_of_lt H2 h))]

theorem l2_first_diff {d:ℕ} (x z:Vec (d+1)):
    |z 0-x 0|≤l2 (sub z x) := l2_abs_coordinate (sub z x) 0

theorem l2_cons_diff {d:ℕ} (s t:ℝ) (y:Vec d):
    l2 (sub (Fin.cons s y) (Fin.cons t y))=|s-t| := by
  unfold l2 sub
  rw [Fin.sum_univ_succ]
  simp [Real.sqrt_sq_eq_abs]

theorem l2_update_first {d:ℕ} (x:Vec (d+1)) (t:ℝ):
    l2 (sub (Fin.cons t (fun j:Fin d=>x j.succ)) x)=|t-x 0| := by
  unfold l2 sub
  rw [Fin.sum_univ_succ]
  simp [Real.sqrt_sq_eq_abs]

theorem interval_label_zero {d:ℕ} (a b:ℝ) (x:Vec (d+1)):
    intervalClassifier d a b x=0 ↔ x 0<a := by
  unfold intervalClassifier
  by_cases h:x 0<a <;> by_cases h':x 0<b <;> simp [h,h']

theorem interval_label_one {d:ℕ} (a b:ℝ) (x:Vec (d+1)):
    intervalClassifier d a b x=1 ↔ a≤x 0∧x 0<b := by
  unfold intervalClassifier
  by_cases h:x 0<a <;> simp [h,not_lt.mp] <;> tauto

theorem interval_label_two {d:ℕ} (a b:ℝ) (hab:a≤b) (x:Vec (d+1)):
    intervalClassifier d a b x=2 ↔ b≤x 0 := by
  unfold intervalClassifier
  by_cases h:x 0<a
  · have h':x 0<b:=h.trans_le hab
    simp [h,not_le_of_gt h']
  · by_cases h':x 0<b <;> simp [h,h',not_lt.mp]

def actualSafeInterval (r a b:ℝ) (i:Fin 3):Set ℝ :=
  if i=0 then Iio (a-r) else if i=1 then Ico (a+r) (b-r) else Ici (b+r)

theorem actualSafeInterval_meas (r a b:ℝ) (i:Fin 3):MeasurableSet (actualSafeInterval r a b i):=by
  fin_cases i <;> simp [actualSafeInterval]

theorem interval_safe_iff {d:ℕ} (r a b:ℝ) (hr:0≤r) (hab:a≤b) (i:Fin 3) (x:Vec (d+1)):
    x∈safeSet (intervalClassifier d a b) r i ↔ x 0∈actualSafeInterval r a b i := by
  have hzplus:l2 (sub (Fin.cons (x 0+r) (fun j:Fin d=>x j.succ)) x)≤r:=by
    rw [l2_update_first,show x 0+r-x 0=r by ring,abs_of_nonneg hr]
  have hzminus:l2 (sub (Fin.cons (x 0-r) (fun j:Fin d=>x j.succ)) x)≤r:=by
    rw [l2_update_first,show x 0-r-x 0= -r by ring,abs_neg,abs_of_nonneg hr]
  have hbound(z:Vec (d+1))(hz:l2 (sub z x)≤r):x 0-r≤z 0∧z 0≤x 0+r := by
    have H:=abs_le.mp ((l2_first_diff x z).trans hz)
    constructor <;> linarith [H.1,H.2]
  fin_cases i
  · change x∈safeSet (intervalClassifier d a b) r 0 ↔ x 0∈actualSafeInterval r a b 0
    norm_num [actualSafeInterval,mem_Iio]
    constructor
    · intro h
      have H:=(interval_label_zero a b _).mp (h _ hzplus)
      change x 0+r<a at H
      linarith
    · intro h z hz
      apply (interval_label_zero a b z).mpr
      linarith [(hbound z hz).2]
  · change x∈safeSet (intervalClassifier d a b) r 1 ↔ x 0∈actualSafeInterval r a b 1
    norm_num [actualSafeInterval,mem_Ico]
    constructor
    · intro h
      have H:=(interval_label_one a b _).mp (h _ hzminus)
      have H':=(interval_label_one a b _).mp (h _ hzplus)
      change a≤x 0-r∧x 0-r<b at H
      change a≤x 0+r∧x 0+r<b at H'
      exact ⟨by linarith [H.1],by linarith [H'.2]⟩
    · intro h z hz
      apply (interval_label_one a b z).mpr
      have H:=hbound z hz
      exact ⟨by linarith [h.1,H.1],by linarith [h.2,H.2]⟩
  · change x∈safeSet (intervalClassifier d a b) r 2 ↔ x 0∈actualSafeInterval r a b 2
    norm_num [actualSafeInterval,mem_Ici]
    constructor
    · intro h
      have H:=(interval_label_two a b hab _).mp (h _ hzminus)
      change b≤x 0-r at H
      linarith
    · intro h z hz
      apply (interval_label_two a b hab z).mpr
      linarith [(hbound z hz).1]

theorem interval_safe_split {d:ℕ} (r a b:ℝ) (hr:0≤r) (hab:a≤b) (i:Fin 3):
    safeSet (intervalClassifier d a b) r i=(splitFirst d) ⁻¹' (actualSafeInterval r a b i×ˢ (univ:Set (Vec d))) := by
  ext x
  rw [interval_safe_iff r a b hr hab i x]
  simp [splitFirst_apply]

theorem interval_safe_meas {d:ℕ} (r a b:ℝ) (hr:0≤r) (hab:a≤b) (i:Fin 3):
    MeasurableSet (safeSet (intervalClassifier d a b) r i) := by
  rw [interval_safe_split r a b hr hab i]
  exact ((actualSafeInterval_meas r a b i).prod MeasurableSet.univ).preimage (splitFirst d).measurable

theorem gMeasure_actual_eq_closed (l right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i) (r a b:ℝ) (i:Fin 3):
    gMeasure l right prior i (actualSafeInterval r a b i)=
      gMeasure l right prior i (closedSafeInterval r a b i) := by
  letI := gMeasure_finite l right prior hp i
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [gMeasure_set_real l right prior hp i _ (actualSafeInterval_meas r a b i),
    gMeasure_set_real l right prior hp i _ (safeInterval_meas r a b i)]
  fin_cases i <;> norm_num [actualSafeInterval,closedSafeInterval]
  · exact integral_Iic_eq_integral_Iio.symm
  · exact integral_Icc_eq_integral_Ico.symm

/-- On each transverse line, robust-success sets of different classes
must have separation greater than twice the radius. -/
theorem slice_safe_sep {d:ℕ} (C:Vec (d+1)→Fin 3) (r:ℝ) (hr:0≤r)
    (S:Fin 3→Set (Vec (d+1))) (hS:∀ i,S i⊆safeSet C r i) (y:Vec d):
    compactSeparated r (fun i=>(fun x:ℝ=>(x,y)) ⁻¹' (splitFirst d '' S i)) := by
  intro i j hij x hx t ht
  obtain ⟨u,hu,he⟩:=hx
  obtain ⟨v,hv,hf⟩:=ht
  have hu':u=Fin.cons x y:=by
    apply (splitFirst d).injective
    rw [splitFirst_cons]
    exact he
  have hv':v=Fin.cons t y:=by
    apply (splitFirst d).injective
    rw [splitFirst_cons]
    exact hf
  subst u; subst v
  by_contra! hdist
  let z:Vec (d+1):=Fin.cons ((x+t)/2) y
  have hxz:l2 (sub z (Fin.cons x y))≤r:=by
    rw [l2_cons_diff]
    apply abs_le.mpr
    have H:=abs_le.mp hdist
    constructor <;> linarith [H.1,H.2]
  have htz:l2 (sub z (Fin.cons t y))≤r:=by
    rw [l2_cons_diff]
    apply abs_le.mpr
    have H:=abs_le.mp hdist
    constructor <;> linarith [H.1,H.2]
  exact hij ((hS i hu z hxz).symm.trans (hS j hv z htz))

end
end CertifiedRobustness20.GeometryExtensions


-- === GaussianFinal.lean ===
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace CertifiedRobustness20.GeometryExtensions
noncomputable section
set_option maxHeartbeats 3000000

theorem interval_success_weight (d:ℕ) (left right:ℝ) (prior:Fin 3→ℝ) (hp:∀ i,0≤prior i)
    (r a b:ℝ) (hr:0≤r) (hab:a≤b) (i:Fin 3):
    weightedNormal d left right prior i (safeSet (intervalClassifier d a b) r i)=
      gMeasure left right prior i (closedSafeInterval r a b i) * transverseMeasure d univ := by
  rw [weightedNormal_set_split d left right prior hp i _ (interval_safe_meas r a b hr hab i),
    interval_safe_split r a b hr hab i,
    Set.image_preimage_eq _ (splitFirst d).surjective,
    Measure.prod_prod,gMeasure_actual_eq_closed left right prior hp]

/-- Integrate the common one-dimensional upper bound over all transverse lines. -/
theorem family_success_bound (d:ℕ) (left right:ℝ) (hl:left<0) (hr:0<right) (r:ℝ) (hr0:0<r)
    (hgap:2*r<min (-left) right) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (a b:ℝ) (hab:a≤b)
    (hopt:∀ s t:ℝ,s≤t→thresholdScore (g1 left right prior) r s t≤thresholdScore (g1 left right prior) r a b)
    (C:Vec (d+1)→Fin 3) (S:Fin 3→Set (Vec (d+1))) (hS:∀ i,MeasurableSet (S i))
    (hsub:∀ i,S i⊆safeSet C r i):
    (∑ i,weightedNormal d left right prior i (S i))≤
      ∑ i,weightedNormal d left right prior i (safeSet (intervalClassifier d a b) r i) := by
  classical
  have hp0:∀ i,0≤prior i:=fun i=>(hp i).le
  haveI (i:Fin 3):IsFiniteMeasure (gMeasure left right prior i):=gMeasure_finite left right prior hp0 i
  let T:Fin 3→Set (ℝ×Vec d):=fun i=>splitFirst d '' S i
  have hT(i:Fin 3):MeasurableSet (T i):=(splitFirst d).measurableEmbedding.measurableSet_image.mpr (hS i)
  let U(y:Vec d)(i:Fin 3):Set ℝ:=(fun x:ℝ=>(x,y)) ⁻¹' T i
  have hU(y:Vec d)(i:Fin 3):MeasurableSet (U y i):=(hT i).preimage (measurable_id.prodMk measurable_const)
  have hL(i:Fin 3):weightedNormal d left right prior i (S i)=
      ∫⁻ y,gMeasure left right prior i (U y i) ∂transverseMeasure d := by
    rw [weightedNormal_set_split d left right prior hp0 i _ (hS i)]
    exact Measure.prod_apply_symm (hT i)
  have hM(i:Fin 3):Measurable (fun y=>gMeasure left right prior i (U y i)):=
    measurable_measure_prodMk_right (hT i)
  simp_rw [hL,interval_success_weight d left right prior hp0 r a b hr0.le hab]
  rw [←lintegral_finsetSum Finset.univ (fun i _=>hM i),←Finset.sum_mul]
  calc
    (∫⁻ y,∑ i,gMeasure left right prior i (U y i) ∂transverseMeasure d)≤
        ∫⁻ _y,∑ i,gMeasure left right prior i (closedSafeInterval r a b i) ∂transverseMeasure d := by
      apply lintegral_mono
      intro y
      exact oneD_measure_bound left right hl hr r hr0 hgap prior hp a b hopt
        (U y) (hU y) (slice_safe_sep C r hr0.le S hsub y)
    _ = (∑ i,gMeasure left right prior i (closedSafeInterval r a b i))*transverseMeasure d univ := by
      rw [lintegral_const]

theorem weightedRisk (d:ℕ) (left right r:ℝ) (prior:Fin 3→ℝ) (C:Vec (d+1)→Fin 3):
    gaussianRobustRisk d left right r prior C=
      ∑ i,weightedNormal d left right prior i (failSet C r i) := by
  unfold gaussianRobustRisk weightedNormal failSet
  simp [Measure.smul_apply,smul_eq_mul]

/-- Comparing success probabilities gives the risk inequality even when
the original failure set is not Borel: take its measurable outer hull. -/
theorem optimal_risk (d:ℕ) (left right:ℝ) (hl:left<0) (hr:0<right) (r:ℝ) (hr0:0<r)
    (hgap:2*r<min (-left) right) (prior:Fin 3→ℝ) (hp:∀ i,0<prior i)
    (a b:ℝ) (hab:a≤b)
    (hopt:∀ s t:ℝ,s≤t→thresholdScore (g1 left right prior) r s t≤thresholdScore (g1 left right prior) r a b)
    (C:Vec (d+1)→Fin 3):
    gaussianRobustRisk d left right r prior (intervalClassifier d a b)≤
      gaussianRobustRisk d left right r prior C := by
  classical
  let μ:=weightedNormal d left right prior
  haveI (i:Fin 3):IsFiniteMeasure (μ i):=weightedNormal_finite d left right prior (fun i=>(hp i).le) i
  let D:=intervalClassifier d a b
  have H(i:Fin 3):∃ F,failSet C r i⊆F∧MeasurableSet F∧μ i F=μ i (failSet C r i):=
    exists_measurable_superset (μ i) (failSet C r i)
  choose F hF hFm hFe using H
  let S:Fin 3→Set (Vec (d+1)):=fun i=>(F i)ᶜ
  have hSm(i:Fin 3):MeasurableSet (S i):=(hFm i).compl
  have hSs(i:Fin 3):S i⊆safeSet C r i:=by
    rw [safeSet_compl]
    exact compl_subset_compl.mpr (hF i)
  have hA(i:Fin 3):μ i (failSet C r i)+μ i (S i)=μ i univ:=by
    rw [←hFe i]
    exact measure_add_measure_compl (hFm i)
  have hB(i:Fin 3):μ i (failSet D r i)+μ i (safeSet D r i)=μ i univ:=by
    have hDm:MeasurableSet (safeSet D r i):=interval_safe_meas r a b hr0.le hab i
    have hDcomp:(safeSet D r i)ᶜ=failSet D r i:=by rw [safeSet_compl,compl_compl]
    rw [←hDcomp,add_comm]
    exact measure_add_measure_compl hDm
  have Hs: (∑ i,μ i (S i))≤∑ i,μ i (safeSet D r i):=
    family_success_bound d left right hl hr r hr0 hgap prior hp a b hab hopt C S hSm hSs
  have HA: (∑ i,μ i (failSet C r i))+(∑ i,μ i (S i))=∑ i,μ i (univ:Set (Vec (d+1))) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>hA i)
  have HB: (∑ i,μ i (failSet D r i))+(∑ i,μ i (safeSet D r i))=∑ i,μ i (univ:Set (Vec (d+1))) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>hB i)
  have hfin (A:Fin 3→Set (Vec (d+1))):(∑ i,μ i (A i))≠⊤:=
    ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top _ _)
  rw [weightedRisk,weightedRisk]
  change (∑ i,μ i (failSet D r i))≤∑ i,μ i (failSet C r i)
  apply (ENNReal.toReal_le_toReal (hfin _) (hfin _)).mp
  have H1:=congrArg ENNReal.toReal HA
  have H2:=congrArg ENNReal.toReal HB
  rw [ENNReal.toReal_add (hfin _) (hfin _)] at H1 H2
  have H3:=ENNReal.toReal_mono (hfin _) Hs
  linarith

theorem collinearGaussianIntervalOptimality_proof : CollinearGaussianIntervalOptimality := by
  intro d left right radius prior hl hr hr0 hgap hp hsum
  obtain ⟨a,b,hab,hopt⟩:=optimum_threshold left right hl hr radius hr0 hgap prior hp
  refine ⟨a,b,hab,?_⟩
  intro classifier hmeas
  exact optimal_risk d left right hl hr radius hr0 hgap prior hp a b hab hopt classifier

end
end CertifiedRobustness20.GeometryExtensions

theorem BR.solution : CertifiedRobustness20.GeometryExtensions.CollinearGaussianIntervalOptimality :=
  CertifiedRobustness20.GeometryExtensions.collinearGaussianIntervalOptimality_proof

import Boundless.Problems.CR40.Geometry
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

-- === GSBase.lean ===
namespace CertifiedRobustness20.Geometry
open scoped BigOperators
noncomputable section

def sqNorm {n:ℕ} (x:Vec n) : ℝ := ∑ i,x i^2

def scaleVec {n:ℕ} (a:ℝ) (x:Vec n) : Vec n := fun i=>a*x i

def plusVec {n:ℕ} (x y:Vec n) : Vec n := fun i=>x i+y i

theorem sqNorm_nonneg {n:ℕ} (x:Vec n) : 0≤sqNorm x := by
  unfold sqNorm
  positivity

theorem sqNorm_scale {n:ℕ} (a:ℝ) (x:Vec n) :
    sqNorm (scaleVec a x)=a^2*sqNorm x := by
  unfold sqNorm scaleVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sqNorm_zero_iff {n:ℕ} (x:Vec n) : sqNorm x=0 ↔ x=0 := by
  constructor
  · intro h
    funext i
    have H : x i^2≤sqNorm x:=Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    rw [h] at H
    change x i=0
    nlinarith [sq_nonneg (x i)]
  · rintro rfl
    simp [sqNorm]

theorem sqNorm_parallelogram {n:ℕ} (x y:Vec n) :
    sqNorm (plusVec x y)+sqNorm (difference x y)=2*sqNorm x+2*sqNorm y := by
  unfold sqNorm plusVec difference
  rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Affine.linear_plus {n m:ℕ} (a:Affine n m) (x y:Vec n) :
    a.linear (plusVec x y)=plusVec (a.linear x) (a.linear y) := by
  funext i
  unfold Affine.linear plusVec
  simp only [mul_add,Finset.sum_add_distrib]

theorem Affine.linear_scale {n m:ℕ} (a:Affine n m) (c:ℝ) (x:Vec n) :
    a.linear (scaleVec c x)=scaleVec c (a.linear x) := by
  funext i
  unfold Affine.linear scaleVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Affine.linear_difference_apply {n m:ℕ} (a:Affine n m) (x y:Vec n) :
    a.linear (difference x y)=difference (a.apply x) (a.apply y) := by
  funext i
  unfold Affine.apply Affine.linear difference
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

theorem Affine.sq_contractive {n m:ℕ} (a:Affine n m) (ha:a.contractive .euclidean) (x:Vec n) :
    sqNorm (a.linear x)≤sqNorm x := by
  have H:=ha x
  change Real.sqrt (sqNorm (a.linear x))≤Real.sqrt (sqNorm x) at H
  have H1:=Real.sq_sqrt (sqNorm_nonneg (a.linear x))
  have H2:=Real.sq_sqrt (sqNorm_nonneg x)
  have H3:=Real.sqrt_nonneg (sqNorm (a.linear x))
  have H4:=Real.sqrt_nonneg (sqNorm x)
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg H3 H4)]

/-- The saturated image of a Euclidean contraction has a unique preimage
in the unit ball. This follows immediately from the parallelogram law. -/
theorem Affine.unit_lift_unique {n m:ℕ} (a:Affine n m) (ha:a.contractive .euclidean)
    (v:Vec m) (u w:Vec n) (hv:sqNorm v=1)
    (hu:sqNorm u≤1) (hw:sqNorm w≤1)
    (hU:a.linear u=v) (hW:a.linear w=v) : u=w := by
  have H:=a.sq_contractive ha (plusVec u w)
  rw [a.linear_plus,hU,hW] at H
  have He:plusVec v v=scaleVec 2 v:=by funext i; unfold plusVec scaleVec; ring
  rw [He,sqNorm_scale,hv] at H
  have HP:=sqNorm_parallelogram u w
  have HZ:=sqNorm_nonneg (difference u w)
  have hz:sqNorm (difference u w)=0:=by linarith
  have he: difference u w=0:=(sqNorm_zero_iff _).mp hz
  funext i
  have hi:=congrArg (fun x:Vec n=>x i) he
  change u i-w i=0 at hi
  linarith

def PathUnit {n:ℕ} (P:ℝ→Vec n) : Prop :=
  ∀ t s, sqNorm (difference (P t) (P s))≤(t-s)^2

def PathCont {n:ℕ} (P:ℝ→Vec n) : Prop := ∀ i,Continuous (fun t=>P t i)

theorem affine_path_unit {n m:ℕ} (a:Affine n m) (ha:a.contractive .euclidean)
    (P:ℝ→Vec n) (hP:PathUnit P) : PathUnit (fun t=>a.apply (P t)) := by
  intro t s
  rw [←a.linear_difference_apply]
  exact (a.sq_contractive ha _).trans (hP t s)

theorem affine_path_cont {n m:ℕ} (a:Affine n m) (P:ℝ→Vec n)
    (hP:PathCont P) : PathCont (fun t=>a.apply (P t)) := by
  intro i
  unfold Affine.apply Affine.linear
  apply Continuous.add _ continuous_const
  change Continuous (fun t : ℝ => ∑ j : Fin n, a.weight i j * P t j)
  exact continuous_finsetSum (f := fun j t => a.weight i j * P t j) Finset.univ
    (fun j _ => continuous_const.mul (hP j))

/-- Alternating extreme-slope spline whose endpoint values strictly bound all
interior values. The middle descent is shorter than either outer ascent. -/
def nshape (t:ℝ) : ℝ :=
  if t≤(2/5:ℝ) then t else if t≤(3/5:ℝ) then 4/5-t else t-2/5

theorem nshape_zero : nshape 0=0 := by norm_num [nshape]
theorem nshape_a : nshape (2/5)=2/5 := by norm_num [nshape]
theorem nshape_b : nshape (3/5)=1/5 := by norm_num [nshape]
theorem nshape_one : nshape 1=3/5 := by norm_num [nshape]

theorem nshape_left (t:ℝ) (ht:t≤2/5) : nshape t=t := by simp [nshape,ht]

theorem nshape_middle (t:ℝ) (ha:2/5≤t) (hb:t≤3/5) : nshape t=4/5-t := by
  by_cases h:t≤2/5
  · have he:t=2/5:=by linarith
    rw [he,nshape_a]
    ring
  · simp [nshape,h,hb]

theorem nshape_right (t:ℝ) (ht:3/5≤t) : nshape t=t-2/5 := by
  by_cases h:t≤3/5
  · have he:t=3/5:=by linarith
    rw [he,nshape_b]
    ring
  · unfold nshape
    rw [if_neg (by linarith : ¬t≤2/5),if_neg h]

theorem nshape_range (t:ℝ) (h0:0≤t) (h1:t≤1) :
    0≤nshape t ∧ nshape t≤3/5 := by
  unfold nshape
  split
  · constructor <;> linarith
  · split <;> constructor <;> linarith

theorem nshape_strict (t:ℝ) (h0:0<t) (h1:t<1) :
    0<nshape t ∧ nshape t<3/5 := by
  unfold nshape
  split
  · constructor <;> linarith
  · split <;> constructor <;> linarith

theorem nshape_left_sat (t:ℝ) (ht:t≤2/5) :
    (nshape t-nshape 0)^2=(t-0)^2 := by rw [nshape_left t ht,nshape_zero]

theorem nshape_middle_sat (t:ℝ) (ha:2/5≤t) (hb:t≤3/5) :
    (nshape t-nshape (2/5))^2=(t-2/5)^2 := by
  rw [nshape_middle t ha hb,nshape_a]
  ring

theorem nshape_right_sat (t:ℝ) (ht:3/5≤t) :
    (nshape t-nshape (3/5))^2=(t-3/5)^2 := by
  rw [nshape_right t ht,nshape_b]
  ring

/-- A line-valued tracking path, with a unit direction. All local norm
saturations occur along the three pieces of the same fixed nshape. -/
def Tracks {n:ℕ} (P:ℝ→Vec n) : Prop :=
  ∃ v c:Vec n, sqNorm v=1 ∧
    ∀ t,0≤t→t≤1→P t=fun i=>c i+nshape t*v i

end
end CertifiedRobustness20.Geometry


-- === GSPairs.lean ===
namespace CertifiedRobustness20.Geometry
open scoped BigOperators
noncomputable section

def mate {n:ℕ} (hn:n%2=0) (i:Fin n) : Fin n :=
  if h:i.val%2=0 then ⟨i.val+1,by omega⟩ else ⟨i.val-1,by omega⟩

theorem mate_even_val {n:ℕ} (hn:n%2=0) (i:Fin n) (hi:i.val%2=0) :
    (mate hn i).val=i.val+1 := by simp [mate,hi]

theorem mate_odd_val {n:ℕ} (hn:n%2=0) (i:Fin n) (hi:i.val%2≠0) :
    (mate hn i).val=i.val-1 := by simp [mate,hi]

theorem mate_even_iff {n:ℕ} (hn:n%2=0) (i:Fin n) :
    (mate hn i).val%2=0 ↔ i.val%2≠0 := by
  by_cases hi:i.val%2=0
  · rw [mate_even_val hn i hi]
    omega
  · rw [mate_odd_val hn i hi]
    omega

theorem mate_mate {n:ℕ} (hn:n%2=0) (i:Fin n) : mate hn (mate hn i)=i := by
  apply Fin.ext
  by_cases hi:i.val%2=0
  · have h':(mate hn i).val%2≠0:=fun h=>(mate_even_iff hn i).mp h hi
    rw [mate_odd_val hn _ h',mate_even_val hn i hi]
    omega
  · have h':(mate hn i).val%2=0:=(mate_even_iff hn i).mpr hi
    rw [mate_even_val hn _ h',mate_odd_val hn i hi]
    omega

def matePerm {n:ℕ} (hn:n%2=0) : Equiv.Perm (Fin n) where
  toFun:=mate hn
  invFun:=mate hn
  left_inv:=mate_mate hn
  right_inv:=mate_mate hn

theorem sum_mate {n:ℕ} (hn:n%2=0) (f:Fin n→ℝ) :
    (∑ i,f (mate hn i))=∑ i,f i :=
  Fintype.sum_equiv (matePerm hn) _ _ (fun _=>rfl)

theorem pairSort_at_even {n:ℕ} (hn:n%2=0) (x:Vec n) (i:Fin n) (hi:i.val%2=0) :
    pairSort x i=min (x i) (x (mate hn i)) := by
  unfold pairSort
  rw [if_pos hi]
  have h:i.val+1<n:=by omega
  rw [dif_pos h]
  have he:mate hn i=⟨i.val+1,h⟩:=Fin.ext (mate_even_val hn i hi)
  rw [he]

theorem pairSort_at_odd {n:ℕ} (hn:n%2=0) (x:Vec n) (i:Fin n) (hi:i.val%2≠0) :
    pairSort x i=max (x (mate hn i)) (x i) := by
  unfold pairSort
  rw [if_neg hi]
  have he:mate hn i=⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩:=Fin.ext (mate_odd_val hn i hi)
  rw [he]

theorem pairSort_pair {n:ℕ} (hn:n%2=0) (x:Vec n) (i:Fin n) (hi:i.val%2=0) :
    pairSort x i=min (x i) (x (mate hn i)) ∧
    pairSort x (mate hn i)=max (x i) (x (mate hn i)) := by
  refine ⟨pairSort_at_even hn x i hi,?_⟩
  rw [pairSort_at_odd hn x _ (fun h=>(mate_even_iff hn i).mp h hi),mate_mate]

theorem minmax_sq_contract (a b c d:ℝ) :
    (min a b-min c d)^2+(max a b-max c d)^2≤(a-c)^2+(b-d)^2 := by
  by_cases h:a≤b <;> by_cases h':c≤d
  · rw [min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
  · rw [min_eq_left h,max_eq_right h,min_eq_right (le_of_not_ge h'),max_eq_left (le_of_not_ge h')]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge h'))]
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),min_eq_left h',max_eq_right h']
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr h')]
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h'),max_eq_left (le_of_not_ge h')]
    ring_nf
    linarith

theorem pairSort_sq_contractive {n:ℕ} (hn:n%2=0) (x y:Vec n) :
    sqNorm (difference (pairSort x) (pairSort y))≤sqNorm (difference x y) := by
  have Hpair (i:Fin n):
      (pairSort x i-pairSort y i)^2+(pairSort x (mate hn i)-pairSort y (mate hn i))^2≤
      (x i-y i)^2+(x (mate hn i)-y (mate hn i))^2 := by
    by_cases hi:i.val%2=0
    · have hx:=pairSort_pair hn x i hi
      have hy:=pairSort_pair hn y i hi
      rw [hx.1,hx.2,hy.1,hy.2]
      exact minmax_sq_contract (x i) (x (mate hn i)) (y i) (y (mate hn i))
    · have hi':(mate hn i).val%2=0:=(mate_even_iff hn i).mpr hi
      have hx:=pairSort_pair hn x (mate hn i) hi'
      have hy:=pairSort_pair hn y (mate hn i) hi'
      rw [mate_mate] at hx hy
      rw [hx.2,hx.1,hy.2,hy.1]
      have H:=minmax_sq_contract (x (mate hn i)) (x i) (y (mate hn i)) (y i)
      linarith
  have H:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin n)))=>Hpair i)
  simp only [Finset.sum_add_distrib] at H
  rw [sum_mate hn (fun i=>(pairSort x i-pairSort y i)^2),
      sum_mate hn (fun i=>(x i-y i)^2)] at H
  unfold sqNorm difference
  linarith

theorem pair_path_unit {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (hP:PathUnit P) :
    PathUnit (fun t=>pairSort (P t)) := by
  intro t s
  exact (pairSort_sq_contractive hn _ _).trans (hP t s)

theorem pair_path_cont {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (hP:PathCont P) :
    PathCont (fun t=>pairSort (P t)) := by
  intro i
  by_cases hi:i.val%2=0
  · have he:(fun t=>pairSort (P t) i)=(fun t=>min (P t i) (P t (mate hn i))):=by
      funext t
      exact pairSort_at_even hn (P t) i hi
    rw [he]
    exact (hP i).min (hP (mate hn i))
  · have he:(fun t=>pairSort (P t) i)=(fun t=>max (P t (mate hn i)) (P t i)):=by
      funext t
      exact pairSort_at_odd hn (P t) i hi
    rw [he]
    exact (hP (mate hn i)).max (hP i)

end
end CertifiedRobustness20.Geometry


-- === GSUnsort.lean ===
namespace CertifiedRobustness20.Geometry
open scoped BigOperators Classical
noncomputable section

/-- A continuous scalar function with no zero in the open interval cannot
change sign between a fixed interior point and any closed-interval point. -/
theorem sign_fixed_le (g:ℝ→ℝ) (hg:Continuous g)
    (hne:∀ t,0<t→t<1→g t≠0) (hmid:g (1/2)≤0)
    (t:ℝ) (ht0:0≤t) (ht1:t≤1) : g t≤0 := by
  have hms:g (1/2)<0:=lt_of_le_of_ne hmid (hne (1/2) (by norm_num) (by norm_num))
  by_contra! hpos
  by_cases ht:t≤1/2
  · have hz:0∈Set.Icc (g (1/2)) (g t):=⟨le_of_lt hms,le_of_lt hpos⟩
    obtain ⟨u,hu,he⟩:=intermediate_value_Icc' ht hg.continuousOn hz
    have hut:t<u:=by
      have hn:u≠t:=fun h=>by rw [h] at he; linarith
      exact lt_of_le_of_ne hu.1 (Ne.symm hn)
    exact hne u (by linarith) (by have :=hu.2; linarith) he
  · have ht':(1/2:ℝ)≤t:=by linarith
    have hz:0∈Set.Icc (g (1/2)) (g t):=⟨le_of_lt hms,le_of_lt hpos⟩
    obtain ⟨u,hu,he⟩:=intermediate_value_Icc ht' hg.continuousOn hz
    have hut:u<t:=by
      have hn:u≠t:=fun h=>by rw [h] at he; linarith
      exact lt_of_le_of_ne hu.2 hn
    exact hne u (by have :=hu.1; linarith) (by linarith) he

theorem sign_fixed_ge (g:ℝ→ℝ) (hg:Continuous g)
    (hne:∀ t,0<t→t<1→g t≠0) (hmid:0≤g (1/2))
    (t:ℝ) (ht0:0≤t) (ht1:t≤1) : 0≤g t := by
  have H:=sign_fixed_le (fun s=>-g s) hg.neg
    (fun s h0 h1=>neg_ne_zero.mpr (hne s h0 h1)) (by linarith) t ht0 ht1
  linarith

/-- On a line-tracked sorted output, each pair has a fixed ordering on the
whole closed interval. A nonnegative affine gap is either zero identically
or positive at all interior values of nshape. -/
theorem pair_order_fixed {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (hP:PathCont P)
    (v c:Vec n)
    (hY:∀ t,0≤t→t≤1→pairSort (P t)=fun i=>c i+nshape t*v i)
    (i:Fin n) (hi:i.val%2=0) :
    (P (1/2) i≤P (1/2) (mate hn i)→∀ t,0≤t→t≤1→P t i≤P t (mate hn i)) ∧
    (P (1/2) (mate hn i)≤P (1/2) i→∀ t,0≤t→t≤1→P t (mate hn i)≤P t i) := by
  let j:=mate hn i
  let G0:=c j-c i
  let G1:=G0+(3/5)*(v j-v i)
  let gap:ℝ→ℝ:=fun t=>G0+nshape t*(v j-v i)
  have hgap (t:ℝ) (ht0:0≤t) (ht1:t≤1) :
      gap t=max (P t i) (P t j)-min (P t i) (P t j) := by
    have hx:=pairSort_pair hn (P t) i hi
    have hyi:=congrArg (fun z:Vec n=>z i) (hY t ht0 ht1)
    have hyj:=congrArg (fun z:Vec n=>z j) (hY t ht0 ht1)
    change pairSort (P t) i=c i+nshape t*v i at hyi
    change pairSort (P t) j=c j+nshape t*v j at hyj
    have Hmin : min (P t i) (P t j)=c i+nshape t*v i:=hx.1.symm.trans hyi
    have Hmax : max (P t i) (P t j)=c j+nshape t*v j:=hx.2.symm.trans hyj
    rw [Hmin,Hmax]
    dsimp [gap,G0]
    ring
  have hG0:0≤G0:=by
    have H:=hgap 0 (by norm_num) (by norm_num)
    change G0+nshape 0*(v j-v i)=_ at H
    rw [nshape_zero,zero_mul,add_zero] at H
    rw [H]
    exact sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have hG1:0≤G1:=by
    have H:=hgap 1 (by norm_num) (by norm_num)
    change G0+nshape 1*(v j-v i)=_ at H
    rw [nshape_one] at H
    change G1=_ at H
    rw [H]
    exact sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have hlin (t:ℝ) : (3/5:ℝ)*gap t=((3/5)-nshape t)*G0+nshape t*G1:=by
    dsimp [gap,G0,G1]
    ring
  by_cases hh:G0=0∧G1=0
  · have H(t:ℝ) (ht0:0≤t) (ht1:t≤1) : P t i=P t j := by
      have H:=hlin t
      rw [hh.1,hh.2,mul_zero,mul_zero,add_zero] at H
      have Hz:gap t=0:=by linarith
      rw [hgap t ht0 ht1] at Hz
      by_cases h:P t i≤P t j
      · rw [max_eq_right h,min_eq_left h] at Hz
        linarith
      · rw [max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h)] at Hz
        linarith
    exact ⟨fun _ t h0 h1=>le_of_eq (H t h0 h1),fun _ t h0 h1=>le_of_eq (H t h0 h1).symm⟩
  · have hnzero (t:ℝ) (ht0:0<t) (ht1:t<1) : P t i-P t j≠0:=by
      have Hf:=nshape_strict t ht0 ht1
      have hp:0<gap t:=by
        have HL:=hlin t
        by_cases h:G0=0
        · have h1:0<G1:=lt_of_le_of_ne hG1 (fun he=>hh ⟨h,he.symm⟩)
          have H1:=mul_pos Hf.1 h1
          have H0:=mul_nonneg (sub_nonneg.mpr (le_of_lt Hf.2)) hG0
          linarith
        · have h0:0<G0:=lt_of_le_of_ne hG0 (Ne.symm h)
          have H0:=mul_pos (sub_pos.mpr Hf.2) h0
          have H1:=mul_nonneg (le_of_lt Hf.1) hG1
          linarith
      intro he
      have hp':P t i=P t j:=sub_eq_zero.mp he
      have hg:=hgap t (le_of_lt ht0) (le_of_lt ht1)
      rw [hp',max_self,min_self,sub_self] at hg
      linarith
    have hcont:Continuous (fun t=>P t i-P t j):=(hP i).sub (hP j)
    constructor
    · intro hmid t h0 h1
      have H:=sign_fixed_le (fun t=>P t i-P t j) hcont hnzero (sub_nonpos.mpr hmid) t h0 h1
      exact sub_nonpos.mp H
    · intro hmid t h0 h1
      have H:=sign_fixed_ge (fun t=>P t i-P t j) hcont hnzero (sub_nonneg.mpr hmid) t h0 h1
      exact sub_nonneg.mp H

def flipPair {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (i:Fin n) : Prop :=
  if i.val%2=0 then P (1/2) (mate hn i)<P (1/2) i else P (1/2) i<P (1/2) (mate hn i)

theorem flip_mate {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (i:Fin n) :
    flipPair hn P (mate hn i) ↔ flipPair hn P i := by
  unfold flipPair
  by_cases hi:i.val%2=0
  · have h':(mate hn i).val%2≠0:=fun h=>(mate_even_iff hn i).mp h hi
    rw [if_neg h',if_pos hi,mate_mate]
  · have h':(mate hn i).val%2=0:=(mate_even_iff hn i).mpr hi
    rw [if_pos h',if_neg hi,mate_mate]

def unsortIndex {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (i:Fin n) : Fin n :=
  if flipPair hn P i then mate hn i else i

theorem unsort_involutive {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (i:Fin n) :
    unsortIndex hn P (unsortIndex hn P i)=i := by
  unfold unsortIndex
  by_cases h:flipPair hn P i
  · rw [if_pos h,if_pos ((flip_mate hn P i).mpr h),mate_mate]
  · rw [if_neg h,if_neg h]

def unsortPerm {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) : Equiv.Perm (Fin n) where
  toFun:=unsortIndex hn P
  invFun:=unsortIndex hn P
  left_inv:=unsort_involutive hn P
  right_inv:=unsort_involutive hn P

theorem unsort_correct {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n) (hP:PathCont P)
    (v c:Vec n)
    (hY:∀ t,0≤t→t≤1→pairSort (P t)=fun i=>c i+nshape t*v i)
    (t:ℝ) (ht0:0≤t) (ht1:t≤1) (i:Fin n) :
    P t i=pairSort (P t) (unsortIndex hn P i) := by
  unfold unsortIndex
  by_cases hi:i.val%2=0
  · have H:=pair_order_fixed hn P hP v c hY i hi
    have hS:=pairSort_pair hn (P t) i hi
    by_cases hf:flipPair hn P i
    · have hmid:P (1/2) (mate hn i)≤P (1/2) i:=by
        unfold flipPair at hf
        rw [if_pos hi] at hf
        exact le_of_lt hf
      have h:=H.2 hmid t ht0 ht1
      rw [if_pos hf,hS.2,max_eq_left h]
    · have hmid:P (1/2) i≤P (1/2) (mate hn i):=by
        unfold flipPair at hf
        rw [if_pos hi] at hf
        exact le_of_not_gt hf
      have h:=H.1 hmid t ht0 ht1
      rw [if_neg hf,hS.1,min_eq_left h]
  · have hi':(mate hn i).val%2=0:=(mate_even_iff hn i).mpr hi
    have H:=pair_order_fixed hn P hP v c hY (mate hn i) hi'
    have hS:=pairSort_pair hn (P t) (mate hn i) hi'
    rw [mate_mate] at H hS
    by_cases hf:flipPair hn P i
    · have hmid:P (1/2) i≤P (1/2) (mate hn i):=by
        unfold flipPair at hf
        rw [if_neg hi] at hf
        exact le_of_lt hf
      have h:=H.2 hmid t ht0 ht1
      rw [if_pos hf,hS.1,min_eq_right h]
    · have hmid:P (1/2) (mate hn i)≤P (1/2) i:=by
        unfold flipPair at hf
        rw [if_neg hi] at hf
        exact le_of_not_gt hf
      have h:=H.1 hmid t ht0 ht1
      rw [if_neg hf,hS.2,max_eq_right h]

/-- GroupSort cannot create internal folds in a saturated line track with
strict endpoint extrema. It may only undo one fixed coordinate permutation. -/
theorem pair_track_back {n:ℕ} (hn:n%2=0) (P:ℝ→Vec n)
    (hP:PathCont P) (hT:Tracks (fun t=>pairSort (P t))) : Tracks P := by
  obtain ⟨v,c,hv,hY⟩:=hT
  let e:=unsortPerm hn P
  have hnorm:sqNorm (v ∘ e)=1:=by
    unfold sqNorm at hv ⊢
    have He:(∑ i,(v (e i))^2)=∑ i,(v i)^2:=
      Fintype.sum_equiv e _ _ (fun _=>rfl)
    exact He.trans hv
  refine ⟨v ∘ e,c ∘ e,hnorm,?_⟩
  intro t ht0 ht1
  funext i
  have H:=unsort_correct hn P hP v c hY t ht0 ht1 i
  have he := hY t ht0 ht1
  change pairSort (P t) = _ at he
  rw [he] at H
  exact H

end
end CertifiedRobustness20.Geometry


-- === GSAffine.lean ===
namespace CertifiedRobustness20.Geometry
open scoped BigOperators
noncomputable section

def normalizedSlope {n:ℕ} (P:ℝ→Vec n) (t s:ℝ) : Vec n :=
  scaleVec (1/(nshape t-nshape s)) (difference (P t) (P s))

theorem slope_lift {n m:ℕ} (A:Affine n m) (P:ℝ→Vec n)
    (hP:PathUnit P) (v c:Vec m)
    (hY:∀ x,0≤x→x≤1→A.apply (P x)=fun i=>c i+nshape x*v i)
    (t s:ℝ) (ht0:0≤t) (ht1:t≤1) (hs0:0≤s) (hs1:s≤1)
    (hSat:(nshape t-nshape s)^2=(t-s)^2)
    (hk:nshape t-nshape s≠0) :
    sqNorm (normalizedSlope P t s)≤1 ∧ A.linear (normalizedSlope P t s)=v := by
  let k:=nshape t-nshape s
  have hk':k≠0:=hk
  have hlin:A.linear (difference (P t) (P s))=scaleVec k v:=by
    rw [A.linear_difference_apply,hY t ht0 ht1,hY s hs0 hs1]
    funext i
    dsimp [difference,scaleVec,k]
    ring
  constructor
  · unfold normalizedSlope
    rw [sqNorm_scale]
    calc
      _ ≤ (1/k)^2*(t-s)^2 := mul_le_mul_of_nonneg_left (hP t s) (sq_nonneg _)
      _ = 1 := by
        rw [←hSat]
        change (1/k)^2*k^2=1
        field_simp
  · unfold normalizedSlope
    rw [A.linear_scale,hlin]
    funext i
    change (1/k)*(k*v i)=v i
    field_simp

theorem saturated_step {n m:ℕ} (A:Affine n m) (hA:A.contractive .euclidean)
    (P:ℝ→Vec n) (hP:PathUnit P) (v c:Vec m) (hv:sqNorm v=1)
    (hY:∀ x,0≤x→x≤1→A.apply (P x)=fun i=>c i+nshape x*v i)
    (w:Vec n) (hw:sqNorm w≤1) (hW:A.linear w=v)
    (t s:ℝ) (ht0:0≤t) (ht1:t≤1) (hs0:0≤s) (hs1:s≤1)
    (hSat:(nshape t-nshape s)^2=(t-s)^2) :
    P t=fun i=>P s i+(nshape t-nshape s)*w i := by
  by_cases he:nshape t=nshape s
  · have hts:t=s:=by rw [he] at hSat; nlinarith [sq_nonneg (t-s)]
    subst t
    funext i
    ring
  · have hk:nshape t-nshape s≠0:=sub_ne_zero.mpr he
    obtain ⟨hu,hU⟩:=slope_lift A P hP v c hY t s ht0 ht1 hs0 hs1 hSat hk
    have hEq:A.linear (normalizedSlope P t s)=v:=hU
    have eq:=A.unit_lift_unique hA v (normalizedSlope P t s) w hv hu hw hEq hW
    funext i
    have H:=congrArg (fun z:Vec n=>z i) eq
    change (1/(nshape t-nshape s))*(P t i-P s i)=w i at H
    field_simp [hk] at H
    linarith

/-- A spectrally contractive affine layer cannot erase the saturated line
factorization. Its preimage has the same common scalar track. -/
theorem affine_track_back {n m:ℕ} (A:Affine n m) (hA:A.contractive .euclidean) (P:ℝ→Vec n)
    (hP:PathUnit P) (hT:Tracks (fun t=>A.apply (P t))) :
    Tracks P := by
  obtain ⟨v,c,hv,hY⟩:=hT
  let w:=normalizedSlope P (2/5) 0
  have hk:nshape (2/5)-nshape 0≠0:=by rw [nshape_a,nshape_zero]; norm_num
  obtain ⟨hw,hW⟩:=slope_lift A P hP v c hY (2/5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (nshape_left_sat (2/5) le_rfl) hk
  have hw':sqNorm w≤1:=hw
  have hW':A.linear w=v:=hW
  have hd:=A.sq_contractive hA w
  rw [hW',hv] at hd
  have hwunit:sqNorm w=1:=le_antisymm hw' hd
  have step (t s:ℝ) (ht0:0≤t) (ht1:t≤1) (hs0:0≤s) (hs1:s≤1)
      (hSat:(nshape t-nshape s)^2=(t-s)^2) :
      P t=fun i=>P s i+(nshape t-nshape s)*w i :=
    saturated_step A hA P hP v c hv hY w hw' hW' t s ht0 ht1 hs0 hs1 hSat
  have hea:P (2/5)=fun i=>P 0 i+nshape (2/5)*w i:=by
    have H:=step (2/5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (nshape_left_sat (2/5) le_rfl)
    rw [nshape_zero] at H
    simpa using H
  have heb:P (3/5)=fun i=>P 0 i+nshape (3/5)*w i:=by
    rw [step (3/5) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (nshape_middle_sat (3/5) (by norm_num) le_rfl)]
    rw [hea]
    funext i
    dsimp
    ring
  refine ⟨w,P 0,hwunit,?_⟩
  intro t ht0 ht1
  by_cases h:t≤2/5
  · have H:=step t 0 ht0 ht1 (by norm_num) (by norm_num) (nshape_left_sat t h)
    rw [nshape_zero] at H
    simpa using H
  · by_cases h2:t≤3/5
    · rw [step t (2/5) ht0 ht1 (by norm_num) (by norm_num) (nshape_middle_sat t (by linarith) h2)]
      rw [hea]
      funext i
      dsimp
      ring
    · rw [step t (3/5) ht0 ht1 (by norm_num) (by norm_num) (nshape_right_sat t (by linarith))]
      rw [heb]
      funext i
      dsimp
      ring

end
end CertifiedRobustness20.Geometry


-- === GSFinal.lean ===
namespace CertifiedRobustness20.Geometry
open scoped BigOperators
noncomputable section

/-- Every spectrally constrained GroupSort2 network preserves the
saturated line-factorization property backwards through its entire DAG
chain, with unrestricted internal widths and depth. -/
theorem network_track_back {d m:ℕ} (net:Network d m) (hC:net.certified .euclidean)
    (hOnly:net.only .groupSort) (P:ℝ→Vec d)
    (hU:PathUnit P) (hP:PathCont P)
    (hT:Tracks (fun t=>net.apply (P t))) : Tracks P := by
  induction net with
  | output A =>
    exact affine_track_back A hC P hU hT
  | @hidden d w m A s tail ih =>
    rcases hC with ⟨hA,hTail⟩
    rcases hOnly with ⟨hs,hEven,hOnlyTail⟩
    cases s with
    | relu => simp [Activation.kind] at hs
    | spline s => simp [Activation.kind] at hs
    | groupSort =>
      have hn:w%2=0:=hEven rfl
      let Q:ℝ→Vec w:=fun t=>A.apply (P t)
      have hQunit:PathUnit Q:=affine_path_unit A hA P hU
      have hQcont:PathCont Q:=affine_path_cont A P hP
      let R:ℝ→Vec w:=fun t=>pairSort (Q t)
      have hRunit:PathUnit R:=pair_path_unit hn Q hQunit
      have hRcont:PathCont R:=pair_path_cont hn Q hQcont
      have hTailTrack:Tracks (fun t=>tail.apply (R t)):=hT
      have hR:Tracks R:=ih hTail hOnlyTail R hRunit hRcont hTailTrack
      have hQ:Tracks Q:=pair_track_back hn Q hQcont hR
      exact affine_track_back A hA P hU hQ

def scalarPath (t:ℝ):Vec 1 := fun _=>t

theorem scalarPath_unit : PathUnit scalarPath := by
  intro t s
  simp [sqNorm,difference,scalarPath,Fin.sum_univ_one]

theorem scalarPath_cont : PathCont scalarPath := by
  intro i
  exact continuous_id

theorem scalarPath_not_tracks : ¬Tracks scalarPath := by
  rintro ⟨v,c,hv,h⟩
  have h1:=h (1/4) (by norm_num) (by norm_num)
  have h2:=h (11/20) (by norm_num) (by norm_num)
  have hf:nshape (1/4)=nshape (11/20):=by
    rw [nshape_left (1/4) (by norm_num),nshape_middle (11/20) (by norm_num) (by norm_num)]
    norm_num
  rw [hf,←h2] at h1
  have H:=congrArg (fun x:Vec 1=>x 0) h1
  change (1/4:ℝ)=11/20 at H
  norm_num at H

def scalarId : Affine 1 1 where
  weight:=fun _ _=>1
  bias:=fun _=>0

theorem scalarId_linear (x:Vec 1) : scalarId.linear x=x := by
  funext i
  have hi:i=0:=Subsingleton.elim _ _
  subst i
  simp [scalarId,Affine.linear,Fin.sum_univ_one]

theorem scalarId_apply (x:Vec 1) : scalarId.apply x=x := by
  funext i
  unfold Affine.apply
  rw [scalarId_linear]
  simp [scalarId]

theorem scalarId_contract : scalarId.contractive .euclidean := by
  intro x
  rw [scalarId_linear]

def nshapeSpline : Spline3 where
  leftKnot:=2/5
  rightKnot:=3/5
  valueAtLeft:=2/5
  leftSlope:=1
  middleSlope:= -1
  rightSlope:=1
  knotOrder:=by norm_num
  leftBound:=by norm_num
  middleBound:=by norm_num
  rightBound:=by norm_num

theorem nshapeSpline_apply (t:ℝ):nshapeSpline.apply t=nshape t := by
  unfold nshapeSpline Spline3.apply nshape
  by_cases h:t≤(2/5:ℝ) <;> by_cases h':t≤(3/5:ℝ) <;> simp [h,h'] <;> ring

def nshapeNet : Network 1 1 :=
  .hidden scalarId (.spline (fun _=>nshapeSpline)) (.output scalarId)

theorem nshapeNet_only : nshapeNet.only .spline := by
  simp [nshapeNet,Network.only,Activation.kind]

theorem nshapeNet_certified : nshapeNet.certified .euclidean := by
  exact ⟨scalarId_contract,scalarId_contract⟩

theorem nshapeNet_eval (t:ℝ) :
    nshapeNet.apply (scalarPath t)=scalarPath (nshape t) := by
  unfold nshapeNet Network.apply
  rw [scalarId_apply]
  change scalarId.apply ((Activation.spline (fun _ => nshapeSpline)).apply (scalarPath t)) = _
  rw [scalarId_apply]
  funext i
  change nshapeSpline.apply t=nshape t
  exact nshapeSpline_apply t

theorem solution : ¬ ExactSplineBySpectralGroupSort := by
  intro h
  obtain ⟨net,hOnly,hCert,hEq⟩:=h 1 1 (by decide) (by decide) nshapeNet nshapeNet_only nshapeNet_certified
  have hTrack:Tracks (fun t=>net.apply (scalarPath t)):=by
    refine ⟨fun _=>1,fun _=>0,?_ ,?_⟩
    · simp [sqNorm,Fin.sum_univ_one]
    · intro t ht0 ht1
      have hCube:Cube (scalarPath t):=by
        intro i
        change |t|≤1
        rw [abs_of_nonneg ht0]
        exact ht1
      change net.apply (scalarPath t) = _
      rw [hEq (scalarPath t) hCube,nshapeNet_eval]
      funext i
      simp [scalarPath]
  exact scalarPath_not_tracks (network_track_back net hCert hOnly scalarPath scalarPath_unit scalarPath_cont hTrack)

end
end CertifiedRobustness20.Geometry

theorem BR.solution : ¬ CertifiedRobustness20.Geometry.ExactSplineBySpectralGroupSort :=
  CertifiedRobustness20.Geometry.solution

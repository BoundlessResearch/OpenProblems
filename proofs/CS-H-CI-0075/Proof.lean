import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Boundless.Problems.Curated.CS_H_CI_0075

-- === Flattened from Solution.lean ===
namespace Boundless.Curated.CS_H_CI_0075
noncomputable section
open scoped BigOperators
open Finset
variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq X] [DecidableEq M]

def strF (x:X) (d:Atom X M) : ℝ := if d.1=x then 1 else 0
def medF (x:X) (m:M) (d:Atom X M) : ℝ := if d.1=x ∧ d.2.1=m then 1 else 0
def outF (x:X) (a:Bool) (m:M) (d:Atom X M) : ℝ := if d.1=x ∧ d.2.2 a m=true then 1 else 0
def jointF (x:X) (a:Bool) (m:M) (d:Atom X M) : ℝ :=
  if d.1=x ∧ d.2.1=m ∧ d.2.2 a m=true then 1 else 0

theorem med_dot (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) (x:X) (m:M) :
    dot p (medF x m)=z.weight x*z.q x m := hp.2 (.inr (.inl (x,m)))
theorem out_dot (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) (x:X) (a:Bool) (m:M) :
    dot p (outF x a m)=z.weight x*z.y x a m := hp.2 (.inr (.inr (x,a,m)))

theorem str_eq (x:X) (d:Atom X M) : strF x d=∑ m,medF x m d := by
  classical
  by_cases hx:d.1=x <;> simp [strF,medF,hx]

theorem str_dot (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) (x:X) :
    dot p (strF x)=z.weight x := by
  unfold dot
  simp_rw [str_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ m, dot p (medF x m))=_
  simp_rw [med_dot z p hp]
  rw [←Finset.mul_sum,z.norm,mul_one]

theorem natural_eq (d:Atom X M) :
    natural d=∑ x:X,∑ m:M,(jointF x true m d-jointF x false m d) := by
  classical
  simp only [jointF,ite_and,Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [natural,contrast]

theorem random_eq (q:X→M→ℝ) (d:Atom X M) :
    randomDraw q d=∑ x:X,∑ m:M,q x m*(outF x true m d-outF x false m d) := by
  classical
  unfold randomDraw contrast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases ht:d.2.2 true m=true <;> by_cases hf:d.2.2 false m=true <;>
    simp_all [outF] 

theorem natural_dot (p:Atom X M→ℝ) :
    dot p natural=∑ x:X,∑ m:M,(dot p (jointF x true m)-dot p (jointF x false m)) := by
  unfold dot
  simp_rw [natural_eq,Finset.mul_sum,mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_sub_distrib]

theorem random_dot (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) :
    dot p (randomDraw z.q)=substitute z := by
  unfold substitute
  unfold dot
  simp_rw [random_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have he : (∑ d:Atom X M,p d*(z.q x m*(outF x true m d-outF x false m d))) =
      z.q x m*((∑ d:Atom X M,p d*outF x true m d)-∑ d:Atom X M,p d*outF x false m d) := by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd;ring
  rw [he]
  change z.q x m*(dot p (outF x true m)-dot p (outF x false m))=_
  rw [out_dot z p hp,out_dot z p hp]

theorem edge_bounds (up:Bool) (q y:ℝ) (hq:0≤q∧q≤1) (hy:0≤y∧y≤1) :
    0≤edge up q y ∧ edge up q y≤q ∧ edge up q y≤y ∧ y-edge up q y≤1-q := by
  cases up
  · simp only [edge, Bool.false_eq_true,ite_false]
    constructor
    · exact le_max_left _ _
    constructor
    · exact max_le hq.1 (by linarith [hy.2])
    constructor
    · exact max_le hy.1 (by linarith [hq.2])
    · have := le_max_right (0:ℝ) (q+y-1);linarith
  · simp only [edge,if_true]
    exact ⟨le_min hq.1 hy.1,min_le_left _ _,min_le_right _ _,by
      by_cases h:q≤y
      · rw [min_eq_left h];linarith [hy.2]
      · rw [min_eq_right (le_of_not_ge h)];linarith [hq.2]⟩

theorem q_unit (z:Data X M) (x:X) (m:M) : 0≤z.q x m ∧ z.q x m≤1 := by
  refine ⟨z.prob x m,?_⟩
  rw [←z.norm x]
  exact Finset.single_le_sum (fun i _=>z.prob x i) (Finset.mem_univ m)

theorem target_bounds (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
  0≤target z s x a m ∧ target z s x a m≤z.q x m ∧ target z s x a m≤z.y x a m ∧
    z.y x a m-target z s x a m≤1-z.q x m :=
  edge_bounds _ _ _ (q_unit z x m) (z.unit x a m)

def condProb (z:Data X M) (s:Bool) (x:X) (k:M) (a:Bool) (m:M) : ℝ :=
  if k=m then target z s x a m/z.q x m
  else (z.y x a m-target z s x a m)/(1-z.q x m)

theorem cond_unit (z:Data X M) (s:Bool) (x:X) (k:M) (a:Bool) (m:M) :
    0≤condProb z s x k a m ∧ condProb z s x k a m≤1 := by
  have hq:=q_unit z x m
  have ht:=target_bounds z s x a m
  unfold condProb
  split
  · by_cases hz:z.q x m=0
    · simp [hz]
    · have hpos:0<z.q x m:=lt_of_le_of_ne hq.1 (Ne.symm hz)
      exact ⟨div_nonneg ht.1 hq.1,(div_le_one hpos).mpr ht.2.1⟩
  · by_cases hz:z.q x m=1
    · simp [hz]
    · have hpos:0<1-z.q x m:=by linarith [lt_of_le_of_ne hq.2 hz]
      exact ⟨div_nonneg (sub_nonneg.mpr ht.2.2.1) hpos.le,(div_le_one hpos).mpr ht.2.2.2⟩

theorem chosen_mass (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    z.q x m*condProb z s x m a m=target z s x a m := by
  have ht:=target_bounds z s x a m
  by_cases hz:z.q x m=0
  · have he:target z s x a m=0:=by linarith
    simp [hz,he]
  · simp [condProb, hz, mul_div_cancel₀]

theorem unchosen_mass (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    (1-z.q x m)*((z.y x a m-target z s x a m)/(1-z.q x m))= z.y x a m-target z s x a m := by
  have ht:=target_bounds z s x a m
  by_cases hz:z.q x m=1
  · have he:z.y x a m-target z s x a m=0:=by linarith
    simp [hz,he]
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hz))

theorem cond_total (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    ∑ k,z.q x k*condProb z s x k a m=z.y x a m := by
  classical
  rw [←Finset.sum_erase_add Finset.univ (fun k=>z.q x k*condProb z s x k a m) (Finset.mem_univ m),
    chosen_mass]
  have he:(∑ k∈Finset.univ.erase m,z.q x k*condProb z s x k a m)=
    (∑ k∈Finset.univ.erase m,z.q x k)*((z.y x a m-target z s x a m)/(1-z.q x m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    simp [condProb,Finset.ne_of_mem_erase hk]
  rw [he]
  have hm:=Finset.sum_erase_add Finset.univ (z.q x) (Finset.mem_univ m)
  rw [z.norm] at hm
  rw [show (∑ k∈Finset.univ.erase m,z.q x k)=1-z.q x m by linarith,unchosen_mass]
  ring

section Product
variable {J:Type} [Fintype J] [DecidableEq J]
def coin (u:ℝ) (b:Bool) : ℝ := if b then u else 1-u
def prodLaw (u:J→ℝ) (v:J→Bool) : ℝ := ∏ j, coin (u j) (v j)
theorem prod_sum_eq (f:J→Bool→ℝ) : (∑ v:J→Bool,∏ j,f j (v j))=∏ j, ∑ b:Bool,f j b := by
  classical
  simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ:Finset Bool) f

theorem prodLaw_total (u:J→ℝ) : ∑ v:J→Bool,prodLaw u v=1 := by
  unfold prodLaw
  rw [prod_sum_eq]
  simp [coin,Fintype.sum_bool]

theorem prodLaw_nonneg (u:J→ℝ) (h:∀ j,0≤u j ∧ u j≤1) (v:J→Bool) : 0≤prodLaw u v := by
  unfold prodLaw
  apply Finset.prod_nonneg
  intro j hj;cases v j <;> simp [coin,h j,sub_nonneg.mpr (h j).2]

theorem prodLaw_one (u:J→ℝ) (j:J) :
    ∑ v:J→Bool,prodLaw u v*(if v j then 1 else 0) = u j := by
  classical
  let f := fun i b=>coin (u i) b*(if i=j then if b then 1 else 0 else 1)
  have he:∀ v:J→Bool,(∏ i,f i (v i))=prodLaw u v*(if v j then 1 else 0) := by
    intro v
    unfold f prodLaw
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [←he]
  rw [prod_sum_eq]
  have hsum:∀ i, (∑ b:Bool,f i b)=if i=j then u j else 1:=by
    intro i;by_cases hi:i=j <;> simp [f,coin,Fintype.sum_bool,hi]
  simp_rw [hsum]
  simp
end Product

def tableLaw (u:Bool→M→ℝ) (v:Bool→M→Bool) : ℝ :=
  prodLaw (fun j:Bool×M=>u j.1 j.2) ((Equiv.curry Bool M Bool).symm v)

theorem table_total (u:Bool→M→ℝ) : ∑ v:Bool→M→Bool,tableLaw u v=1 := by
  classical
  rw [←prodLaw_total (fun j:Bool×M=>u j.1 j.2)]
  exact Fintype.sum_equiv (Equiv.curry Bool M Bool).symm _ _ (fun v=>rfl)

theorem table_nonneg (u:Bool→M→ℝ) (hu:∀ a m,0≤u a m ∧ u a m≤1) (v:Bool→M→Bool) :
    0≤tableLaw u v := prodLaw_nonneg _ (fun j=>hu j.1 j.2) _

theorem table_one (u:Bool→M→ℝ) (a:Bool) (m:M) :
    ∑ v:Bool→M→Bool,tableLaw u v*(if v a m then 1 else 0)=u a m := by
  classical
  rw [←prodLaw_one (fun j:Bool×M=>u j.1 j.2) (a,m)]
  exact Fintype.sum_equiv (Equiv.curry Bool M Bool).symm _ _ (fun v=>rfl)

def realize (z:Data X M) (s:Bool) (d:Atom X M) : ℝ :=
  z.weight d.1*z.q d.1 d.2.1*tableLaw (condProb z s d.1 d.2.1) d.2.2

theorem realize_nonneg (z:Data X M) (s:Bool) (d:Atom X M) : 0≤realize z s d :=
  mul_nonneg (mul_nonneg (z.positive d.1).le (z.prob d.1 d.2.1)) (table_nonneg _ (cond_unit z s d.1 d.2.1) _)

theorem realize_total (z:Data X M) (s:Bool) : ∑ d,realize z s d=1 := by
  classical
  simp only [Fintype.sum_prod_type,realize,←Finset.mul_sum,table_total,mul_one,z.norm,z.total]

theorem realize_med (z:Data X M) (s:Bool) (x:X) (m:M) :
    dot (realize z s) (medF x m)=z.weight x*z.q x m := by
  classical
  unfold dot
  simp only [Fintype.sum_prod_type,realize,medF]
  simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_irrel]
  simp [←Finset.mul_sum,table_total,mul_one]
  simp_rw [ite_and]
  simp

theorem realize_out (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    dot (realize z s) (outF x a m)=z.weight x*z.y x a m := by
  classical
  unfold dot
  simp only [Fintype.sum_prod_type,realize,outF]
  have he (x':X) (k:M) :
      (∑ v:Bool→M→Bool,z.weight x'*z.q x' k*tableLaw (condProb z s x' k) v*
        (if x'=x ∧ v a m=true then (1:ℝ) else 0)) =
      if x'=x then z.weight x'*z.q x' k*condProb z s x' k a m else 0 := by
    by_cases hx:x'=x
    · simp only [hx,true_and,ite_true]
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum,←Finset.mul_sum,table_one]
    · simp [hx]
  simp_rw [he]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [mul_assoc,←Finset.mul_sum,cond_total]

theorem realize_joint (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    dot (realize z s) (jointF x a m)=z.weight x*target z s x a m := by
  classical
  unfold dot
  simp only [Fintype.sum_prod_type,realize,jointF]
  have he (x':X) (k:M) :
      (∑ v:Bool→M→Bool,z.weight x'*z.q x' k*tableLaw (condProb z s x' k) v*
        (if x'=x ∧ k=m ∧ v a m=true then (1:ℝ) else 0)) =
      if x'=x ∧ k=m then z.weight x'*z.q x' k*condProb z s x' k a m else 0 := by
    by_cases hx:x'=x <;> by_cases hk:k=m
    · simp only [hx,hk,true_and,ite_true]
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum,←Finset.mul_sum,table_one]
    all_goals simp [hx,hk]
  simp_rw [he]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_assoc,chosen_mass]

theorem realize_consistent (z:Data X M) (s:Bool) : consistent z (realize z s) := by
  refine ⟨realize_nonneg z s,?_⟩
  intro i
  rcases i with _|p|p
  · simp [dot,feature,datum,realize_total]
  · rcases p with ⟨x,m⟩;exact realize_med z s x m
  · rcases p with ⟨x,a,m⟩;exact realize_out z s x a m

theorem realize_endpoint (z:Data X M) (s:Bool) : dot (realize z s) natural=endpoint z s := by
  rw [natural_dot]
  simp_rw [realize_joint]
  rfl


def sign (s a:Bool) : ℝ := if s=a then 1 else -1
def mc (up:Bool) (q y:ℝ) : ℝ :=
  if up then if q≤y then 1 else 0 else if q+y≤1 then 0 else -1
def yc (up:Bool) (q y:ℝ) : ℝ :=
  if up then if q≤y then 0 else 1 else if q+y≤1 then 0 else -1
def sc (up:Bool) (q y:ℝ) : ℝ :=
  if up then 0 else if q+y≤1 then 0 else 1

theorem local_cost (s a:Bool) (q y:ℝ) :
    mc (decide (s=a)) q y*q+yc (decide (s=a)) q y*y+sc (decide (s=a)) q y =
    sign s a*edge (decide (s=a)) q y := by
  by_cases he:s=a
  · by_cases h:q≤y
    · simp [mc,yc,sc,sign,edge,he,h,min_eq_left h]
    · have hh:y≤q:=le_of_not_ge h
      simp [mc,yc,sc,sign,edge,he,h,min_eq_right hh]
  · by_cases h:q+y≤1
    · have hh:q+y-1≤0:=by linarith
      simp [mc,yc,sc,sign,edge,he,h,max_eq_left hh]
    · have hh:0≤q+y-1:=by linarith
      simp [mc,yc,sc,sign,edge,he,h,max_eq_right hh] <;> ring

theorem local_majorant (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) (d:Atom X M) :
    sign s a*(jointF x a m d-z.q x m*outF x a m d) ≤
      mc (decide (s=a)) (z.q x m) (z.y x a m)*medF x m d+
      (yc (decide (s=a)) (z.q x m) (z.y x a m)-sign s a*z.q x m)*outF x a m d+
      sc (decide (s=a)) (z.q x m) (z.y x a m)*strF x d := by
  classical
  by_cases hx:d.1=x
  · by_cases hm:d.2.1=m <;> by_cases hy:d.2.2 a m=true <;> by_cases hs:s=a <;>
      by_cases hq:z.q x m≤z.y x a m <;> by_cases hl:z.q x m+z.y x a m≤1 <;>
      simp [jointF,medF,outF,strF,mc,yc,sc,sign,hx,hm,hy,hs,hq,hl] <;> linarith
  · simp [jointF,medF,outF,strF,hx]

section DotLinear
variable {J K:Type} [Fintype J] [Fintype K] [DecidableEq J]
def basis (j:J) (k:J) : ℝ := if k=j then 1 else 0
theorem basis_dot (j:J) (f:J→ℝ) : dot (basis j) f=f j := by
  classical
  simp [dot,basis, ite_mul]
theorem dot_add_left (f g h:J→ℝ) : dot (fun i=>f i+g i) h=dot f h+dot g h := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_scale (c:ℝ) (f g:J→ℝ) : dot (fun i=>c*f i) g=c*dot f g := by
  simp [dot,mul_assoc,Finset.mul_sum]
theorem dot_sum_left (f:K→J→ℝ) (g:J→ℝ) : dot (fun i=>∑ k,f k i) g=∑ k,dot (f k) g := by
  unfold dot
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm
end DotLinear

def mIndex (x:X) (m:M) : Moment X M := .inr (.inl (x,m))
def yIndex (x:X) (a:Bool) (m:M) : Moment X M := .inr (.inr (x,a,m))
def strCoeff (x:X) (i:Moment X M) : ℝ := ∑ m:M,basis (mIndex x m) i

theorem strCoeff_feature (x:X) (d:Atom X M) :
    dot (strCoeff x) (fun i=>feature i d)=strF x d := by
  unfold strCoeff
  rw [dot_sum_left]
  simp_rw [basis_dot]
  exact (str_eq x d).symm
theorem strCoeff_data (z:Data X M) (x:X) :
    dot (strCoeff (M:=M) x) (datum z)=z.weight x := by
  unfold strCoeff
  rw [dot_sum_left]
  simp_rw [basis_dot]
  change ∑ m,z.weight x*z.q x m=_
  rw [←Finset.mul_sum,z.norm,mul_one]

def locCoeff (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) (i:Moment X M) :=
  mc (decide (s=a)) (z.q x m) (z.y x a m)*basis (mIndex x m) i+
    (yc (decide (s=a)) (z.q x m) (z.y x a m)-sign s a*z.q x m)*basis (yIndex x a m) i+
    sc (decide (s=a)) (z.q x m) (z.y x a m)*strCoeff x i

def coeff (z:Data X M) (s:Bool) (i:Moment X M) := ∑ x:X,∑ a:Bool,∑ m:M,locCoeff z s x a m i

theorem loc_feature (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) (d:Atom X M) :
    sign s a*(jointF x a m d-z.q x m*outF x a m d) ≤
      dot (locCoeff z s x a m) (fun i=>feature i d) := by
  unfold locCoeff
  rw [dot_add_left,dot_add_left,dot_scale,dot_scale,dot_scale,basis_dot,basis_dot,strCoeff_feature]
  exact local_majorant z s x a m d

theorem loc_data (z:Data X M) (s:Bool) (x:X) (a:Bool) (m:M) :
    dot (locCoeff z s x a m) (datum z)=
      z.weight x*(sign s a*(target z s x a m-z.q x m*z.y x a m)) := by
  unfold locCoeff
  rw [dot_add_left,dot_add_left,dot_scale,dot_scale,dot_scale,basis_dot,basis_dot,strCoeff_data]
  change _=z.weight x*(sign s a*(edge (decide (s=a)) (z.q x m) (z.y x a m)-z.q x m*z.y x a m))
  have hl:=local_cost s a (z.q x m) (z.y x a m)
  change mc _ _ _*(z.weight x*z.q x m)+(yc _ _ _-sign s a*z.q x m)*(z.weight x*z.y x a m)+sc _ _ _*z.weight x=_
  calc
    _=z.weight x*((mc (decide (s=a)) (z.q x m) (z.y x a m)*z.q x m+
      yc (decide (s=a)) (z.q x m) (z.y x a m)*z.y x a m+
      sc (decide (s=a)) (z.q x m) (z.y x a m))-sign s a*z.q x m*z.y x a m):=by ring
    _=_:=by rw [hl];ring

-- Exchange the two-element treatment sum using the distribution of finite sums.
theorem signed_sum (z:Data X M) (s:Bool) (d:Atom X M) :
    (∑ x:X,∑ a:Bool,∑ m:M,sign s a*(jointF x a m d-z.q x m*outF x a m d)) =
    if s then discrepancy z.q d else -discrepancy z.q d := by
  unfold discrepancy
  rw [natural_eq,random_eq]
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Fintype.sum_bool]
    simp [sign];ring
  · simp only [ite_true]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Fintype.sum_bool]
    simp [sign];ring

def val (z:Data X M) (s:Bool) : ℝ :=
  if s then endpoint z true-substitute z else substitute z-endpoint z false

theorem coeff_feature (z:Data X M) (s:Bool) (d:Atom X M) :
    (if s then discrepancy z.q d else -discrepancy z.q d)≤dot (coeff z s) (fun i=>feature i d) := by
  rw [←signed_sum z s d]
  unfold coeff
  simp_rw [dot_sum_left]
  exact Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun m _=>loc_feature z s x a m d

theorem coeff_cost (z:Data X M) (s:Bool) : dot (coeff z s) (datum z)=val z s := by
  unfold coeff
  simp_rw [dot_sum_left,loc_data]
  unfold val endpoint substitute
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x hx <;>
    rw [Finset.sum_comm,←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro m hm <;>
    rw [Fintype.sum_bool] <;> simp [sign] <;> ring

def dual (c:Moment X M→ℝ) (i:Bool × Moment X M) : ℝ :=
  if i.1 then max (c i.2) 0 else max (-c i.2) 0
theorem dual_nonneg (c:Moment X M→ℝ) (i:Bool × Moment X M) : 0≤dual c i := by
  unfold dual;split <;> exact le_max_right _ _

theorem max_split (r:ℝ) : max r 0-max (-r) 0=r := by
  by_cases h:0≤r
  · rw [max_eq_left h,max_eq_right (by linarith)];ring
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith)];ring
theorem dual_dot (c f:Moment X M→ℝ) :
    ∑ i:Bool × Moment X M,dual c i*(if i.1 then f i.2 else -f i.2)=dot c f := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [dual, Bool.false_eq_true,ite_false,ite_true]
  rw [←Finset.sum_add_distrib]
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  have h:=max_split (c i)
  calc
    _=(max (c i) 0-max (-c i) 0)*f i:=by ring
    _=_:=by rw [h]

theorem dual_exact (z:Data X M) (s:Bool) :
    (∀ i,0≤dual (coeff z s) i) ∧
    (∀ d,(if s then discrepancy z.q d else -discrepancy z.q d)≤
      ∑ i,rows i d*dual (coeff z s) i) ∧
    dot (dual (coeff z s)) (levels z)=val z s := by
  refine ⟨dual_nonneg _,?_,?_⟩
  · intro d
    simp_rw [mul_comm (rows _ d)]
    rw [show (∑ i,dual (coeff z s) i*rows i d)=dot (coeff z s) (fun j=>feature j d) from by simpa only [rows] using dual_dot (coeff z s) (fun j=>feature j d)]
    exact coeff_feature z s d
  · rw [dot,show (∑ i,dual (coeff z s) i*levels z i)=dot (coeff z s) (datum z) from dual_dot _ _, coeff_cost]

theorem signed_dot (z:Data X M) (p:Atom X M→ℝ) (s:Bool) :
    dot p (fun d=>if s then discrepancy z.q d else -discrepancy z.q d)=
      if s then dot p natural-dot p (randomDraw z.q) else dot p (randomDraw z.q)-dot p natural := by
  cases s <;> simp [dot,discrepancy,mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib] <;> ring

theorem weak_dual (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) (s:Bool)
    (v:Bool×Moment X M→ℝ)
    (hmajor:∀ d,(if s then discrepancy z.q d else -discrepancy z.q d)≤∑ i,rows i d*v i) :
    dot p (fun d=>if s then discrepancy z.q d else -discrepancy z.q d)≤ dot v (levels z) := by
  calc
    _≤ ∑ d,p d*(∑ i,rows i d*v i):=Finset.sum_le_sum fun d _=>mul_le_mul_of_nonneg_left (hmajor d) (hp.1 d)
    _=dot v (levels z):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      unfold dot
      apply Finset.sum_congr rfl
      intro i hi
      have hrow: ∑ d,p d*rows i d=levels z i:=by
        rcases i with ⟨b,j⟩
        cases b
        · simp only [rows,levels,Bool.false_eq_true,ite_false,mul_neg,Finset.sum_neg_distrib]
          change -dot p (feature j) = -datum z j
          rw [hp.2]
        · exact hp.2 j
      rw [←hrow,mul_comm,Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _=>by ring

theorem signed_bound (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) (s:Bool) :
    (if s then dot p natural-substitute z else substitute z-dot p natural)≤val z s := by
  obtain ⟨hn,hmajor,hcost⟩:=dual_exact z s
  have h:=weak_dual z p hp s _ hmajor
  rwa [hcost,signed_dot,random_dot z p hp] at h

theorem endpoint_bound (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) :
    endpoint z false≤dot p natural ∧ dot p natural≤endpoint z true := by
  have hlo:=signed_bound z p hp false
  have hhi:=signed_bound z p hp true
  simp only [val,Bool.false_eq_true,ite_false,ite_true] at hlo hhi
  exact ⟨by linarith,by linarith⟩

theorem gap_bound (z:Data X M) (p:Atom X M→ℝ) (hp:consistent z p) :
    gap z p≤price z := by
  have hb:=endpoint_bound z p hp
  rw [gap,random_dot z p hp,abs_le]
  unfold price
  constructor
  · have h:=le_max_left (substitute z-endpoint z false) (endpoint z true-substitute z);linarith [hb.1]
  · have h:=le_max_right (substitute z-endpoint z false) (endpoint z true-substitute z);linarith [hb.2]

theorem greatest_gap (z:Data X M) :
    IsGreatest {r | ∃ p,consistent z p ∧ gap z p=r} (price z) := by
  refine ⟨?_,?_⟩
  · by_cases h:substitute z-endpoint z false≤endpoint z true-substitute z
    · let p:=realize z true
      have hp:=realize_consistent z true
      have hg:=gap_bound z p hp
      have hr:gap z p=|endpoint z true-substitute z|:=by rw [gap,random_dot z p hp,realize_endpoint]
      refine ⟨p,hp,le_antisymm hg ?_⟩
      rw [hr,price,max_eq_right h]
      exact le_abs_self _
    · let p:=realize z false
      have hp:=realize_consistent z false
      have hg:=gap_bound z p hp
      have hr:gap z p=|endpoint z false-substitute z|:=by rw [gap,random_dot z p hp,realize_endpoint]
      refine ⟨p,hp,le_antisymm hg ?_⟩
      rw [hr,price,max_eq_left (le_of_not_ge h)]
      simpa [abs_neg] using neg_le_abs (endpoint z false-substitute z)
  · rintro r ⟨p,hp,rfl⟩
    exact gap_bound z p hp

theorem uniform_certificate (z:Data X M) (ε:ℝ) (hε:0≤ε) :
    ((∀ p,consistent z p→gap z p≤ε) ↔
     ∀ s:Bool,∃ v:Bool×Moment X M→ℝ,(∀ i,0≤v i) ∧
       (∀ d,(if s then discrepancy z.q d else -discrepancy z.q d)≤∑ i,rows i d*v i) ∧
       dot v (levels z)≤ε) := by
  constructor
  · intro h s
    obtain ⟨hn,hm,hc⟩:=dual_exact z s
    refine ⟨_,hn,hm,?_⟩
    rw [hc]
    let p:=realize z s
    have hp:=realize_consistent z s
    have he:=h p hp
    rw [gap,random_dot z p hp,realize_endpoint] at he
    cases s
    · simp only [val,Bool.false_eq_true,ite_false]
      have hl:=neg_le_abs (endpoint z false-substitute z)
      linarith
    · simp only [val,ite_true]
      exact (le_abs_self _).trans he
  · intro h p hp
    obtain ⟨v0,_,hm0,hc0⟩:=h false
    obtain ⟨v1,_,hm1,hc1⟩:=h true
    have hlo:= (weak_dual z p hp false v0 hm0).trans hc0
    have hhi:= (weak_dual z p hp true v1 hm1).trans hc1
    rw [signed_dot,random_dot z p hp] at hlo hhi
    simp only [Bool.false_eq_true,ite_false,ite_true] at hlo hhi
    rw [gap,random_dot z p hp,abs_le]
    exact ⟨by linarith,hhi⟩

theorem solution : OpenProblem := by
  intro X M _ _ _ _ z
  refine ⟨fun p hp=>random_dot z p hp,⟨fun p hp=>endpoint_bound z p hp,?_⟩,greatest_gap z,?_⟩
  · intro s
    exact ⟨realize z s,realize_consistent z s,realize_endpoint z s⟩
  · exact uniform_certificate z

#print axioms solution
end
end Boundless.Curated.CS_H_CI_0075

namespace BR
theorem solution : Boundless.Curated.CS_H_CI_0075.OpenProblem :=
  Boundless.Curated.CS_H_CI_0075.solution
#print axioms solution
end BR

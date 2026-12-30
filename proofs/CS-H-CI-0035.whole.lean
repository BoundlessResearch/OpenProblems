import Boundless.Problems.Curated.CS_H_CI_0035
/- CS-H-CI-0035. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0035
open Finset
variable {I : Type} [Fintype I]

variable {n : ℕ} {p r d : I → ℝ}

theorem tune (hv : valid p r) (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ admissible n p (direction r t) ∧
      (n*energy p (direction r t) = 1 ∨ mass p r (direction r t) = 1) := by
  let b := ∑ i, (r i)⁻¹
  have pos (i : I) := inv_nonneg.mpr (hv.2.1 i)
  have hb : 0 ≤ b := sum_nonneg fun i _ => pos i
  have sat : mass p r (direction r b) = 1 := by
    apply Eq.trans _ hv.2.2
    apply sum_congr rfl
    intro i _
    rcases (hv.2.1 i).eq_or_lt with h|h
    · rw [← h,mul_zero,zero_mul]
    have v : (r i)⁻¹ ≤ b := single_le_sum (f:=fun j => (r j)⁻¹)
      (fun j _ => pos j) (mem_univ i)
    have u := mul_le_mul_of_nonneg_right v h.le
    rw [inv_mul_cancel₀ h.ne'] at u
    simp [direction,min_eq_left u]
  have ok (t : ℝ) (ht : 0 ≤ t) (i : I) : direction r t i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg ht (hv.2.1 i)),min_le_left _ _⟩
  let f := fun t => (n:ℝ)*energy p (direction r t)
  by_cases h : f b ≤ 1
  · exact ⟨b,hb,⟨ok b hb,h⟩,Or.inr sat⟩
  have c : Continuous f := by
    unfold f energy direction
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    have v : Continuous (fun t : ℝ => min 1 (t*r i)) := continuous_const.min (continuous_id.mul continuous_const)
    exact (continuous_const (y:=p i)).mul (v.pow 2)
  have k : (1:ℝ) ∈ Set.Icc (f 0) (f b) := ⟨by simp [f,energy,direction],(not_le.mp h).le⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hb c.continuousOn k
  exact ⟨t,ht.1,⟨ok t ht.1,e.le⟩,Or.inl e⟩

theorem balance (hv : valid p r) {t : ℝ} (ht : 0 ≤ t)
    (hd : d = direction r t) (ha : admissible n p d)
    (he : n*energy p d = 1 ∨ mass p r d = 1) :
    energy p (trim r d) ≤ n*(mass p r d)^2 := by
  rcases he with h|h
  · have k : energy p d ≤ t*mass p r d := by
      unfold energy mass
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have u : d i ≤ t*r i := by rw [hd]; exact min_le_right _ _
      linarith [mul_le_mul_of_nonneg_left u (mul_nonneg (hv.1.1 i) (ha.1 i).1)]
    have j : 1 ≤ t*(n*mass p r d) := by
      linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) n)]
    have hp : 0 < t := ht.lt_of_ne (by intro e; rw [← e,zero_mul] at j; norm_num at j)
    have u (i : I) : trim r d i ≤ n*mass p r d*d i := by
      apply le_of_mul_le_mul_left _ hp
      apply le_trans _ (show d i ≤ t*((n:ℝ)*mass p r d*d i) by
        linarith [mul_le_mul_of_nonneg_right j (ha.1 i).1])
      unfold trim
      rcases le_total 1 (t*r i) with a|a
      · simp [hd,direction,min_eq_left a]
      rw [show d i = t*r i by rw [hd]; exact min_eq_right a]
      nlinarith [sq_nonneg (t*r i)]
    have v : energy p (trim r d) ≤ ((n:ℝ)*mass p r d)^2*energy p d := by
      unfold energy
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (hv.2.1 i)
        (sub_nonneg.mpr (ha.1 i).2)) (u i) 2) (hv.1.1 i)
    apply v.trans
    exact le_of_eq (by linear_combination (n:ℝ)*(mass p r d)^2*h)
  · have e : ∑ i, p i*trim r d i = 0 := by
      simp only [trim,mul_sub,mul_one,← mul_assoc,sum_sub_distrib,hv.2.2,mass] at *
      linarith
    have z (i : I) : p i*trim r d i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hv.1.1 j)
        (show 0 ≤ trim r d j from mul_nonneg (hv.2.1 j) (sub_nonneg.mpr (ha.1 j).2)))).mp e i (mem_univ _)
    simp only [energy,sq,← mul_assoc,z,zero_mul,sum_const_zero]
    rw [h,mul_one,mul_one]; exact Nat.cast_nonneg _

theorem subgroup (hv : valid p r) {a : ℝ} (ha : 0 < a)
    (hr : ∀ i, r i = 0 ∨ r i = 1/a) (hn : 0 < (n:ℝ)) :
    ∃ d, tuned n p r d ∧ (mass p r d)^2 = min 1 (1/(n*a)) := by
  let m := min 1 (1/(n*a))
  let u := Real.sqrt m
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have hsq : u^2 = m := Real.sq_sqrt hm
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have ub : u ≤ 1 := by nlinarith [show m ≤ 1 from min_le_left _ _]
  let d := direction r (a*u)
  have val (i : I) : d i = a*r i*u := by
    unfold d direction
    rcases hr i with h|h
    · simp [h]
    rw [h,show a*u*(1/a) = u by field_simp,show a*(1/a) = 1 by field_simp,min_eq_right ub,one_mul]
  have md : mass p r d = u := by
    have e (i : I) : p i*r i*d i = p i*r i*u := by
      rw [val]
      rcases hr i with h|h
      · simp [h]
      rw [h,show a*(1/a) = 1 by field_simp,one_mul]
    simp only [mass,e,← sum_mul,hv.2.2,one_mul]
  have ed : energy p d = a*m := by
    have e (i : I) : p i*(d i)^2 = p i*r i*(a*m) := by
      rw [val]
      rcases hr i with h|h
      · simp [h]
      rw [h,show a*(1/a) = 1 by field_simp,one_mul,hsq]
      field_simp
    simp only [energy,e,← sum_mul,hv.2.2,one_mul]
  have ad : admissible n p d := by
    refine ⟨fun i => ⟨le_min zero_le_one (mul_nonneg (mul_nonneg ha.le hu) (hv.2.1 i)),
      min_le_left _ _⟩,?_⟩
    rw [ed]
    linarith [(le_div_iff₀ (mul_pos hn ha)).mp (show m ≤ 1/(n*a) from min_le_right _ _)]
  refine ⟨d,⟨ad,balance hv (mul_nonneg ha.le hu) rfl ad ?_⟩,by rw [md,hsq]⟩
  rcases le_total 1 (1/(n*a)) with h|h
  · right
    rw [md]
    unfold u m
    rw [min_eq_left h,Real.sqrt_one]
  left
  rw [ed]
  unfold m
  rw [min_eq_right h]
  field_simp
variable {S : Type} [Fintype S]

theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm

theorem control (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ,mul_assoc]
    apply le_trans _ ih
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg x)]) (by positivity)

theorem jointOverlap (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : ∑ s, p s * g s ^ 2 ≤ 5/4) :
    3/4 ≤ ∑ s, min (p s) (p s * g s) := by
  have h (s : S) :
      3/2 * (p s*g s) - p s / 8 - (p s*g s^2)/2 ≤ min (p s) (p s*g s) := by
    exact le_min (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 3/2))])
      (by linarith [mul_nonneg (hp s) (sq_nonneg (g s - 1/2))])
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sg]
  simp only [div_eq_mul_inv, ← sum_mul, sp]
  linarith

theorem productOverlap (n : ℕ) (p g : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (sp : ∑ s, p s = 1) (sg : ∑ s, p s * g s = 1)
    (sq : (n:ℝ)*((∑ s, p s*g s^2)-1) ≤ 1/16) :
    3/4 ≤ ∑ x, min (iid n p x) (iid n (fun s => p s*g s) x) := by
  have mul (x : Fin n → S) : iid n (fun s => p s*g s) x = iid n p x * iid n g x :=
    prod_mul_distrib
  simp only [mul]
  refine jointOverlap _ _ (fun x => prod_nonneg fun i _ => hp _) (by rw [total,sp,one_pow]) ?_ ?_
  · simp only [← mul]
    rw [total,sg,one_pow]
  have e (x : Fin n → S) : iid n p x * iid n g x ^ 2 =
      iid n (fun s => p s*g s^2) x := by simp only [iid,prod_mul_distrib,prod_pow]
  simp only [e]
  rw [total]
  let a := ∑ s, p s*g s^2
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  change a^n ≤ 5/4
  rcases le_total a 1 with h|h
  · linarith [show a^n ≤ 1 from pow_le_one₀ ha h]
  have z := control (a-1) (sub_nonneg.mpr h) n
  rw [show 1+(a-1)=a by ring] at z
  change (n:ℝ)*(a-1) ≤ 1/16 at sq
  linarith [mul_le_mul_of_nonneg_left sq (pow_nonneg ha n)]

def mean (ν f : S → ℝ) := ∑ x, ν x * f x
theorem moment (p z : S → ℝ) (sp : ∑ i, p i = 1) (sz : ∑ i, p i*z i = 0) (n : ℕ) :
    ∑ s, iid n p s * (∑ i, z (s i))^2 = (n:ℝ)*∑ i, p i*z i^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F := fun s : Fin (n+1) → S => iid (n+1) p s * (∑ i, z (s i))^2
    have e (x : S) (s : Fin n → S) :
        F (Fin.cons x s) = iid n p s * (p x*z x^2) +
        (2*iid n p s*(∑ i, z (s i))) * (p x*z x) + iid n p s * (∑ i, z (s i))^2 * p x := by
      unfold F iid
      rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    change ∑ s, F s = _
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp F,Fintype.sum_prod_type,sum_comm]
    change ∑ s : Fin n → S, ∑ x : S, F (Fin.cons x s) = _
    simp only [e,sum_add_distrib,← mul_sum,sz,sp,mul_zero,add_zero,mul_one]
    rw [← sum_mul,total,sp,one_pow,ih,Nat.cast_succ]
    ring

theorem variance (p z : S → ℝ) (sp : ∑ i, p i = 1) (n : ℕ) :
    ∑ s, iid n p s * ((∑ i, z (s i)) - n * mean p z)^2 ≤ (n:ℝ)*∑ i, p i*z i^2 := by
  let m := mean p z
  have cm : ∑ i, p i*(z i-m) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sp,one_mul,m,mean,sub_self]
  have a := moment p (fun i => z i-m) sp cm n
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b (i : S) : p i*(z i-m)^2 = p i*z i^2 - 2*m*(p i*z i) + p i*m^2 := by ring
  simp only [b,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sp]
  unfold m mean
  nlinarith [sq_nonneg (∑ i, p i*z i)]

variable {m : Response I}
theorem lawProb (hp : prob p) (hm : allowed m) : prob (law p m) := by
  constructor
  · intro o
    unfold law
    apply mul_nonneg (div_nonneg (hp.1 _) (by norm_num))
    split
    · exact (hm _ _).1
    exact sub_nonneg.mpr (hm _ _).2
  apply Eq.trans _ hp.2
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [Fintype.sum_prod_type,law]
  ring

theorem moments (p r d : I → ℝ) (m : Response I) :
    mean (law p m) (score r d) = target p (trim r d) m ∧
    (∑ i, law p m i * (score r d i)^2) = energy p (trim r d) := by
  constructor <;> simp only [mean,target,energy,Fintype.sum_prod_type] <;>
    apply sum_congr rfl <;> intro i _ <;> simp [law,score] <;> ring

theorem bias (hv : valid p r) (hm : allowed m) (ha : admissible n p d) :
    |target p (trim r d) m-target p r m| ≤ mass p r d := by
  unfold target mass
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have a : 0 ≤ p i*r i*d i := mul_nonneg (mul_nonneg (hv.1.1 i) (hv.2.1 i)) (ha.1 i).1
  have b : |m i false-m i true| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hm i false).1,(hm i true).2],by linarith [(hm i false).2,(hm i true).1]⟩
  unfold trim
  apply le_trans _ (mul_le_of_le_one_right a b)
  rw [← abs_of_nonneg a,← abs_mul]
  exact le_of_eq (congrArg abs (by ring))

theorem upper (hn : 0 < (n:ℝ)) (hv : valid p r) (hd : admissible n p d) {M : ℝ}
    (he : energy p (trim r d) ≤ n*M^2) (hb : mass p r d ≤ M) (hm : allowed m) :
    risk n p r m (estimator n r d) ≤ 4*M^2 := by
  have h := lawProb hv.1 hm
  have v := variance (law p m) (score r d) h.2 n
  obtain ⟨e,f⟩ := moments p r d m
  rw [e,f] at v
  let a := target p (trim r d) m
  let b := target p r m
  let w := iid n (law p m)
  have c : ∑ x, w x*(estimator n r d x-a)^2 ≤ M^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    rw [mul_sum]
    have eq (x : Fin n → Obs I) : (n:ℝ)^2*(w x*(estimator n r d x-a)^2) =
        w x*((∑ j, score r d (x j)) - (n:ℝ)*a)^2 := by
      unfold estimator
      field_simp
    simp_rw [eq]
    exact v.trans (by linarith [mul_le_mul_of_nonneg_left he hn.le])
  have k : (a-b)^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((bias hv hm hd).trans hb) 2
  have u (x : Fin n → Obs I) : w x*(estimator n r d x-b)^2 ≤
      2*(w x*(estimator n r d x-a)^2) + w x*(2*(a-b)^2) := by
    have j : 0 ≤ w x := prod_nonneg fun _ _ => h.1 _
    linarith [mul_nonneg j (sq_nonneg (estimator n r d x-2*a+b))]
  apply (sum_le_sum (s:=univ) (fun x _ => u x)).trans
  have sw : ∑ x, w x = 1 := by unfold w; rw [total,h.2,one_pow]
  rw [sum_add_distrib,← mul_sum,← sum_mul,sw]
  linarith

theorem lower (hv : valid p r) (ha : admissible n p d)
    (T : (Fin n → Obs I) → ℝ) {R : ℝ} (hr : ∀ m, allowed m → risk n p r m T ≤ R) :
    3*(mass p r d)^2 ≤ 256*R := by
  let a : Response I := fun _ _ => 1/2
  let b : Response I := fun i k => if k then 1/2+d i/8 else 1/2-d i/8
  let g : Obs I → ℝ := fun o => if o.2.1 = o.2.2 then 1+d o.1/4 else 1-d o.1/4
  have aa : allowed a := by intro i k; norm_num [a]
  have ab : allowed b := by
    intro i k
    cases k <;> simp [b] <;> constructor <;> linarith [(ha.1 i).1,(ha.1 i).2]
  have pa := lawProb hv.1 aa
  have pb := lawProb hv.1 ab
  have eq : (fun o => law p a o*g o) = law p b := by
    funext ⟨i,j,k⟩
    cases j <;> cases k <;> simp [law,a,b,g] <;> ring
  have sq : (∑ o, law p a o*(g o)^2) = 1 + (1/16)*energy p d := by
    have e : (∑ o, law p a o*(g o)^2) = ∑ i, (p i + (1/16)*(p i*(d i)^2)) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      simp [Fintype.sum_prod_type,law,a,g]
      ring
    rw [e,sum_add_distrib,← mul_sum,hv.1.2]
    rfl
  have v := productOverlap n (law p a) g pa.1 pa.2 (by rw [eq]; exact pb.2)
    (by rw [sq]; linarith [ha.2])
  rw [eq] at v
  have gap : target p r b-target p r a = mass p r d/4 := by
    unfold target mass
    rw [← sum_sub_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    simp [a,b]
    ring
  have u : 3/4*(target p r b-target p r a)^2 ≤ 2*(risk n p r a T + risk n p r b T) := by
    apply (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans
    unfold risk
    rw [sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro s _
    let A := iid n (law p a) s
    let B := iid n (law p b) s
    have hm : 0 ≤ min A B := le_min (prod_nonneg fun _ _ => pa.1 _)
      (prod_nonneg fun _ _ => pb.1 _)
    have e : (target p r b-target p r a)^2 ≤
        2*((T s-target p r a)^2+(T s-target p r b)^2) := by
      nlinarith [sq_nonneg (2*T s-target p r a-target p r b)]
    apply (mul_le_mul_of_nonneg_left e hm).trans
    change _ ≤ 2*(A*_+B*_)
    linarith [mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg (T s-target p r a)),
      mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg (T s-target p r b))]
  rw [gap] at u
  linarith [hr a aa,hr b ab]

theorem transfer (hn : 0 < (n:ℝ)) (hv : valid p r) (hd : tuned n p r d)
    {s : I → ℝ} (hs : valid p s) {L U : ℝ} (hl : 0 ≤ L) (_hu : 0 ≤ U)
    (h : ∀ i, L*r i ≤ s i ∧ s i ≤ U*r i) :
    (∀ m, allowed m → risk n p s m (estimator n s d) ≤ 4*(U*mass p r d)^2) ∧
    ∀ T R, (∀ m, allowed m → risk n p s m T ≤ R) → 3*(L*mass p r d)^2 ≤ 256*R := by
  have lo : L*mass p r d ≤ mass p s d := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (h i).1 (mul_nonneg (hv.1.1 i) (hd.1.1 i).1)]
  have hi : mass p s d ≤ U*mass p r d := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (h i).2 (mul_nonneg (hv.1.1 i) (hd.1.1 i).1)]
  have v : energy p (trim s d) ≤ U^2*energy p (trim r d) := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (hv.1.1 i)
    have k := sub_nonneg.mpr (hd.1.1 i).2
    apply pow_le_pow_left₀ (mul_nonneg (hs.2.1 i) k)
    unfold trim
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).2 k
  constructor
  · intro m hm
    exact upper hn hs hd.1 (v.trans (by
      linarith [mul_le_mul_of_nonneg_left hd.2 (sq_nonneg U)])) hi hm
  intro T R hr
  have k : 0 ≤ mass p r d := sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hv.1.1 i) (hv.2.1 i)) (hd.1.1 i).1
  linarith [pow_le_pow_left₀ (mul_nonneg hl k) lo 2,lower hs hd.1 T hr]


end Boundless.Curated.CS_H_CI_0035
open Boundless.Curated.CS_H_CI_0035 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0035.OpenProblem := by
  intro J _ n p r hn hv
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,ht,ha,he⟩ := tune hv n
    exact ⟨t,ht,ha,balance hv ht rfl ha he⟩
  · intro d hd
    exact ⟨fun _ hm => upper h hv hd.1 hd.2 le_rfl hm,
      fun T _ hr => lower hv hd.1 T hr,
      fun _ _ _ hs hl hu hc => transfer h hv hd hs hl hu hc⟩
  intro a ha hr
  obtain ⟨d,hd,e⟩ := subgroup hv ha hr h
  rw [← e]
  exact ⟨⟨estimator n r d,fun _ hm => upper h hv hd.1 hd.2 le_rfl hm⟩,
    fun T _ hT => lower hv hd.1 T hT⟩

#print axioms BR.solution

import Boundless.Problems.Curated.CS_H_CI_0073
/- CS-H-CI-0073. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0073
open Finset

theorem realize {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hu : x ≤ a+b) :
    ∃ u v, row a b x u v ∧ u+v = |x-a| := by
  rcases le_total a x with h|h
  · refine ⟨0,x-a,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    unfold row
    exact ⟨⟨le_rfl,ha,by linarith,by linarith,by ring⟩,by ring⟩
  refine ⟨a-x,0,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  exact ⟨⟨by linarith,by linarith,le_rfl,hb,by ring⟩,by ring⟩

theorem sharp {p : Law} {δ : ℝ} (hp : prob p) (θ : ℝ) :
    θ ∈ effects p δ ↔ design p δ ∧ θ ∈ Set.Icc (edge p δ false) (edge p δ true) := by
  have neg_min (a b : ℝ) : -min a b = max (-a) (-b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
    rw [min_eq_right h,max_eq_right (neg_le_neg h)]
  have s := hp.2
  simp [Fintype.sum_prod_type] at s
  have z := hp.1
  constructor
  · rintro ⟨x,u,v,w,l,⟨a,b,c,d,e⟩,⟨f,g,h,i,j⟩,k,m⟩
    refine ⟨⟨hp,abs_le.mpr (by constructor <;> linarith)⟩,?_⟩
    simp [edge,cap,agree,prevalence,neg_min] at *
    repeat' first | apply And.intro | linarith
  rintro ⟨⟨_,hb⟩,h⟩
  simp [edge,cap,agree,prevalence,neg_min] at h
  rw [abs_le] at hb
  let x := (θ + 2*prevalence p)/4
  obtain ⟨u,v,e,m⟩ := realize (z (true,true)) (z (true,false))
    (show 0 ≤ x by unfold x prevalence; linarith) (by unfold x prevalence; linarith)
  obtain ⟨w,l,f,k⟩ := realize (z (false,true)) (z (false,false))
    (show 0 ≤ 1/2-x by unfold x prevalence; linarith) (by unfold x prevalence; linarith)
  refine ⟨x,u,v,w,l,e,f,?_,by unfold x; ring⟩
  rw [add_assoc (u+v),m,k]
  unfold x prevalence
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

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

def emp {n : ℕ} (x : Fin n → Obs) (o : Obs) : ℝ :=
  (∑ i, if x i = o then (1:ℝ) else 0) / n

theorem empLaw {n : ℕ} (hn : 0 < (n:ℝ)) (x : Fin n → Obs) : prob (emp x) := by
  constructor
  · intro o
    unfold emp
    positivity
  unfold emp
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp [hn.ne']

theorem cell {n : ℕ} (hn : 0 < (n:ℝ)) {p : Law} (hp : prob p) (o : Obs) :
    ∑ x, iid n p x * (emp x o - p o)^2 ≤ p o / n := by
  let z := fun i : Obs => if i = o then (1:ℝ) else 0
  have v := variance p z hp.2 n
  have m : mean p z = p o := by simp [mean,z]
  have e : ∑ i, p i*z i^2 = p o := by simp [z]
  rw [e,m] at v
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [mul_sum]
  have eq (x : Fin n → Obs) : (n:ℝ)^2*(iid n p x*(emp x o-p o)^2) =
      iid n p x*((∑ i, z (x i)) - (n:ℝ)*p o)^2 := by
    unfold emp z
    field_simp
  simp_rw [eq]
  exact v.trans (by field_simp; exact le_rfl)

theorem extSq (a b c d : ℝ) (k : Bool) :
    ((if k then min a b else max a b) - (if k then min c d else max c d))^2 ≤
      (a-c)^2 + (b-d)^2 := by
  have e : (min a b - min c d)^2+(max a b - max c d)^2 ≤ (a-c)^2+(b-d)^2 := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
      rcases le_total c d with g|g
      · rw [min_eq_left g,max_eq_right g]
      rw [min_eq_right g,max_eq_left g]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
    rw [min_eq_right h,max_eq_left h]
    rcases le_total c d with g|g
    · rw [min_eq_left g,max_eq_right g]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
    rw [min_eq_right g,max_eq_left g,add_comm]
  cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    linarith [sq_nonneg (min a b - min c d),sq_nonneg (max a b - max c d)]

theorem testing {n : ℕ} {δ B : ℝ} (hg : uniform n δ B)
    (p q g : Law) (hp : design p δ) (hq : design q δ)
    (he : ∀ o, q o = p o * g o)
    (hs : (n:ℝ)*((∑ o, p o*g o^2)-1) ≤ 1/16) :
    3*(edge p δ true - edge q δ true)^2 ≤ 16*B := by
  obtain ⟨E,hE⟩ := hg
  have ov := productOverlap n p g hp.1.1 hp.1.2 (by simp_rw [← he]; exact hq.1.2) hs
  simp_rw [← he] at ov
  let a := edge p δ true
  let b := edge q δ true
  have pt (x : Fin n → Obs) : min (iid n p x) (iid n q x)*(a-b)^2 ≤
      2*(iid n p x*(E x true-a)^2)+2*(iid n q x*(E x true-b)^2) := by
    have nn : 0 ≤ min (iid n p x) (iid n q x) := le_min
      (prod_nonneg fun _ _ => hp.1.1 _) (prod_nonneg fun _ _ => hq.1.1 _)
    have le : (a-b)^2 ≤ 2*(E x true-a)^2 + 2*(E x true-b)^2 := by
      nlinarith [sq_nonneg (2*E x true-a-b)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    linarith [mul_le_mul_of_nonneg_right (min_le_left (iid n p x) (iid n q x)) (sq_nonneg (E x true-a)),
      mul_le_mul_of_nonneg_right (min_le_right (iid n p x) (iid n q x)) (sq_nonneg (E x true-b))]
  have w := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at w
  have l := hE p hp true
  have u := hE q hq true
  unfold risk at l u
  unfold a b at w
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (edge p δ true-edge q δ true))]


theorem step (p q : Law) (δ : ℝ) (k : Bool) :
    (edge p δ k - edge q δ k)^2 ≤ 24 * ∑ o, (p o - q o)^2 := by
  have c := extSq (2*prevalence p) (2-2*prevalence p)
    (2*prevalence q) (2-2*prevalence q) true
  change (cap p-cap q)^2 ≤ _ at c
  have a : (edge p δ k - edge q δ k)^2 ≤ (cap p-cap q)^2 + (agree p-agree q)^2 := by
    cases k
    · have h := extSq (-cap p) (agree p-2*δ) (-cap q) (agree q-2*δ) false
      simp [edge] at h ⊢
      linarith
    have h := extSq (cap p) (agree p+2*δ) (cap q) (agree q+2*δ) true
    simp [edge] at h ⊢
    linarith
  apply a.trans
  simp [Fintype.sum_prod_type,agree,prevalence] at c ⊢
  linarith [sq_nonneg (p (true,true)-q (true,true)-(p (true,false)-q (true,false))),
    sq_nonneg (p (false,true)-q (false,true)-(p (true,false)-q (true,false))),
    sq_nonneg (p (true,true)-q (true,true)),sq_nonneg (p (false,true)-q (false,true)),
    sq_nonneg (p (false,false)-q (false,false))]

theorem upper {n : ℕ} (hn : 0 < (n:ℝ)) (δ : ℝ) : uniform n δ (24/(n:ℝ)) := by
  refine ⟨fun x k => edge (emp x) δ k, fun p hp k => ?_⟩
  unfold risk
  apply (sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (step (emp x) p δ k)
    (show 0 ≤ iid n p x from prod_nonneg fun i _ => hp.1.1 _)).trans
  simp only [mul_left_comm (iid n p _) 24,← mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) fun o _ => cell hn hp.1 o
  simp only [div_eq_mul_inv,← sum_mul,hp.1.2,one_mul] at h
  simp only [← mul_sum,div_eq_mul_inv]
  linarith

def hard (t : ℝ) (o : Obs) : ℝ :=
  if o.2 then (if o.1 then 1/4+t else 1/4-t) else if o.1 then 0 else 1/2

theorem valid {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    design (hard t) δ := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨(_|_),(_|_)⟩ <;> simp [hard] <;> linarith
  · simp [Fintype.sum_prod_type,hard]; ring
  simp [hard,abs_le]
  constructor <;> linarith

theorem topEdge {δ t : ℝ} (hd : 0 ≤ δ) (hu : t ≤ 1/4) :
    edge (hard t) δ true = 1/2+2*t := by
  simp [edge,hard,cap,prevalence,agree]
  rw [min_eq_left (by linarith : 2*((4:ℝ)⁻¹+t) ≤ 2-2*((4:ℝ)⁻¹+t)),min_eq_left (by linarith)]
  ring

theorem lower {n : ℕ} {δ B : ℝ} (hg : uniform n δ B) (hn : 0 < (n:ℝ)) (hd : 0 ≤ δ) :
    1/(512*(n:ℝ)) ≤ B := by
  let t := Real.sqrt (1/(n:ℝ))/16
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t^2 = (1/(n:ℝ))/256 := by
    unfold t; rw [div_pow,Real.sq_sqrt (by positivity)]; norm_num
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  have hu : t ≤ 1/4 := by nlinarith [(div_le_one hn).mpr one]
  let g := fun o : Obs => if o.2 then (if o.1 then 1+4*t else 1-4*t) else 1
  have sq : ∑ o, hard 0 o * g o ^ 2 = 1+8*t^2 := by
    simp [Fintype.sum_prod_type,hard,g]
    ring
  have h := testing hg (hard 0) (hard t) g (valid hd le_rfl (by norm_num)) (valid hd ht hu)
    (by rintro ⟨(_|_),(_|_)⟩ <;> simp [hard,g] <;> ring)
    (by rw [sq,hs]; field_simp; norm_num)
  rw [topEdge hd (by norm_num : (0:ℝ) ≤ 1/4),topEdge hd hu] at h
  rw [show 1/(512*(n:ℝ)) = (1/(n:ℝ))/512 by ring]
  linarith [show 0 < 1/(n:ℝ) by positivity]

theorem compatible {p : Law} {δ : ℝ} (hp : design p δ) :
    edge p δ false ≤ edge p δ true := by
  have h := abs_le.mp hp.2
  have z := hp.1.1
  have s := hp.1.2
  simp [Fintype.sum_prod_type] at s
  have a := z (true,true)
  have b := z (true,false)
  have c := z (false,true)
  have d := z (false,false)
  simp [edge,cap,agree,prevalence,min_def,max_def]
  split_ifs <;> linarith


end Boundless.Curated.CS_H_CI_0073

open Boundless.Curated.CS_H_CI_0073 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0073.OpenProblem := by
  intro δ hd _
  refine ⟨fun _ hp => ⟨fun hx => compatible hx,sharp hp⟩,?_⟩
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨upper h δ,fun _ hg => lower hg h hd⟩

#print axioms BR.solution

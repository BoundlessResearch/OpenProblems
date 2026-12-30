import Boundless.Problems.Curated.CS_H_CI_0012
/- CS-H-CI-0012. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0012
open Finset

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


variable {n : ℕ} {r b δ B : ℝ} {p : Law}
theorem positive (hp : model p δ) (hb : 0 ≤ b) (hbr : b ≤ r) (hr : r ≤ 1) :
    ∀ o, 0 ≤ data r b p o := by
  have hn := hp.1
  have hr0 := hb.trans hbr
  have hb1 := hbr.trans hr
  rintro ⟨(_|_),w,(_|e)⟩ <;> simp [data] <;>
    first | exact mul_nonneg (sub_nonneg.mpr (by assumption)) (add_nonneg (hn ..) (hn ..))
          | exact mul_nonneg (by assumption) (hn ..)

theorem mass (hp : model p δ) (r b : ℝ) : ∑ o, data r b p o = 1 := by
  rw [← hp.2.1]
  simp [Fintype.sum_prod_type,Fintype.sum_option,data]
  ring

def score (c : ℝ) (o : Obs) := if o.1 then
    2*sign o.2.1 * (if o.2.2 = some true then 1-2*c else 1) else 0

theorem bias (hp : model p δ) (r b c : ℝ) :
    mean (data r b p) (score c) - ate p =
    4*(1-r*c)*(p true true true - p true false true) := by
  unfold ate
  rw [← hp.2.2.1]
  simp [mean,Fintype.sum_prod_type,Fintype.sum_option,data,score,row,sign]
  ring

theorem second (hp : model p δ) (hr : 0 < r) (b c : ℝ) (hc : 0 ≤ c) :
    ∑ o, data r b p o * score c o ^ 2 ≤ 4 + 16*r*c^2*δ := by
  have h := hp.2.1
  have e := hp.2.2.2
  simp [err] at e
  simp at h
  simp [Fintype.sum_prod_type,Fintype.sum_option,data,score,sign]
  have z := hp.1
  linarith [mul_le_mul_of_nonneg_left (show p true true true + p true false true ≤ δ by linarith [z false true true,z false false true]) (show 0 ≤ r*c^2 by positivity),
    mul_nonneg (mul_nonneg hr.le hc) (add_nonneg (z true true true) (z true false true)),
    z false true true,z false true false,z false false true,z false false false]

def avg (n : ℕ) (c : ℝ) (x : Fin n → Obs) := (∑ i, score c (x i))/(n:ℝ)

theorem estimate (hp : model p δ) (hn : 0 < (n:ℝ)) (hr : 0 < r)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hu : r ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    risk n r b p (avg n c) ≤ 2*(4+16*r*c^2*δ)/n +
      2*(4*(1-r*c)*(p true true true - p true false true))^2 := by
  rw [← bias hp r b c]
  let P := data r b p
  let m := mean P (score c)
  have h := mass hp r b
  have v := (variance P (score c) h n).trans
    (mul_le_mul_of_nonneg_left (second hp hr b c hc) hn.le)
  have a (x : Fin n → Obs) :
      iid n P x * (avg n c x - ate p)^2 ≤
      2*(iid n P x * ((∑ i, score c (x i)) - n*m)^2)/(n:ℝ)^2 +
        iid n P x * (2*(m-ate p)^2) := by
    rw [show (∑ i, score c (x i)) - n*m = n*(avg n c x-m) by
      unfold avg; field_simp, mul_pow]
    have hh : 0 ≤ iid n P x := prod_nonneg fun _ _ => positive hp hb hbr hu _
    field_simp
    nlinarith [mul_nonneg hh (sq_nonneg (avg n c x + ate p - 2*m))]
  have w := sum_le_sum (s:=univ) fun x _ => a x
  simp only [div_eq_mul_inv] at w
  rw [sum_add_distrib,← sum_mul,← mul_sum,← sum_mul,total,show ∑ i, P i = 1 from h,one_pow,one_mul] at w
  simp only [← div_eq_mul_inv] at w
  apply w.trans
  apply add_le_add_left
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

theorem upper (hn : 0 < (n:ℝ)) (hr : 0 < r)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hu : r ≤ 1) :
    uniform n r b δ (32*rate n r δ) := by
  unfold rate
  rcases le_total (δ^2) (δ/((n:ℝ)*r)) with e|e
  · rw [min_eq_left e]
    refine ⟨avg n 0, fun p hp => (estimate hp hn hr hb hbr hu 0 le_rfl).trans ?_⟩
    have h := hp.2.2.2
    simp [err] at h
    have z := hp.1
    have k : (p true true true - p true false true)^2 ≤ δ^2 := by
      apply sq_le_sq.mpr
      exact (abs_le.mpr (by constructor <;> linarith [z true true true,z true false true,z false true true,z false false true])).trans (le_abs_self δ)
    simp only [div_eq_mul_inv]
    linarith [inv_pos.mpr hn]
  rw [min_eq_right e]
  refine ⟨avg n (1/r),fun p hp => (estimate hp hn hr hb hbr hu _ (by positivity)).trans ?_⟩
  field_simp
  nlinarith

theorem testing (hg : uniform n r b δ B) (hb : 0 ≤ b) (hbr : b ≤ r) (hu : r ≤ 1)
    (p q : Law) (g : Obs → ℝ) (hp : model p δ) (hq : model q δ)
    (he : ∀ o, data r b q o = data r b p o * g o)
    (hs : (n:ℝ)*((∑ o, data r b p o*g o^2)-1) ≤ 1/16) :
    3*(ate p - ate q)^2 ≤ 16*B := by
  obtain ⟨E,hE⟩ := hg
  have ov := productOverlap n (data r b p) g (positive hp hb hbr hu) (mass hp r b) (by simp_rw [← he]; exact mass hq r b) hs
  simp_rw [← he] at ov
  let a := ate p
  let d := ate q
  have pt (x : Fin n → Obs) : min (iid n (data r b p) x) (iid n (data r b q) x)*(a-d)^2 ≤
      2*(iid n (data r b p) x*(E x-a)^2)+2*(iid n (data r b q) x*(E x-d)^2) := by
    have nn : 0 ≤ min (iid n (data r b p) x) (iid n (data r b q) x) := le_min
      (prod_nonneg fun _ _ => positive hp hb hbr hu _) (prod_nonneg fun _ _ => positive hq hb hbr hu _)
    have le : (a-d)^2 ≤ 2*(E x-a)^2 + 2*(E x-d)^2 := by
      nlinarith [sq_nonneg (2*E x-a-d)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    linarith [mul_le_mul_of_nonneg_right (min_le_left (iid n (data r b p) x) (iid n (data r b q) x)) (sq_nonneg (E x-a)),
      mul_le_mul_of_nonneg_right (min_le_right (iid n (data r b p) x) (iid n (data r b q) x)) (sq_nonneg (E x-d))]
  have w := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at w
  have l := hE p hp
  have u := hE q hq
  unfold risk at l u
  unfold a d at w
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (ate p-ate q))]

def tilt (d t u : ℝ) (o : Obs) : ℝ :=
  1 + sign o.2.1 * (t + match o.2.2 with
    | none => 0
    | some e => if e then (1-d)*u else -d*u)

def hard (d t u : ℝ) : Law := fun y w e =>
  (if e then d else 1-d) * tilt d t u (y,w,some e) / 4

theorem well {d t u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) (he : d ≤ δ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    model (hard d t u) δ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y w e
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (by split <;> linarith)
    cases w <;> cases e <;> simp [tilt,sign] <;> nlinarith
  · simp [hard,tilt,sign]; ring
  · rfl
  · have h : err (hard d t u) = d := by simp [err,hard,tilt,sign]; ring
    exact h.le.trans he

theorem effect (d t u : ℝ) : ate (hard d t u) = (1-2*d)*t - 2*d*(1-d)*u := by
  simp [ate,row,hard,tilt,sign]
  ring

theorem scoreSq (d t u r b : ℝ) :
    ∑ o, data r b (hard d 0 0) o * tilt d t u o ^ 2 =
    1 + t^2 + (r+b)/2*d*(1-d)*u^2 := by
  simp [Fintype.sum_prod_type,Fintype.sum_option,data,hard,tilt,sign]
  ring

theorem pair (hg : uniform n r b δ B) (hb : 0 ≤ b) (hbr : b ≤ r) (hr : r ≤ 1)
    {d t u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) (he : d ≤ δ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hs : (n:ℝ)*(t^2 + (r+b)/2*d*(1-d)*u^2) ≤ 1/16) :
    3*((1-2*d)*t - 2*d*(1-d)*u)^2 ≤ 16*B := by
  have h := testing hg hb hbr hr (hard d 0 0) (hard d t u) (tilt d t u)
    (well hd hd' he le_rfl (by norm_num) le_rfl (by norm_num))
    (well hd hd' he ht ht' hu hu') (by
      rintro ⟨(_|_),w,(_|(_|_))⟩ <;> simp [data,hard,tilt] <;> ring)
    (by rw [scoreSq]; linarith)
  rw [effect,effect] at h
  linarith

theorem lower (hg : uniform n r b δ B) (hn : 0 < (n:ℝ)) (hr : 0 < r)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hu : r ≤ 1) (hd : 0 ≤ δ) (hu' : δ ≤ 1/2) :
    rate n r δ / 512 ≤ B := by
  have base : 3*(1/(n:ℝ)) ≤ 256*B := by
    let t := Real.sqrt (1/(n:ℝ))/4
    have h : t^2 = (1/(n:ℝ))/16 := by
      unfold t; rw [div_pow,Real.sq_sqrt (by positivity)]; norm_num
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
    have ht : t ≤ 1/4 := by nlinarith [(div_le_one hn).mpr one]
    have x := pair hg hb hbr hu le_rfl (by norm_num) hd (by unfold t; positivity : 0 ≤ t)
      ht le_rfl (by norm_num) (by rw [h]; field_simp; norm_num)
    linarith
  unfold rate
  rcases hd.eq_or_lt with h|h
  · rw [← h]; norm_num at base ⊢; linarith [inv_pos.mpr hn]
  let m := min 1 (1/((n:ℝ)*r*δ))
  let u := Real.sqrt m / 4
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have hs : u^2 = m/16 := by unfold u; rw [div_pow,Real.sq_sqrt hm]; norm_num
  have uu : u ≤ 1/4 := by nlinarith [show m ≤ 1 from min_le_left _ _]
  have pu : 0 ≤ u := by unfold u; positivity
  have z : (n:ℝ)*(0^2 + (r+b)/2*δ*(1-δ)*u^2) ≤ 1/16 := by
    have a := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*r*δ)).mp
      (show m ≤ 1/((n:ℝ)*r*δ) from min_le_right _ _)
    have v : (r+b)/2*(1-δ) ≤ r := by nlinarith
    rw [hs]
    linarith [mul_le_mul_of_nonneg_right v (show 0 ≤ (n:ℝ)*δ*m by positivity)]
  have x := pair hg hb hbr hu hd hu' le_rfl le_rfl (by norm_num) pu uu z
  have v := pow_le_pow_left₀ (mul_nonneg hd pu)
    (show δ*u ≤ 2*δ*(1-δ)*u by
      apply mul_le_mul_of_nonneg_right _ pu; nlinarith) 2
  have k : 3*(δ^2*m) ≤ 256*B := by linarith [congrArg (fun a : ℝ => δ^2*a) hs]
  have j : δ^2*m = min (δ^2) (δ/((n:ℝ)*r)) := by
    unfold m
    rw [mul_min_of_nonneg _ _ (sq_nonneg δ),mul_one]
    congr 1
    field_simp
  rw [j] at k
  linarith [show 0 < 1/(n:ℝ) by positivity]


end Boundless.Curated.CS_H_CI_0012

open Boundless.Curated.CS_H_CI_0012 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0012.OpenProblem := by
  intro n hn r b δ hr hb hbr hu hd hd'
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨upper h hr hb hbr hu,fun _ hg => lower hg h hr hb hbr hu hd hd'⟩

#print axioms BR.solution

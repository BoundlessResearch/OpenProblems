import Boundless.Problems.Curated.CS_H_CI_0072
/- CS-H-CI-0072. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0072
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


theorem ratioLip {a b c d z : ℝ} (hb : 1/4 ≤ b) (hd : 1/4 ≤ d)
    (hc : 0 ≤ c) (hu : c ≤ 2) (ha : |a-c| ≤ z) (he : |b-d| ≤ z) :
    |a/b-c/d| ≤ 36*z := by
  have h : 0 ≤ z := (abs_nonneg _).trans ha
  have t : |c/d| ≤ 8 := by
    rw [abs_of_nonneg (div_nonneg hc (by linarith))]
    exact (div_le_iff₀ (by linarith : 0 < d)).mpr (by linarith)
  rw [show a/b-c/d = ((a-c)+(d-b)*(c/d))/b by field_simp [show 0 < d by linarith,show 0 < b by linarith];ring,
    abs_div,abs_of_pos (show 0 < b by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < b)).mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm d b]
  linarith [mul_le_mul he t (abs_nonneg _) h,mul_le_mul_of_nonneg_right hb h]

theorem sat {x y B z : ℝ} (hx : box x) (hy : box y) (hB : 1 ≤ B) (he : |x-y| ≤ z) :
    |min (B*x) 1 - min (B*y) 1| ≤ 4*z := by
  have h := (abs_nonneg _).trans he
  rcases le_total B 4 with a|a
  · have k : |B*x-B*y| ≤ 4*z := by
      rw [← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < B)]
      exact mul_le_mul a he (abs_nonneg _) (by norm_num)
    rw [abs_le] at k ⊢
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  rw [min_eq_right (by nlinarith [hx.1] : 1 ≤ B*x),min_eq_right (by nlinarith [hy.1] : 1 ≤ B*y)]
  simp; linarith

theorem root {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u-Real.sqrt v)^2 ≤ |u-v| := by
  have a := Real.sq_sqrt hu
  have b := Real.sq_sqrt hv
  rcases le_total (Real.sqrt u) (Real.sqrt v) with h|h
  · nlinarith [neg_le_abs (u-v),mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg u)]
  nlinarith [le_abs_self (u-v),mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg v)]

variable {x y u v z B : ℝ}
theorem rrLip (hx : box x) (hy : box y) (hu : box u) (hv : box v) (hb : 1 ≤ B)
    (a : |x-u| ≤ z) (b : |y-v| ≤ z) (k : Bool) :
    |target (some k) B x y-target (some k) B u v| ≤ 180*z := by
  have h := (abs_nonneg _).trans a
  have f : 1 ≤ 1+1/B := by have : 0 < B := (by linarith); linarith [show 0 < 1/B by positivity]
  have g : 1+1/B ≤ 2 := by linarith [(div_le_one (by linarith : 0 < B)).mpr hb]
  have m {t s : ℝ} (e : |t-s| ≤ z) :
      |(1+1/B)*t-(1+1/B)*s| ≤ 5*z := by
    rw [← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < 1+1/B)]
    exact mul_le_mul (by linarith) e (abs_nonneg _) (by norm_num)
  have l {t s : ℝ} (i : box t) (j : box s) (e : |t-s| ≤ z) :
      |t+min (B*t) 1-(s+min (B*s) 1)| ≤ 5*z := by
    rw [show t+min (B*t) 1-(s+min (B*s) 1) = (t-s)+(min (B*t) 1-min (B*s) 1) by ring]
    exact (abs_add_le _ _).trans (by linarith [sat i j hb e])
  have o {t : ℝ} (i : box t) : 1/4 ≤ t+min (B*t) 1 := by
    linarith [i.1,show 0 ≤ min (B*t) 1 from le_min (by nlinarith [i.1]) zero_le_one]
  have j {t : ℝ} (i : box t) : 1/4 ≤ (1+1/B)*t := by nlinarith [i.1]
  rw [show 180*z = 36*(5*z) by ring]
  cases k
  · exact ratioLip (o hy) (o hv) (by linarith [j hu]) (by nlinarith [hu.2]) (m a) (l hy hv b)
  exact ratioLip (j hy) (j hv) (by linarith [o hu]) (by linarith [hu.2,min_le_right (B*u) 1]) (l hx hu a) (m b)

def ratio (x y : ℝ) := max x y / min x y
theorem rangeR (hx : box x) (hy : box y) : 1 ≤ ratio x y ∧ ratio x y ≤ 3 := by
  have h := le_min hx.1 hy.1
  have a := max_le hx.2 hy.2
  have e : 0 < min x y := by linarith
  exact ⟨(one_le_div e).mpr min_le_max,(div_le_iff₀ e).mpr (by linarith)⟩

theorem eLip (hx : box x) (hy : box y) (hu : box u) (hv : box v)
    (a : |x-u| ≤ z) (b : |y-v| ≤ z) (B : ℝ) :
    (target none B x y-target none B u v)^2 ≤ 504*z := by
  have e : |ratio x y-ratio u v| ≤ 36*z := by
    apply ratioLip (le_min hx.1 hy.1) (le_min hu.1 hv.1)
      (by linarith [hu.1,le_max_left u v]) (by linarith [max_le hu.2 hv.2])
    all_goals
      rw [abs_le] at a b ⊢
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
  let r := ratio x y
  let s := ratio u v
  have hr : 1 ≤ r ∧ r ≤ 3 := rangeR hx hy
  have hs : 1 ≤ s ∧ s ≤ 3 := rangeR hu hv
  have d : |r-s| ≤ 36*z := e
  have p : (r-s)^2 ≤ 72*z := by
    rw [← sq_abs]
    nlinarith [show |r-s| ≤ 2 by rw [abs_le]; constructor <;> linarith,abs_nonneg (r-s)]
  have t := root (by nlinarith : 0 ≤ r*(r-1)) (by nlinarith : 0 ≤ s*(s-1))
  rw [show r*(r-1)-s*(s-1) = (r-s)*(r+s-1) by ring,abs_mul,
    abs_of_pos (by linarith : 0 < r+s-1)] at t
  change (r+Real.sqrt (r*(r-1))-(s+Real.sqrt (s*(s-1))))^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (show r+s-1 ≤ 5 by linarith) (abs_nonneg (r-s)),
    sq_nonneg (r-s-(Real.sqrt (r*(r-1))-Real.sqrt (s*(s-1))))]

def clip (x : ℝ) := max (1/4) (min x (3/4))
theorem inside (x : ℝ) : box (clip x) :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
theorem shrinks (x : ℝ) (hy : box y) : |clip x-y| ≤ |x-y| := by
  unfold box at hy
  simp only [clip,min_def,max_def,abs_eq_max_neg]
  split_ifs <;> linarith

def plug (k : Option Bool) (B : ℝ) (q : Law) :=
  target k B (clip (arm q true)) (clip (arm q false))

variable {n : ℕ} {p : Law}
theorem point (hp : design p) (hb : 1 ≤ B) (k : Option Bool) (q : Law) (n : ℕ) :
    scale k n * (plug k B q-value k B p)^2 ≤
    32400*(8*(n:ℝ)*(∑ o, (q o-p o)^2)+1) := by
  let a := arm q true-arm p true
  let b := arm q false-arm p false
  let d := |a|+|b|
  have h : d^2 ≤ 8*(∑ o, (q o-p o)^2) := by
    have m : d^2 ≤ 2*a^2+2*b^2 := by
      unfold d
      nlinarith [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
    apply m.trans
    simp [Fintype.sum_prod_type,a,b,arm]
    linarith [sq_nonneg (q (true,true)-p (true,true)-(q (true,false)-p (true,false))),
      sq_nonneg (q (true,true)-p (true,true)-(q (false,true)-p (false,true))),
      sq_nonneg (q (true,false)-p (true,false)),sq_nonneg (q (false,true)-p (false,true)),
      sq_nonneg (q (false,false)-p (false,false))]
  have e := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  have l : |clip (arm q true)-arm p true| ≤ d :=
    (shrinks _ (hp.2 true)).trans (le_add_of_nonneg_right (abs_nonneg b))
  have r : |clip (arm q false)-arm p false| ≤ d :=
    (shrinks _ (hp.2 false)).trans (le_add_of_nonneg_left (abs_nonneg a))
  unfold plug value
  cases k with
  | none =>
    have m := eLip (inside _) (inside _) (hp.2 true) (hp.2 false) l r B
    have v := mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg (n:ℝ))
    have t := sq_nonneg (Real.sqrt (n:ℝ)*d-1)
    rw [sub_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at t
    simp only [scale,ite_true]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg d)]
  | some k =>
    have m := rrLip (inside _) (inside _) (hp.2 true) (hp.2 false) hb l r k
    have t := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs] at t
    simp [scale]
    linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) n)]

theorem scalePos (hn : 0 < (n:ℝ)) (k : Option Bool) : 0 < scale k n := by
  unfold scale; split <;> positivity

theorem upper (hn : 0 < (n:ℝ)) (hb : 1 ≤ B) (k : Option Bool) :
    uniform n k B (291600/scale k n) := by
  refine ⟨fun x => plug k B (emp x),fun p hp => ?_⟩
  have h := sum_le_sum (s:=univ) fun o _ => cell hn hp.1 o
  simp only [div_eq_mul_inv,← sum_mul,hp.1.2,one_mul] at h
  rw [sum_comm] at h
  have t := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (point hp hb k (emp x) n)
      (show 0 ≤ iid n p x from prod_nonneg fun i _ => hp.1.1 _)
  simp only [mul_add,mul_one,mul_left_comm (iid n p _) (scale k n),
    mul_left_comm (iid n p _) (32400:ℝ),mul_left_comm (iid n p _) (8*(n:ℝ)),
    sum_add_distrib,← mul_sum] at t
  rw [← sum_mul,total,hp.1.2,one_pow,one_mul] at t
  apply (le_div_iff₀' (scalePos hn k)).mpr
  unfold risk
  simp only [← mul_sum] at h
  have a := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_inv_cancel₀ hn.ne'] at a
  linarith

theorem interval {k : Option Bool} {R : ℝ} (h : uniform n k B R) (hr : 0 < R) :
    honest n k B R := by
  obtain ⟨E,hE⟩ := h
  refine ⟨E,fun p hp => ⟨hE p hp,?_⟩⟩
  intro α ha _
  let z := fun x => E x-value k B p
  let c := fun x => if |z x| ≤ Real.sqrt (R/α) then (1:ℝ) else 0
  have f (x : Fin n → Obs) :
      R*iid n p x ≤ R*(iid n p x*c x)+α*(iid n p x*(z x)^2) := by
    have pos : 0 ≤ iid n p x := prod_nonneg fun i _ => hp.1.1 _
    unfold c
    split
    · linarith [mul_nonneg ha.le (mul_nonneg pos (sq_nonneg (z x)))]
    next t =>
      have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_ge t) 2
      rw [Real.sq_sqrt (by positivity),sq_abs] at e
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp e) pos]
  have g := sum_le_sum (s:=univ) fun x _ => f x
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,total,hp.1.2,one_pow] at g
  have w := hE p hp
  unfold risk at w
  unfold c z at g
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left w ha.le]

theorem testing {k : Option Bool} {R : ℝ} (hg : uniform n k B R)
    (p q g : Law) (hp : design p) (hq : design q)
    (he : ∀ o, q o = p o * g o)
    (hs : (n:ℝ)*((∑ o, p o*g o^2)-1) ≤ 1/16) :
    3*(value k B p - value k B q)^2 ≤ 16*R := by
  obtain ⟨E,hE⟩ := hg
  have ov := productOverlap n p g hp.1.1 hp.1.2 (by simp_rw [← he]; exact hq.1.2) hs
  simp_rw [← he] at ov
  let a := value k B p
  let b := value k B q
  have pt (x : Fin n → Obs) : min (iid n p x) (iid n q x)*(a-b)^2 ≤
      2*(iid n p x*(E x-a)^2)+2*(iid n q x*(E x-b)^2) := by
    have nn : 0 ≤ min (iid n p x) (iid n q x) := le_min
      (prod_nonneg fun _ _ => hp.1.1 _) (prod_nonneg fun _ _ => hq.1.1 _)
    have le : (a-b)^2 ≤ 2*(E x-a)^2 + 2*(E x-b)^2 := by
      nlinarith [sq_nonneg (2*E x-a-b)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    linarith [mul_le_mul_of_nonneg_right (min_le_left (iid n p x) (iid n q x)) (sq_nonneg (E x-a)),
      mul_le_mul_of_nonneg_right (min_le_right (iid n p x) (iid n q x)) (sq_nonneg (E x-b))]
  have w := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at w
  have l := hE p hp
  have u := hE q hq
  unfold risk at l u
  unfold a b at w
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (value k B p-value k B q))]


def hard (t : ℝ) (o : Obs) := if o.1 then 1/4+t/2 else 1/4-t/2

theorem hardArms (t : ℝ) :
    arm (hard t) true = 1/2+t ∧ arm (hard t) false = 1/2 := by
  simp [arm,hard]
  constructor <;> ring

theorem good {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) : design (hard t) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨(_|_),w⟩ <;> simp [hard] <;> linarith
  · simp [Fintype.sum_prod_type,hard]; ring
  intro i
  cases i <;> simp only [(hardArms t).1,(hardArms t).2,box] <;> constructor <;> linarith

theorem sep {t : ℝ} (ht : 0 ≤ t) (hb : 1 ≤ B) (k : Bool) :
    t/2 ≤ value (some k) B (hard t)-value (some k) B (hard 0) := by
  have a : 0 < B := by linarith
  have c : 0 < 1/B := by positivity
  have u := (div_le_one a).mpr hb
  cases k <;> simp only [value,target,(hardArms t).1,(hardArms t).2,(hardArms 0).1,(hardArms 0).2,add_zero,← sub_div]
  · have h : 0 < min (B*(1/2)) 1 := lt_min (by positivity) zero_lt_one
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_nonneg ht c.le,mul_le_mul_of_nonneg_left (min_le_right (B*(1/2)) 1) ht]
  apply (le_div_iff₀ (by positivity)).mpr
  have m := min_le_min_right (1:ℝ) (mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ 1/2+t by linarith) a.le)
  linarith [mul_le_mul_of_nonneg_left u ht]

theorem eSep {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    2*t ≤ (value none B (hard 0)-value none B (hard t))^2 := by
  have e (w : ℝ) (hw : 0 ≤ w) : value none B (hard w) =
      1+2*w+Real.sqrt ((1+2*w)*(2*w)) := by
    have h : (1:ℝ)/2 ≤ 1/2+w := by linarith
    simp only [value,target,(hardArms w).1,(hardArms w).2,max_eq_left h,min_eq_right h]
    rw [show (1/2+w)/(1/2) = 1+2*w by ring,show 1+2*w-1=2*w by ring]
  rw [e 0 le_rfl,e t ht]
  norm_num
  nlinarith [Real.sq_sqrt (show 0 ≤ (1+2*t)*(2*t) by positivity),
    mul_nonneg ht (Real.sqrt_nonneg ((1+2*t)*(2*t)))]

theorem lower {k : Option Bool} {R : ℝ} (hg : uniform n k B R)
    (hn : 0 < (n:ℝ)) (hb : 1 ≤ B) :
    1/(2048*scale k n) ≤ R := by
  let t := 1/(8*Real.sqrt (n:ℝ))
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t^2 = 1/(64*(n:ℝ)) := by
    unfold t; rw [div_pow,mul_pow,Real.sq_sqrt hn.le]; norm_num
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  have hu : t ≤ 1/4 := by
    have e : 1/(64*(n:ℝ)) ≤ 1/64 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num); linarith
    nlinarith
  let g := fun o : Obs => if o.1 then 1+2*t else 1-2*t
  have sq : ∑ o, hard 0 o*g o^2 = 1+4*t^2 := by
    simp [Fintype.sum_prod_type,hard,g]
    ring
  have h := testing hg (hard 0) (hard t) g (good le_rfl (by norm_num)) (good ht hu)
    (by rintro ⟨(_|_),w⟩ <;> simp [hard,g] <;> ring)
    (by rw [sq,hs]; field_simp; norm_num)
  cases k with
  | none =>
    have e : 1/(2048*scale none n) = t/256 := by unfold t; simp [scale]; ring
    rw [e]
    linarith [eSep ht B]
  | some k =>
    have e : 1/(2048*scale (some k) n) = t^2/32 := by rw [hs]; simp [scale]; ring
    rw [e]
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ t/2) (sep ht hb k) 2,sq_nonneg t]

open Classical in
theorem rectangle (hn : 0 < (n:ℝ)) (hp : design p) {α : ℝ} (ha : 0 < α) :
    (∑ x, iid n p x * (if covers n α p x then (1:ℝ) else 0)) ≥ 1-α := by
  have h := sum_le_sum (s:=univ) fun o _ => cell hn hp.1 o
  simp only [div_eq_mul_inv,← sum_mul,hp.1.2,one_mul] at h
  rw [sum_comm] at h
  simp only [← mul_sum] at h
  have a := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_inv_cancel₀ hn.ne'] at a
  have f (x : Fin n → Obs) :
      iid n p x ≤ iid n p x * (if covers n α p x then (1:ℝ) else 0) +
        ((n:ℝ)*α)*(iid n p x * ∑ o, (emp x o-p o)^2) := by
    have pos : 0 ≤ iid n p x := prod_nonneg fun i _ => hp.1.1 _
    split
    · simp only [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    next t =>
      unfold covers at t
      push Not at t
      obtain ⟨i,hi⟩ := t
      have v := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi.le 2
      rw [Real.sq_sqrt (by positivity),sq_abs] at v
      have u : (arm (emp x) i-arm p i)^2 ≤ 2*∑ o, (emp x o-p o)^2 := by
        cases i <;> simp [arm,Fintype.sum_prod_type] <;>
          linarith [sq_nonneg (emp x (true,true)-p (true,true)-(emp x (true,false)-p (true,false))),
            sq_nonneg (emp x (true,true)-p (true,true)-(emp x (false,true)-p (false,true))),
            sq_nonneg (emp x (true,false)-p (true,false)),sq_nonneg (emp x (false,true)-p (false,true)),
            sq_nonneg (emp x (false,false)-p (false,false))]
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < (n:ℝ)*α)).mp (v.trans u)) pos]
  have w := sum_le_sum (s:=univ) fun x _ => f x
  rw [sum_add_distrib,← mul_sum,total,hp.1.2,one_pow] at w
  linarith [mul_le_mul_of_nonneg_left a ha.le]


end Boundless.Curated.CS_H_CI_0072

open Boundless.Curated.CS_H_CI_0072 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0072.OpenProblem := by
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,fun _ hp _ ha _ => rectangle h hp ha⟩
  intro k B hb
  exact ⟨interval (upper h hb k) (div_pos (by norm_num) (scalePos h k)),
    fun _ hg => lower hg h hb⟩

#print axioms BR.solution

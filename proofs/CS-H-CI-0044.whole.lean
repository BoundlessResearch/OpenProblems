import Boundless.Problems.Curated.CS_H_CI_0044
/- CS-H-CI-0044. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0044
open Finset

variable {S : Type} [Fintype S]

theorem fb {p : Law} (h : prob p) (y : Cell) : freq p y ∈ Set.Icc (0:ℝ) 1 := by
  have a := h.1 (y,true)
  have b := h.1 (y,false)
  unfold freq mass
  refine ⟨div_nonneg a (add_nonneg a b),?_⟩
  rcases (add_nonneg a b).eq_or_lt with e|e
  · rw [← e,div_zero]; norm_num
  exact (div_le_one e).mpr (by linarith)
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

theorem splitMass {p : Law} (hp : prob p) (y : Cell) :
    mass p y * freq p y = p (y,true) := by
  unfold freq
  by_cases h : mass p y = 0
  · rw [h,zero_mul]
    unfold mass at h
    linarith [hp.1 (y,true),hp.1 (y,false)]
  exact mul_div_cancel₀ _ h

theorem ratio {p q : Law} (hp : prob p) (hq : prob q) (y : Cell) :
    (mass p y)^2 * (freq q y-freq p y)^2 ≤
    2*(q (y,true)-p (y,true))^2 + 2*(q (y,false)-p (y,false))^2 := by
  let x := q (y,true)-p (y,true)
  let z := q (y,false)-p (y,false)
  let f := freq q y
  have e : mass p y * (freq q y-freq p y) = (1-f)*x - f*z := by
    have a := splitMass hq y
    have b := splitMass hp y
    unfold mass at a b
    unfold mass x z f
    linarith
  rw [← mul_pow,e]
  have a : f^2 ≤ 1 := by nlinarith [(fb hq y).1,(fb hq y).2,show f = freq q y from rfl]
  have b : (1-f)^2 ≤ 1 := by nlinarith [(fb hq y).1,(fb hq y).2,show f = freq q y from rfl]
  change _ ≤ 2*x^2+2*z^2
  nlinarith [sq_nonneg ((1-f)*x + f*z),mul_le_mul_of_nonneg_right a (sq_nonneg z),
    mul_le_mul_of_nonneg_right b (sq_nonneg x)]

theorem pairBound {n : ℕ} (hn : 0 < (n:ℝ)) {p : Law} (hp : prob p)
    (i j : Obs) (c : ℝ) (Z : (Fin n → Obs) → ℝ)
    (h : ∀ x, c * (Z x)^2 ≤ 2*(emp x i-p i)^2+2*(emp x j-p j)^2) :
    c * (∑ x, iid n p x*(Z x)^2) ≤ 2*(p i + p j)/n := by
  have v := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (show 0 ≤ iid n p x from prod_nonneg fun t _ => hp.1 _)
  simp only [mul_add,mul_left_comm (iid n p _) c,mul_left_comm (iid n p _) 2,
    sum_add_distrib,← mul_sum] at v
  apply v.trans
  have a := cell hn hp i
  have b := cell hn hp j
  simp only [div_eq_mul_inv] at a b ⊢
  linarith

theorem freqRisk {n : ℕ} (hn : 0 < (n:ℝ)) {p : Law} {κ : ℝ} (hk : 0 < κ)
    (hp : design p κ) (y : Cell) :
    ∑ x, iid n p x * (freq (emp x) y - freq p y)^2 ≤ 2 * min 1 (1/((n:ℝ)*κ)) := by
  have h := hk.trans_le (hp.2 y)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · have z : ∑ x, iid n p x = 1 := by rw [total,hp.1.2,one_pow]
    apply le_trans _ (show ∑ x, iid n p x ≤ 2*1 by rw [z]; norm_num)
    apply sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (prod_nonneg fun i _ => hp.1.1 _)
    have a := fb (empLaw hn x) y
    have b := fb hp.1 y
    nlinarith [a.1,a.2,b.1,b.2,mul_nonneg a.1 b.1,
      mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)]
  have v := pairBound hn hp.1 (y,true) (y,false) (mass p y ^ 2)
    (fun x => freq (emp x) y - freq p y) (fun x => ratio hp.1 (empLaw hn x) y)
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  apply v.trans
  change 2*mass p y / (n:ℝ) ≤ _
  field_simp
  nlinarith [hp.2 y]


variable {n : ℕ} {κ ε R : ℝ} {p q : Law} {w : Weight} {s : Bool}

theorem unit (hp : prob p) (o : Obs) : p o ≤ 1 :=
  (single_le_sum (f:=p) (fun i _ => hp.1 i) (mem_univ o)).trans hp.2.le

theorem mixed (hp : prob p) (hq : prob q) (he : 0 ≤ ε) (hu : ε ≤ 1) :
    prob (mix ε p q) := by
  constructor
  · exact fun o => add_nonneg (mul_nonneg (by linarith) (hp.1 _)) (mul_nonneg he (hq.1 _))
  simp only [mix,sum_add_distrib,← mul_sum,hp.2,hq.2]
  ring

theorem shift (hp : prob p) (hq : prob q) (he : 0 ≤ ε) (o : Obs) :
    (mix ε p q o - p o)^2 ≤ ε^2 := by
  have a : |q o - p o| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hp.1 o,hq.1 o,unit hp o,unit hq o])
  rw [show mix ε p q o - p o = ε*(q o-p o) by unfold mix; ring,← sq_abs,abs_mul,abs_of_nonneg he]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) a 2,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) a 2) (sq_nonneg ε)]

theorem fbound (hp : prob p) (s : Bool) (x : Bool) : factor s p x ∈ Set.Icc (0:ℝ) 1 := by
  have t := hp.2
  simp [Fintype.sum_prod_type] at t
  have z := hp.1
  cases s
  · simp [factor]
  cases x <;> simp [factor,mass] <;> constructor <;>
    linarith [z ((true,true),true),z ((true,true),false),z ((true,false),true),z ((true,false),false),
      z ((false,true),true),z ((false,true),false),z ((false,false),true),z ((false,false),false)]

abbrev Sample (n : ℕ) := Fin n → Obs
def loss (p : Law) (f : Sample n → ℝ) := ∑ x, iid n p x*(f x)^2
theorem combine {a b : ℝ} {f g h : Sample n → ℝ} (hp : prob p)
    (hf : loss p f ≤ a) (hg : loss p g ≤ b)
    (hh : ∀ x, (h x)^2 ≤ 2*(f x)^2 + 2*(g x)^2) :
    loss p h ≤ 2*a+2*b := by
  have v := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (hh x)
    (show 0 ≤ iid n p x from prod_nonneg fun i _ => hp.1 _)
  simp only [mul_add,mul_left_comm (iid n p _) 2,sum_add_distrib,← mul_sum] at v
  unfold loss at *
  linarith

theorem plus {a b : ℝ} {f g : Sample n → ℝ} (hp : prob p)
    (hf : loss p f ≤ a) (hg : loss p g ≤ b) :
    loss p (fun x => f x+g x) ≤ 2*a+2*b :=
  combine hp hf hg (fun x => by nlinarith [sq_nonneg (f x-g x)])

theorem fixed (hp : prob p) (z : ℝ) : loss p (fun _ : Sample n => z) = z^2 := by
  unfold loss
  rw [← sum_mul,total,hp.2,one_pow,one_mul]

theorem errCell (hn : 0 < (n:ℝ)) (hp : prob p) (hq : prob q)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (o : Obs) :
    loss (mix ε p q) (fun x : Sample n => emp x o-p o) ≤ 2*(1/(n:ℝ))+2*ε^2 := by
  have m := mixed hp hq he hu
  have a := (cell hn m o).trans (div_le_div_of_nonneg_right (unit m o) hn.le)
  have b := (fixed (n:=n) m (mix ε p q o-p o)).le.trans (shift hp hq he o)
  exact combine m (f:=fun x => emp x o-mix ε p q o) a b
    (fun x => by nlinarith [sq_nonneg (emp x o-2*mix ε p q o+p o)])

theorem errFactor (hn : 0 < (n:ℝ)) (hp : prob p) (hq : prob q)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (s i : Bool) :
    loss (mix ε p q) (fun x : Sample n => factor s (emp x) i-factor s p i) ≤
      32*(1/(n:ℝ))+32*ε^2 := by
  have m := mixed hp hq he hu
  have h := errCell hn hp hq he hu
  cases s
  · simp only [factor,Bool.false_eq_true,ite_false,sub_self,fixed m]
    norm_num; positivity
  have step (j : Bool) : loss (mix ε p q) (fun x : Sample n => mass (emp x) (i,j)-mass p (i,j)) ≤
      8*(1/(n:ℝ))+8*ε^2 := by
    have v := plus m (h ((i,j),true)) (h ((i,j),false))
    simp only [mass,add_sub_add_comm]
    linarith
  have v := plus m (step true) (step false)
  simp only [factor,ite_true,add_sub_add_comm]
  linarith

theorem errFreq (hn : 0 < (n:ℝ)) (hp : design p κ) (hq : prob q)
    (hk : 0 < κ) (he : 0 ≤ ε) (hu : ε ≤ 1/2) (i : Cell) :
    loss (mix ε p q) (fun x : Sample n => freq (emp x) i-freq p i) ≤
      8*(1/((n:ℝ)*κ))+8*(ε/κ)^2 := by
  have m := mixed hp.1 hq he (by linarith : ε ≤ 1)
  have md : design (mix ε p q) (κ/2) := by
    refine ⟨m,fun j => ?_⟩
    have v := mul_le_mul_of_nonneg_left (hp.2 j) (show 0 ≤ 1-ε by linarith)
    unfold mass at *
    unfold mix
    nlinarith [mul_nonneg he (hq.1 (j,true)),mul_nonneg he (hq.1 (j,false))]
  have a := (freqRisk hn (by positivity) md i).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2))
  have b : (freq (mix ε p q) i-freq p i)^2 ≤ 4*(ε/κ)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hk 2)
    rw [show κ^2*(4*(ε/κ)^2) = 4*ε^2 by field_simp]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le (hp.2 i) 2) (sq_nonneg _)).trans
    linarith [ratio hp.1 m i,shift hp.1 hq he (i,true),shift hp.1 hq he (i,false)]
  have d := plus m (f:=fun x => freq (emp x) i-freq (mix ε p q) i) a
    ((fixed (n:=n) m _).le.trans b)
  simp only [sub_add_sub_cancel] at d
  exact d.trans (by field_simp; ring_nf; exact le_rfl)

theorem mulSq {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) : (a*b)^2 ≤ b^2 := by
  rw [mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,one_pow] at h
  exact mul_le_of_le_one_left (sq_nonneg _) h

theorem termSq (hp : prob p) (hq : prob q) (hw : admissible w) (s : Bool) (i : Cell) :
    (term s w q i-term s w p i)^2 ≤
    2*(factor s q i.1-factor s p i.1)^2+2*(freq q i-freq p i)^2 := by
  have a := fbound hp s i.1
  have b := fb hq i
  unfold term
  rw [← mul_sub]
  apply (mulSq (hw.1 i) _).trans
  let u := (factor s q i.1-factor s p i.1)*freq q i
  let v := factor s p i.1*(freq q i-freq p i)
  rw [show factor s q i.1*freq q i-factor s p i.1*freq p i = u+v by unfold u v; ring]
  have l : u^2 ≤ (factor s q i.1-factor s p i.1)^2 := by
    unfold u; rw [mul_comm]; exact mulSq (by rw [abs_of_nonneg b.1]; exact b.2) _
  have r : v^2 ≤ (freq q i-freq p i)^2 := mulSq (by rw [abs_of_nonneg a.1]; exact a.2) _
  nlinarith [sq_nonneg (u-v)]

theorem bounded (hw : admissible w) (s : Bool) (hp : prob p) : |value s w p| ≤ 4 := by
  have h (i : Cell) : |term s w p i| ≤ 1 := by
    have a := fbound hp s i.1
    have b := fb hp i
    unfold term
    rw [abs_mul,abs_of_nonneg (mul_nonneg a.1 b.1)]
    exact (mul_le_of_le_one_left (mul_nonneg a.1 b.1) (hw.1 i)).trans
      ((mul_le_of_le_one_left b.1 a.2).trans b.2)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  simp [Cell,Fintype.card_prod]

theorem upper (hn : 0 < (n:ℝ)) (hw : admissible w) (s : Bool)
    (hk : 0 < κ) (hκ : κ ≤ 1/4) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hp : design p κ) (hq : prob q) :
    risk n ε s w p q (fun x => value s w (emp x)) ≤ 1280*rate n κ ε := by
  by_cases big : 1 ≤ rate n κ ε
  · have m := mixed hp.1 hq he hu
    have a (x : Sample n) : |value s w (emp x)-value s w p| ≤ 8 :=
      (abs_sub _ _).trans (by linarith [bounded hw s (empLaw hn x),bounded hw s hp.1])
    unfold risk
    apply (sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left
      (show (value s w (emp x)-value s w p)^2 ≤ (8:ℝ)^2 by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (a x) 2)
      (show 0 ≤ iid n (mix ε p q) x from prod_nonneg fun i _ => m.1 _)).trans
    rw [← sum_mul,total,m.2,one_pow]
    linarith
  have a := le_min zero_le_one (show 0 ≤ 1/((n:ℝ)*κ) by positivity)
  have b := le_min zero_le_one (sq_nonneg (ε/κ))
  have small : 1/((n:ℝ)*κ) ≤ 1 := le_of_not_gt fun h =>
    big (by unfold rate; rw [min_eq_left h.le]; linarith)
  have d : (ε/κ)^2 ≤ 1 := le_of_not_gt fun h =>
    big (by unfold rate; rw [min_eq_left h.le]; linarith)
  have e : ε ≤ 1/2 := by
    have : ε/κ ≤ 1 := by nlinarith
    linarith [(div_le_one hk).mp this]
  have m := mixed hp.1 hq he hu
  have one (i : Cell) :
      loss (mix ε p q) (fun x : Sample n => term s w (emp x) i-term s w p i) ≤
        80*rate n κ ε := by
    apply (combine m (errFactor hn hp.1 hq he hu s i.1) (errFreq hn hp hq hk he e i)
      (fun x => termSq hp.1 (empLaw hn x) hw s i)).trans
    unfold rate
    rw [min_eq_right small,min_eq_right d]
    have h : ε ≤ ε/κ := (le_div_iff₀ hk).mpr (by nlinarith)
    have g : 1/(n:ℝ) ≤ 1/((n:ℝ)*κ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    linarith [pow_le_pow_left₀ he h 2]
  have l := plus m (plus m (one (true,true)) (one (true,false)))
    (plus m (one (false,true)) (one (false,false)))
  unfold risk value
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,add_sub_add_comm]
  unfold loss at l
  linarith

def base (κ : ℝ) (i j : Cell) := if j.2 = i.2 then κ else 1/2-κ
def tilt (i : Cell) (t : ℝ) (o : Obs) :=
  if o.1 = i then (if o.2 then 1+2*t else 1-2*t) else 1
def hard (κ : ℝ) (i : Cell) (t : ℝ) : Law := fun o => base κ i o.1/2 * tilt i t o
def poison (i : Cell) (u : ℝ) : Law :=
  fun o => if o.1 = i then (if o.2 then u else 1-u) else 0

theorem baseSum (κ : ℝ) (i : Cell) : ∑ j, base κ i j = 1 := by
  rcases i with ⟨x,(_|_)⟩ <;> simp [base,Fintype.sum_prod_type]

theorem hardMass (κ : ℝ) (i j : Cell) (t : ℝ) : mass (hard κ i t) j = base κ i j := by
  by_cases h : j = i <;> simp [mass,hard,tilt,h]; ring

theorem hardLaw (hk : 0 < κ) (hu : κ ≤ 1/4) (i : Cell) {t : ℝ}
    (ht : 0 ≤ t) (hv : t ≤ 1/2) : design (hard κ i t) κ := by
  have h (j : Cell) : κ ≤ base κ i j := by unfold base; split <;> linarith
  refine ⟨⟨?_,?_⟩,fun j => by rw [hardMass]; exact h j⟩
  · intro o
    apply mul_nonneg (by have := h o.1; linarith)
    unfold tilt
    split_ifs <;> linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ∑ j, mass (hard κ i t) j = 1
  simp only [hardMass,baseSum]

theorem badLaw (i : Cell) {u : ℝ} (ha : 0 ≤ u) (hb : u ≤ 1) : prob (poison i u) := by
  constructor
  · intro o
    unfold poison; split_ifs <;> linarith
  rw [Fintype.sum_prod_type]
  simp [poison]

theorem changeValue (hk : 0 < κ) (s : Bool) {i : Cell} (hi : w i = 1) (t : ℝ) :
    value s w (hard κ i t)-value s w (hard κ i 0) = (if s then 1/2 else 1)*t := by
  unfold value
  rw [← sum_sub_distrib,sum_eq_single i]
  · have a (u : ℝ) : freq (hard κ i u) i = 1/2+u := by
      unfold freq
      rw [hardMass]
      simp [hard,tilt,base]
      field_simp
    have f (u : ℝ) : factor s (hard κ i u) i.1 = if s then 1/2 else 1 := by
      unfold factor
      rw [hardMass,hardMass]
      rcases i with ⟨x,(_|_)⟩ <;> simp [base]
    simp only [term,a,f,hi]
    ring
  · intro j _ hj
    simp [term,factor,freq,hardMass,hard,tilt,hj]
  simp

theorem second (κ : ℝ) (i : Cell) (t : ℝ) :
    ∑ o, hard κ i 0 o * tilt i t o ^ 2 = 1+4*κ*t^2 := by
  have h (j : Cell) : ∑ b, hard κ i 0 (j,b) * tilt i t (j,b)^2 =
      base κ i j + if j = i then 4*κ*t^2 else 0 := by
    by_cases e : j = i
    · subst j; simp [hard,tilt,base]; ring
    simp [hard,tilt,e]; ring
  rw [Fintype.sum_prod_type]
  simp only [h,sum_add_distrib,baseSum]
  simp

theorem overlapTest (hg : uniform n κ ε s w R) (he : 0 ≤ ε) (hu : ε ≤ 1)
    {p' q' : Law} (hp : design p κ) (hp' : design p' κ) (hq : prob q) (hq' : prob q')
    (ov : 3/4 ≤ ∑ x, min (iid n (mix ε p q) x) (iid n (mix ε p' q') x)) :
    3*(value s w p'-value s w p)^2 ≤ 16*R := by
  obtain ⟨E,hE⟩ := hg
  let a := value s w p
  let b := value s w p'
  let P := mix ε p q
  let Q := mix ε p' q'
  have pt (x : Sample n) : min (iid n P x) (iid n Q x)*(b-a)^2 ≤
      2*(iid n P x*(E x-a)^2)+2*(iid n Q x*(E x-b)^2) := by
    have nn : 0 ≤ min (iid n P x) (iid n Q x) := le_min
      (prod_nonneg fun _ _ => (mixed hp.1 hq he hu).1 _) (prod_nonneg fun _ _ => (mixed hp'.1 hq' he hu).1 _)
    have le : (b-a)^2 ≤ 2*(E x-a)^2 + 2*(E x-b)^2 := by
      nlinarith [sq_nonneg (2*E x-a-b)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    linarith [mul_le_mul_of_nonneg_right (min_le_left (iid n P x) (iid n Q x)) (sq_nonneg (E x-a)),
      mul_le_mul_of_nonneg_right (min_le_right (iid n P x) (iid n Q x)) (sq_nonneg (E x-b))]
  have v := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at v
  have l := hE p q hp hq
  have u := hE p' q' hp' hq'
  unfold risk at l u
  unfold a b P Q at v
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (value s w p'-value s w p))]

theorem testGap (hg : uniform n κ ε s w R) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hk : 0 < κ) (hκ : κ ≤ 1/4) {i : Cell} (hi : w i = 1) {t : ℝ} (ht : 0 ≤ t) (hv : t ≤ 1/2)
    {q' : Law} (hq : prob q) (hq' : prob q')
    (ov : 3/4 ≤ ∑ x, min (iid n (mix ε (hard κ i 0) q) x) (iid n (mix ε (hard κ i t) q') x)) :
    3*t^2 ≤ 64*R := by
  have a := overlapTest hg he hu (hardLaw hk hκ i le_rfl (by norm_num))
    (hardLaw hk hκ i ht hv) hq hq' ov
  rw [changeValue hk s hi] at a
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at a <;> linarith [sq_nonneg t]

theorem sampling (hg : uniform n κ ε s w R) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hk : 0 < κ) (hκ : κ ≤ 1/4) (hn : 0 < (n:ℝ)) {i : Cell} (hi : w i = 1) :
    3*min 1 (1/((n:ℝ)*κ)) ≤ 4096*R := by
  let m := min 1 (1/((n:ℝ)*κ))
  let t := Real.sqrt m/8
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t^2 = m/64 := by unfold t; rw [div_pow,Real.sq_sqrt hm]; norm_num
  have hv : t ≤ 1/2 := by nlinarith [show m ≤ 1 from min_le_left _ _]
  have a := (hardLaw hk hκ i le_rfl (by norm_num)).1
  have b := (hardLaw hk hκ i ht hv).1
  have eq : (fun o => hard κ i 0 o * tilt i t o) = hard κ i t := by
    funext o
    simp [hard,tilt]
  have d := productOverlap n (hard κ i 0) (tilt i t) a.1 a.2
    (by rw [eq]; exact b.2) (by
      rw [second,hs]
      have z := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*κ)).mp
        (show m ≤ 1/((n:ℝ)*κ) from min_le_right _ _)
      linarith)
  rw [eq] at d
  have self (p : Law) : mix ε p p = p := by funext o; unfold mix; ring
  have v := testGap hg he hu hk hκ hi ht hv a b (by rw [self,self]; exact d)
  rw [hs] at v
  change 3*m ≤ _
  linarith

theorem contamination (hg : uniform n κ ε s w R) (he : 0 < ε) (hu : ε ≤ 1)
    (hk : 0 < κ) (hκ : κ ≤ 1/4) {i : Cell} (hi : w i = 1) :
    3*min 1 ((ε/κ)^2) ≤ 256*R := by
  let t := min 1 (ε/κ)/2
  have ht : 0 ≤ t := by unfold t; positivity
  have hv : t ≤ 1/2 := by unfold t; gcongr; exact min_le_left _ _
  have h : κ*t ≤ ε := by
    have v := (le_div_iff₀ hk).mp (show 2*t ≤ ε/κ by
      unfold t; linarith [min_le_right (1:ℝ) (ε/κ)])
    nlinarith
  let u := (1-ε)*κ*t/ε
  have a : 0 ≤ u := div_nonneg (mul_nonneg (mul_nonneg (by linarith) hk.le) ht) he.le
  have b : u ≤ 1 := (div_le_one he).mpr (by linarith [mul_nonneg he.le (mul_nonneg hk.le ht)])
  have eq : mix ε (hard κ i 0) (poison i u) = mix ε (hard κ i t) (poison i 0) := by
    have l : ε*u = (1-ε)*κ*t := mul_div_cancel₀ _ he.ne'
    funext o
    rcases o with ⟨j,y⟩
    by_cases e : j = i
    · subst j
      cases y <;> simp [mix,hard,poison,base,tilt] <;> linarith
    simp [mix,hard,poison,tilt,e]
  have m := mixed (hardLaw hk hκ i ht hv).1 (badLaw i le_rfl zero_le_one) he.le hu
  have d := testGap hg he.le hu hk hκ hi ht hv (badLaw i a b) (badLaw i le_rfl zero_le_one)
    (by rw [eq]; simp only [min_self,total,m.2,one_pow]; norm_num)
  have l : min 1 ((ε/κ)^2) ≤ 4*t^2 := by
    unfold t
    rcases le_total (1:ℝ) (ε/κ) with h'|h'
    · rw [min_eq_left h']; linarith [min_le_left (1:ℝ) ((ε/κ)^2)]
    rw [min_eq_right h']; linarith [min_le_right (1:ℝ) ((ε/κ)^2)]
  linarith

theorem lower (hg : uniform n κ ε s w R) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hk : 0 < κ) (hκ : κ ≤ 1/4) (hn : 0 < (n:ℝ)) (hw : admissible w) :
    rate n κ ε / 1536 ≤ R := by
  obtain ⟨i,hi⟩ := hw.2
  have a := sampling hg he hu hk hκ hn hi
  have z := le_min zero_le_one (show 0 ≤ 1/((n:ℝ)*κ) by positivity)
  unfold rate
  rcases he.eq_or_lt with e|e
  · rw [← e,zero_div,zero_pow (by decide : 2 ≠ 0),min_eq_right zero_le_one]; linarith
  linarith [contamination hg e hu hk hκ hi]


theorem optimality (hn : 0 < (n:ℝ)) (s : Bool) (hw : admissible w) : optimal n s w :=
  ⟨⟨fun x => value s w (emp x),fun _ _ hk hκ he hu _ _ hp hq =>
    upper hn hw s hk hκ he hu hp hq⟩,
    fun _ _ hk hκ he hu _ hg => lower hg he hu hk hκ hn hw⟩

end Boundless.Curated.CS_H_CI_0044

open Boundless.Curated.CS_H_CI_0044 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0044.OpenProblem := by
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨optimality h true ?_,fun x => optimality h false ?_,fun π => optimality h true ?_⟩
  · exact ⟨fun i => by unfold ate; split <;> norm_num,⟨(true,true),rfl⟩⟩
  · exact ⟨fun i => by unfold cate ate; split_ifs <;> norm_num,⟨(x,true),by simp [cate,ate]⟩⟩
  · exact ⟨fun i => by unfold policy; split <;> norm_num,⟨(true,π true),by simp [policy]⟩⟩

#print axioms BR.solution

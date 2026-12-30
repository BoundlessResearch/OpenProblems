import Boundless.Problems.Curated.CS_H_CI_0030
/- CS-H-CI-0030. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0030
open Finset

def fits (a : Arm) (m x : ℝ) := 0 ≤ x ∧ x ≤ a.yes ∧ 0 ≤ m-x ∧ m-x ≤ a.no

def fill (a b : Arm) (m x y : ℝ) : Table
  | some true, some true => min x y
  | some true, some false => x - min x y
  | some false, some true => y - min x y
  | some false, some false => m - x - y + min x y
  | some true, none => a.yes-x
  | some false, none => a.no-(m-x)
  | none, some true => b.yes-y
  | none, some false => b.no-(m-y)
  | none, none => m-gap a b

theorem realize {a b : Arm} {m x y : ℝ} (hm : 0 < m) (hg : gap a b ≤ m)
    (hx : fits a m x) (hy : fits b m y) :
    (x+y)/m-1 ∈ identified a b := by
  obtain ⟨x0,x1,x2,x3⟩ := hx
  obtain ⟨y0,y1,y2,y3⟩ := hy
  have hb : block (fill a b m x y) = m := by simp [block,fill]
  refine ⟨fill a b m x y,⟨?_,?_,?_⟩,by rwa [hb],?_⟩
  · have hmin := min_le_left x y
    have hmin2 := min_le_right x y
    have hc : 0 ≤ min x y := le_min x0 y0
    have hd : 0 ≤ m-x-y+min x y := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; linarith
      rw [min_eq_right h]; linarith
    rintro (_|(_|_)) (_|(_|_)) <;> simp only [fill] <;> linarith
  · rintro (_|(_|_)) <;> simp [fill,prob,gap,size]; ring
  · rintro (_|(_|_)) <;> simp [fill,prob,gap,size] <;> ring
  simp [effect,hb,fill]

theorem ratio {x m g u : ℝ} (hm : 0 < m) (hg : g ≤ m)
    (hx : 0 ≤ x) (hx' : x ≤ m) (hu : x ≤ u) : x/m ≤ cap u g := by
  have h1 : x/m ≤ 1 := (div_le_one hm).mpr hx'
  unfold cap
  split
  · split
    · exact h1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
  exact le_min h1 ((div_le_div_of_nonneg_right hu hm.le).trans
    (div_le_div_of_nonneg_left (hx.trans hu) (by linarith) hg))

theorem outer (a b : Arm) : identified a b ⊆ Set.Icc (low a b) (high a b) := by
  rintro _ ⟨T,⟨h,r,c⟩,hm,rfl⟩
  let m := block T
  let x := T (some true) (some true) + T (some true) (some false)
  let y := T (some true) (some true) + T (some false) (some true)
  have r1 := r (some true)
  have r0 := r (some false)
  have c1 := c (some true)
  have c0 := c (some false)
  have rn := r none
  simp [prob,size] at r1 r0 c1 c0 rn
  have g : gap a b ≤ m := by
    simp [m,block,gap,size]
    linarith [h none none]
  have fx : fits a m x := by
    simp [fits,m,block,x]
    constructor
    · exact add_nonneg (h _ _) (h _ _)
    refine ⟨by linarith [h (some true) none],?_,by linarith [h (some false) none]⟩
    linarith [h (some false) (some true),h (some false) (some false)]
  have fy : fits b m y := by
    simp [fits,m,block,y]
    constructor
    · exact add_nonneg (h _ _) (h _ _)
    refine ⟨by linarith [h none (some true)],?_,by linarith [h none (some false)]⟩
    linarith [h (some true) (some false),h (some false) (some false)]
  have hx := ratio hm g fx.1 (by linarith [fx.2.2.1]) fx.2.1
  have hy := ratio hm g fy.1 (by linarith [fy.2.2.1]) fy.2.1
  have ax := ratio hm g fx.2.2.1 (by linarith [fx.1]) fx.2.2.2
  have ay := ratio hm g fy.2.2.1 (by linarith [fy.1]) fy.2.2.2
  change 0 < m at hm
  rw [show effect T = (x+y)/m-1 by simp [effect,x,y,m],add_div]
  rw [sub_div,div_self hm.ne'] at ax ay
  exact ⟨by unfold low; linarith,by unfold high; linarith⟩

def posPart (x : ℝ) := if 0 < x then x else 1

theorem capScale {x g m : ℝ} (hx : 0 ≤ x) (hm : 0 < m)
    (he : g = m ∨ (g ≤ 0 ∧ m ≤ posPart x)) :
    cap x g * m = min m x := by
  rcases he with rfl|⟨hg,h⟩
  · rcases le_total x g with h|h
    · simp [cap,not_le.mpr hm,min_eq_right h,min_eq_right ((div_le_one hm).mpr h),hm.ne']
    simp [cap,not_le.mpr hm,min_eq_left h,min_eq_left ((one_le_div hm).mpr h)]
  unfold posPart at h
  by_cases e : 0 < x
  · rw [ite_eq_left e] at h
    simp [cap,hg,e,min_eq_left h]
  have z : x = 0 := le_antisymm (not_lt.mp e) hx
  simp [cap,hg,z,min_eq_right hm.le]

theorem sharp (a b : Arm) (ha : valid a) (hb : valid b) :
    identified a b = Set.Icc (low a b) (high a b) := by
  let g := gap a b
  let L := min (min (posPart a.yes) (posPart a.no)) (min (posPart b.yes) (posPart b.no))
  let m := if 0 < g then g else min L (min (size a) (size b))
  have pp (x) : 0 < posPart x := by unfold posPart; split <;> linarith
  have hm : 0 < m := by
    unfold m
    split
    · assumption
    simp [L,pp,ha.2.2.1,hb.2.2.1]
  have gm : gap a b ≤ m := by
    change g ≤ m
    by_cases e : 0 < g
    · simp [m,e]
    linarith
  have ma : m ≤ size a ∧ m ≤ size b := by
    unfold m
    split
    · unfold g gap
      constructor <;> linarith [ha.2.2.2,hb.2.2.2]
    exact le_min_iff.mp (min_le_right _ _)
  have scale (x : ℝ) (hx : 0 ≤ x) (hl : L ≤ posPart x) : cap x g * m = min m x := by
    apply capScale hx hm
    by_cases e : 0 < g
    · exact Or.inl (by simp [m,e])
    exact Or.inr ⟨not_lt.mp e,by simp only [m,ite_eq_right e]; exact (min_le_left _ _).trans hl⟩
  have h1 := scale a.yes ha.1 (by unfold L; exact (min_le_left _ _).trans (min_le_left _ _))
  have h2 := scale a.no ha.2.1 (by unfold L; exact (min_le_left _ _).trans (min_le_right _ _))
  have h3 := scale b.yes hb.1 (by unfold L; exact (min_le_right _ _).trans (min_le_left _ _))
  have h4 := scale b.no hb.2.1 (by unfold L; exact (min_le_right _ _).trans (min_le_right _ _))
  have interval (c : Arm) (hc : valid c) (hs : m ≤ size c) : m-min m c.no ≤ min m c.yes := by
    unfold size at hs
    exact le_min (by linarith [le_min hm.le hc.2.1]) (by
      rw [sub_le_comm]; exact le_min (by linarith [hc.1]) (by linarith))
  refine Set.Subset.antisymm (outer a b) ?_
  rintro v ⟨hl,hu⟩
  change 1-cap a.no g-cap b.no g ≤ v at hl
  change v ≤ cap a.yes g + cap b.yes g - 1 at hu
  let t := (v+1)*m
  have lo : m-min m a.no+(m-min m b.no) ≤ t := by
    unfold t
    linarith [mul_le_mul_of_nonneg_right hl hm.le]
  have hi : t ≤ min m a.yes + min m b.yes := by
    unfold t
    linarith [mul_le_mul_of_nonneg_right hu hm.le]
  let x := min (min m a.yes) (t-(m-min m b.no))
  have xa : m-min m a.no ≤ x := le_min (interval a ha ma.1) (by linarith)
  have xb : t-min m b.yes ≤ x := le_min (by linarith) (by linarith [interval b hb ma.2])
  have ok (c : Arm) (u : ℝ) (h : m-min m c.no ≤ u) (e : u ≤ min m c.yes) : fits c m u :=
    ⟨by linarith [min_le_left m c.no],e.trans (min_le_right _ _),
      by linarith [e.trans (min_le_left _ _)],by linarith [min_le_right m c.no]⟩
  have fx := ok a x xa (min_le_left _ _)
  have fy := ok b (t-x) (by linarith [show x ≤ t-(m-min m b.no) from min_le_right _ _]) (by linarith)
  have eq := realize hm gm fx fy
  rwa [show (x+(t-x))/m-1 = v by rw [add_sub_cancel,show t = (v+1)*m from rfl,
    mul_div_cancel_right₀ _ hm.ne',add_sub_cancel_right]] at eq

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

theorem rowLaw (a b : Arm) (ha : valid a) (hb : valid b) :
    (∀ o, 0 ≤ row a b o) ∧ ∑ o, row a b o = 1 := by
  constructor
  · rintro ⟨(_|_),(_|(_|_))⟩ <;> simp [row,prob] <;>
      linarith [ha.1,ha.2.1,ha.2.2.2,hb.1,hb.2.1,hb.2.2.2]
  rw [Fintype.sum_prod_type]
  simp [row,prob,size]
  ring

theorem perturb (x y d e c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 < c) (hd : c ≤ d) (he : c ≤ e) :
    c * (cap x d - cap y e) ≤ |x-y| + |d-e| := by
  have pd := hc.trans_le hd
  have pe := hc.trans_le he
  have nx : 0 ≤ cap x d := by simp [cap,not_le.mpr pd,div_nonneg hx pd.le]
  have ux : cap x d ≤ 1 := by simp [cap,not_le.mpr pd]
  have xy := capScale hy pe (Or.inl rfl)
  have xx := capScale hx pd (Or.inl rfl)
  by_cases eq : y ≤ e
  · rw [min_eq_right eq] at xy
    have h1 := min_le_right d x
    have h2 : cap x d * (e-d) ≤ |d-e| := by
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) nx).trans
        (mul_le_of_le_one_left (abs_nonneg _) ux)
    rcases le_total (cap x d) (cap y e) with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)).trans (by positivity)
    linarith [le_abs_self (x-y),mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]
  have cy : cap y e = 1 := by
    simp [cap,not_le.mpr pe,(one_le_div pe).mpr (not_le.mp eq).le]
  rw [cy]
  exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr ux)).trans (by positivity)

def emp {n : ℕ} (x : Fin n → Obs) (z : Obs → ℝ) := (∑ i, z (x i))/(n:ℝ)
def mark (i k : Bool) (o : Obs) : ℝ := if o = (i,some k) then 2 else 0
def sign (o : Obs) : ℝ := if o.2 = none then -1 else 1
def cell (a : Arm) (k : Bool) := if k then a.yes else a.no

def est {n : ℕ} (κ : ℝ) (x : Fin n → Obs) (i k : Bool) :=
  cap (emp x (mark i k)) (max κ (emp x sign))

theorem mse {n : ℕ} (hn : 0 < (n:ℝ)) (p z : Obs → ℝ) (hp : ∀ i, 0 ≤ p i)
    (sp : ∑ i, p i = 1) (hz : ∀ i, z i ^ 2 ≤ 4) :
    ∑ x, iid n p x * (emp x z - mean p z)^2 ≤ 4/(n:ℝ) := by
  have h := variance p z sp n
  have b : ∑ i, p i*z i^2 ≤ 4 := calc
    _ ≤ ∑ i, p i * 4 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hp i)
    _ = _ := by rw [← sum_mul,sp,one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [mul_sum]
  have eq (x : Fin n → Obs) : (n:ℝ)^2 * (iid n p x * (emp x z - mean p z)^2) =
      iid n p x * ((∑ i, z (x i)) - (n:ℝ)*mean p z)^2 := by
    unfold emp
    field_simp
  simp_rw [eq]
  exact h.trans ((mul_le_mul_of_nonneg_left b hn.le).trans (by field_simp; exact le_rfl))

theorem boundRatio {n : ℕ} (hn : 0 < (n:ℝ)) {κ : ℝ} (hk : 0 < κ)
    (a b : Arm) (ha : valid a) (hb : valid b) (hg : κ ≤ gap a b) (i k : Bool) :
    ∑ x, iid n (row a b) x * (est κ x i k - cap (cell (if i then b else a) k) (gap a b))^2
      ≤ 16 / ((n:ℝ)*κ^2) := by
  let p := row a b
  obtain ⟨hp,sp⟩ := rowLaw a b ha hb
  have ms : mean p sign = gap a b := by
    unfold mean
    rw [Fintype.sum_prod_type]
    simp [p,sign,row,prob,gap,size]
    ring
  have mc : mean p (mark i k) = cell (if i then b else a) k := by
    unfold mean
    rw [Fintype.sum_prod_type]
    cases i <;> cases k <;> simp [p,mark,row,prob,cell]
  have h1 := mse hn p (mark i k) hp sp (fun o => by unfold mark; split <;> norm_num)
  have h2 := mse hn p sign hp sp (fun o => by unfold sign; split <;> norm_num)
  rw [← mc,← ms]
  rw [← ms] at hg
  have nn : 0 ≤ mean p (mark i k) := by
    rw [mc]
    cases i <;> cases k <;> simp [cell,ha.1,ha.2.1,hb.1,hb.2.1]
  have pt (x : Fin n → Obs) :
      κ^2 * (est κ x i k - cap (mean p (mark i k)) (mean p sign))^2 ≤
      2*(emp x (mark i k) - mean p (mark i k))^2 + 2*(emp x sign - mean p sign)^2 := by
    have nx : 0 ≤ emp x (mark i k) := div_nonneg
      (sum_nonneg fun j _ => by unfold mark; split <;> norm_num) hn.le
    have hc : |max κ (emp x sign) - mean p sign| ≤ |emp x sign - mean p sign| := by
      rw [abs_le]
      rcases le_total κ (emp x sign) with h|h
      · rw [max_eq_right h]
        exact abs_le.mp le_rfl
      rw [max_eq_left h]
      constructor <;> linarith [neg_le_abs (emp x sign - mean p sign),abs_nonneg (emp x sign - mean p sign)]
    have h := perturb _ _ _ _ _ nx nn hk (le_max_left κ (emp x sign)) hg
    have g := perturb _ _ _ _ _ nn nx hk hg (le_max_left κ (emp x sign))
    rw [abs_sub_comm (mean p (mark i k)),abs_sub_comm (mean p sign)] at g
    let u := emp x (mark i k) - mean p (mark i k)
    let v := emp x sign - mean p sign
    have aa : |κ*(est κ x i k - cap (mean p (mark i k)) (mean p sign))| ≤ |u| + |v| := by
      unfold est u v
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have bb := pow_le_pow_left₀ (abs_nonneg _) aa 2
    rw [sq_abs,mul_pow] at bb
    apply bb.trans
    change (|u|+|v|)^2 ≤ 2*u^2+2*v^2
    nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  rw [mul_sum]
  have q := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (pt x) (show 0 ≤ iid n p x from prod_nonneg fun j _ => hp _)
  simp only [mul_add, mul_left_comm (iid n p _) (κ^2),mul_left_comm (iid n p _) 2,
    sum_add_distrib,← mul_sum] at q
  rw [← mul_sum]
  have he : κ^2 * (16 / ((n:ℝ)*κ^2)) = 4*(4/(n:ℝ)) := by field_simp; ring
  rw [he]
  exact q.trans (by linarith)

theorem upper {n : ℕ} (hn : 0 < (n:ℝ)) {κ : ℝ} (hk : 0 < κ) :
    guarantee n κ (64*rate n κ) := by
  unfold rate
  rcases le_total 1 (1/((n:ℝ)*κ^2)) with h|h
  · rw [min_eq_left h]
    refine ⟨fun _ _ => 0,fun a b ha hb hg k => ?_⟩
    obtain ⟨hp,sp⟩ := rowLaw a b ha hb
    have hg' := hk.trans_le hg
    have bd (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cap x (gap a b) ∧ cap x (gap a b) ≤ 1 := by
      simp [cap,not_le.mpr hg',div_nonneg hx hg'.le]
    have he : |endpoint a b k| ≤ 1 := by
      cases k <;> simp only [endpoint,low,high,ite_true,Bool.false_eq_true,ite_false,abs_le] <;>
        constructor <;> linarith [bd _ ha.1,bd _ ha.2.1,bd _ hb.1,bd _ hb.2.1]
    unfold risk
    rw [← sum_mul,total,sp,one_pow]
    nlinarith [sq_abs (endpoint a b k),abs_nonneg (endpoint a b k)]
  rw [min_eq_right h]
  let E := fun (x : Fin n → Obs) (k : Bool) =>
    if k then est κ x false k + est κ x true k - 1 else 1 - est κ x false k - est κ x true k
  refine ⟨E,fun a b ha hb hg k => ?_⟩
  let z := fun (i : Bool) (x : Fin n → Obs) => est κ x i k - cap (cell (if i then b else a) k) (gap a b)
  have step (x : Fin n → Obs) :
      (E x k - endpoint a b k)^2 ≤ 2*(z false x)^2 + 2*(z true x)^2 := by
    have v : (E x k - endpoint a b k)^2 = (z false x + z true x)^2 := by
      cases k <;> simp [endpoint,E,z,cell,low,high] <;> ring
    rw [v]
    nlinarith [sq_nonneg (z false x-z true x)]
  have q := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (step x) (show 0 ≤ iid n (row a b) x from
      prod_nonneg fun j _ => (rowLaw a b ha hb).1 _)
  simp only [mul_add,mul_left_comm (iid n (row a b) _) 2,sum_add_distrib,← mul_sum] at q
  apply q.trans
  unfold z
  have r := boundRatio hn hk a b ha hb hg false k
  have s := boundRatio hn hk a b ha hb hg true k
  simp only [div_eq_mul_inv] at r s ⊢
  linarith

theorem testing {n : ℕ} {κ B : ℝ} (hg : guarantee n κ B)
    (a a' b : Arm) (ha : valid a) (ha' : valid a') (hb : valid b)
    (g : Obs → ℝ) (h : κ ≤ gap a b) (h' : κ ≤ gap a' b)
    (he : ∀ o, row a' b o = row a b o * g o)
    (hs : (n:ℝ)*((∑ o, row a b o * g o^2)-1) ≤ 1/16) :
    3*(high a b - high a' b)^2 ≤ 16*B := by
  obtain ⟨E,hE⟩ := hg
  obtain ⟨hp,sp⟩ := rowLaw a b ha hb
  obtain ⟨hq,sq⟩ := rowLaw a' b ha' hb
  have ov := productOverlap n (row a b) g hp sp (by simp_rw [← he]; exact sq) hs
  simp_rw [← he] at ov
  have pt (x : Fin n → Obs) :
      min (iid n (row a b) x) (iid n (row a' b) x)*(high a b - high a' b)^2 ≤
      2*(iid n (row a b) x*(E x true-high a b)^2)+
      2*(iid n (row a' b) x*(E x true-high a' b)^2) := by
    let p := iid n (row a b) x
    let q := iid n (row a' b) x
    have nn : 0 ≤ min p q := le_min (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)
    have le : (high a b - high a' b)^2 ≤ 2*(E x true-high a b)^2 + 2*(E x true-high a' b)^2 := by
      nlinarith [sq_nonneg (2*E x true-high a b-high a' b)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    change _ ≤ 2*(p*_)+2*(q*_)
    linarith [mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg (E x true-high a b)),
      mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg (E x true-high a' b))]
  have w := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at w
  have l := hE a b ha hb h true
  have r := hE a' b ha' hb h' true
  simp only [risk,endpoint,ite_true] at l r
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (high a b-high a' b))]

theorem small {n : ℕ} {κ B t : ℝ} (hg : guarantee n κ B) (hk : 0 < κ) (hs : κ ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/8) (hn : (n:ℝ)*(κ*t)^2 ≤ 1/64) :
    3*(t/4)^2 ≤ 16*B := by
  let u := κ*t
  have up : 0 ≤ u := by unfold u; positivity
  have ub : u ≤ 1/8 := by unfold u; nlinarith
  let a : Arm := ⟨0,1/2⟩
  let a' : Arm := ⟨0,1/2+u⟩
  let b : Arm := ⟨κ/2,1/2+κ/2⟩
  let g := fun o : Obs => if o.1 then (1:ℝ) else if o.2 = none then 1-2*u else 1+2*u
  have e : gap a b = κ := by simp [gap,size,a,b]; ring
  have e' : gap a' b = κ+u := by simp [gap,size,a',b]; ring
  have v := testing hg a a' b (by norm_num [a,valid,size])
    (by refine ⟨?_,?_,?_,?_⟩ <;> simp only [a',size] <;> linarith)
    (by refine ⟨?_,?_,?_,?_⟩ <;> simp only [b,size] <;> linarith) g
    e.ge (by rw [e']; linarith) (by
      rintro ⟨(_|_),(_|(_|_))⟩ <;> simp [row,a,a',b,prob,g,size] <;> ring) (by
      rw [Fintype.sum_prod_type]
      simp [row,a,b,prob,g,size]
      change (n:ℝ)*u^2 ≤ 1/64 at hn
      linarith)
  have eq : high a b - high a' b = 1/2 - (κ/2)/(κ+u) := by
    have hp := hk.trans_le (le_add_of_nonneg_right up)
    unfold high
    rw [e,e']
    have hq : (κ/2)/(κ+u) ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hr : (κ/2)/κ = 1/2 := by field_simp
    norm_num [cap,not_le.mpr hk,not_le.mpr hp,a,a',b,hr,hq]
    ring
  rw [eq] at v
  have le : t/4 ≤ 1/2 - (κ/2)/(κ+u) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < κ+u)]
    unfold u
    nlinarith [mul_nonneg hk.le (mul_nonneg ht (show 0 ≤ 1-t by linarith))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2)
    (by norm_num : (0:ℝ) ≤ 3)).trans v

theorem large {n : ℕ} {κ B t : ℝ} (hg : guarantee n κ B) (hk : κ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/8) (hn : (n:ℝ)*(t/2)^2 ≤ 1/64) :
    3*(t/4)^2 ≤ 16*B := by
  let a : Arm := ⟨1/2,1/2⟩
  let a' : Arm := ⟨1/2+t/2,1/2-t/2⟩
  let b : Arm := ⟨0,1⟩
  let g := fun o : Obs => if o.1 then (1:ℝ) else if o.2 = some true then 1+t else 1-t
  have e : gap a b = 1 := by norm_num [gap,size,a,b]
  have e' : gap a' b = 1 := by simp [gap,size,a',b]; ring
  have v := testing hg a a' b (by norm_num [a,valid,size])
    (by refine ⟨?_,?_,?_,?_⟩ <;> simp only [a',size] <;> linarith)
    (by norm_num [b,valid,size]) g (by rwa [e]) (by rwa [e']) (by
      rintro ⟨(_|_),(_|(_|_))⟩ <;> simp [row,a,a',b,prob,g,size] <;> ring) (by
      rw [Fintype.sum_prod_type]
      simp [row,a,b,prob,g,size]
      linarith)
  unfold high at v
  rw [e,e'] at v
  norm_num [cap,a,a',b,min_eq_right (by linarith : 1/2+t/2 ≤ 1)] at v
  nlinarith [sq_nonneg t]

theorem lower {n : ℕ} (hn : 0 < (n:ℝ)) {κ B : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hg : guarantee n κ B) : rate n κ / 8192 ≤ B := by
  let t := Real.sqrt (rate n κ) / 8
  have rp : 0 ≤ rate n κ := le_min zero_le_one (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  have sq : t^2 = rate n κ / 64 := by unfold t; rw [div_pow,Real.sq_sqrt rp]; norm_num
  have ht' : t ≤ 1/8 := by nlinarith [show rate n κ ≤ 1 from min_le_left _ _]
  have h : (n:ℝ)*(κ*t)^2 ≤ 1/64 := by
    rw [mul_pow,sq]
    have q := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*κ^2)).mp
      (show rate n κ ≤ 1/((n:ℝ)*κ^2) from min_le_right _ _)
    linarith
  have b : 3*(t/4)^2 ≤ 16*B := by
    rcases le_total κ (1/2) with e|e
    · exact small hg hk e ht ht' h
    apply large hg hk' ht ht'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by nlinarith : t/2 ≤ κ*t) 2) hn.le).trans h
  linarith

theorem existsEffect (a b : Arm) (ha : valid a) (hb : valid b) : (identified a b).Nonempty := by
  let m := min (size a) (size b)
  have f (c : Arm) (hc : valid c) (h : m ≤ size c) : fits c m (min m c.yes) := by
    unfold size at h
    have hm := lt_min ha.2.2.1 hb.2.2.1
    exact ⟨le_min hm.le hc.1,min_le_right _ _,sub_nonneg.mpr (min_le_left _ _),
      by rw [sub_le_comm]; exact le_min (by linarith [hc.2.1]) (by linarith)⟩
  have e : gap a b ≤ m := by
    unfold gap
    exact le_min (by linarith [hb.2.2.2]) (by linarith [ha.2.2.2])
  exact ⟨_,realize (lt_min ha.2.2.1 hb.2.2.1) e (f a ha (min_le_left _ _)) (f b hb (min_le_right _ _))⟩

theorem noUniform {n : ℕ} (hn : 0 < (n:ℝ)) {B : ℝ} (h : guarantee n 0 B) :
    1/8192 ≤ B := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  let κ := 1/(n:ℝ)
  have kp : 0 < κ := by unfold κ; positivity
  have ku : κ ≤ 1 := (div_le_one hn).mpr one
  have g : guarantee n κ B := by
    obtain ⟨E,e⟩ := h
    exact ⟨E,fun a b ha hb hg => e a b ha hb (kp.le.trans hg)⟩
  have hb := lower hn kp ku g
  have eq : rate n κ = 1 := by
    unfold rate
    rw [min_eq_left]
    apply (one_le_div (by positivity : 0 < (n:ℝ)*κ^2)).mpr
    rw [pow_two,← mul_assoc,show (n:ℝ)*κ = 1 by unfold κ; field_simp,one_mul]
    exact ku
  rwa [eq] at hb


end Boundless.Curated.CS_H_CI_0030

open Boundless.Curated.CS_H_CI_0030 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0030.OpenProblem := by
  refine ⟨fun a b ha hb => ⟨existsEffect a b ha hb,sharp a b ha hb⟩,?_⟩
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨fun _ hk hu => ⟨upper h hk,fun _ => lower h hk hu⟩,fun _ => noUniform h⟩

#print axioms BR.solution

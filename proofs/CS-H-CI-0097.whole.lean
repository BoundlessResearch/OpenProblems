import Boundless.Problems.Curated.CS_H_CI_0097
/- CS-H-CI-0097. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0097
open Finset

theorem masses {p : Law} (h : prob p) : mass p false + mass p true = 1 := by
  have e := h.2
  rw [Fintype.sum_prod_type] at e
  simp at e
  unfold mass
  linarith

theorem db {p : Law} (h : prob p) : 0 ≤ discord p ∧ discord p ≤ 1 := by
  have e := masses h
  unfold mass at e
  unfold discord
  exact ⟨add_nonneg (h.1 _) (h.1 _),by linarith [h.1 (false,false),h.1 (true,false)]⟩

theorem fb {p : Law} (h : prob p) (y : Bool) : freq p y ∈ Set.Icc (0:ℝ) 1 := by
  have a := h.1 (y,true)
  have b := h.1 (y,false)
  unfold freq mass
  refine ⟨div_nonneg a (add_nonneg a b),?_⟩
  rcases (add_nonneg a b).eq_or_lt with e|e
  · rw [← e,div_zero]; norm_num
  exact (div_le_one e).mpr (by linarith)

theorem bounds {p q u v : Law} {s : Bool} (h : allows s p q u v) :
    extreme s p true ≤ discord q ∧ discord q ≤ extreme s p false := by
  cases s
  · exact db h.1
  obtain ⟨e,_⟩ := h.2.2.2 rfl
  have hn (y) : 0 ≤ mass q y := add_nonneg (h.1.1 _) (h.1.1 _)
  have w (x : ℝ) : mass q false*x + mass q true*x = x := by
    rw [← add_mul,masses h.1,one_mul]
  unfold discord
  rw [e,e]
  constructor
  · exact (w _).symm.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (hn false))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (hn true)))
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hn false))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (hn true))).trans (w _).le

def point (y : Bool) (x : ℝ) (o : Obs) : ℝ :=
  if o.1 = y then (if o.2 then x else 1-x) else 0

theorem ends (s : Bool) {p : Law} (hp : prob p) (k : Bool) :
    ∃ q, prob q ∧ (s = true → ∀ y, q (y,true) = mass q y * freq p y) ∧
      discord q = extreme s p k := by
  have row (y : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      prob (point y x) ∧ discord (point y x) = x := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro o
      unfold point
      split_ifs <;> linarith [hx.1,hx.2]
    · rw [Fintype.sum_prod_type]
      cases y <;> simp [point]
    cases y <;> simp [discord,point]
  cases s
  · let x : ℝ := if k then 0 else 1
    have a := row false x (by cases k <;> norm_num [x])
    exact ⟨_,a.1,by simp,a.2⟩
  have hit : ∃ y, freq p y = extreme true p k := by
    cases k <;> simp only [extreme,Bool.false_eq_true,ite_true,ite_false]
    · rcases le_total (freq p false) (freq p true) with e|e
      · exact ⟨true,(max_eq_right e).symm⟩
      exact ⟨false,(max_eq_left e).symm⟩
    rcases le_total (freq p false) (freq p true) with e|e
    · exact ⟨false,(min_eq_left e).symm⟩
    exact ⟨true,(min_eq_right e).symm⟩
  obtain ⟨y,hy⟩ := hit
  have a := row y _ (fb hp y)
  refine ⟨_,a.1,?_,a.2.trans hy⟩
  intro _ z
  cases y <;> cases z <;> simp [point,mass]

theorem sharp (s : Bool) {p : Law} (hp : prob p) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    effects s r p = Set.Icc (edge s r p false) (edge s r p true) := by
  have a := hr.1
  have b := sub_nonneg.mpr hr.2
  have w (q u : Law) (hq : prob q) (hu : ∀ o, u o ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ ∑ o, q o*u o ∧ ∑ o, q o*u o ≤ 1 :=
    ⟨sum_nonneg fun o _ => mul_nonneg (hq.1 o) (hu o).1,
      (sum_le_sum fun o _ => mul_le_of_le_one_right (hq.1 o) (hu o).2).trans hq.2.le⟩
  ext t
  constructor
  · rintro ⟨q,u,v,h,rfl⟩
    obtain ⟨l,g⟩ := bounds h
    obtain ⟨x,y⟩ := w p u hp h.2.1
    obtain ⟨z,d⟩ := w q v h.1 h.2.2.1
    simp only [Set.mem_Icc,edge,benefit,ite_true,Bool.false_eq_true,ite_false]
    constructor
    · linarith [mul_nonneg a x,mul_nonneg b z,mul_le_mul_of_nonneg_left g b]
    linarith [mul_le_mul_of_nonneg_left y a,mul_le_mul_of_nonneg_left d b,mul_le_mul_of_nonneg_left l b]
  rintro ⟨l,h⟩
  obtain ⟨k,hk⟩ : ∃ k, t + (r*discord p + (1-r)*extreme s p k) ∈ Set.Icc (0:ℝ) 1 := by
    have br (k) : 0 ≤ r*discord p+(1-r)*extreme s p k ∧
        r*discord p+(1-r)*extreme s p k ≤ 1 := by
      obtain ⟨q,hq,_,e⟩ := ends s hp k
      rw [← e]
      exact ⟨add_nonneg (mul_nonneg a (db hp).1) (mul_nonneg b (db hq).1),
        by linarith [mul_le_mul_of_nonneg_left (db hp).2 a,mul_le_mul_of_nonneg_left (db hq).2 b]⟩
    simp only [edge,ite_true,Bool.false_eq_true,ite_false] at l h
    rcases le_total t 0 with e|e
    · exact ⟨false,by constructor <;> linarith [(br false).2]⟩
    exact ⟨true,by constructor <;> linarith [(br true).1]⟩
  obtain ⟨q,hq,e,d⟩ := ends s hp k
  let c := t + (r*discord p + (1-r)*extreme s p k)
  refine ⟨q,fun _ => c,fun _ => c,⟨hq,fun _ => hk,fun _ => hk,fun he => ⟨e he,rfl⟩⟩,?_⟩
  simp only [benefit,← sum_mul,hp.2,hq.2,d,c]
  ring

theorem shrink (s : Bool) (p : Law) (r : ℝ) :
    0 ≤ spread s p ∧ edge s r p true - edge s r p false = 1 + (1-r)*spread s p := by
  constructor
  · cases s
    · norm_num [spread,extreme]
    exact sub_nonneg.mpr (min_le_max)
  simp only [edge,spread,ite_true,Bool.false_eq_true,ite_false]
  ring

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

theorem splitMass {p : Law} (hp : prob p) (y : Bool) :
    mass p y * freq p y = p (y,true) := by
  unfold freq
  by_cases h : mass p y = 0
  · rw [h,zero_mul]
    unfold mass at h
    linarith [hp.1 (y,true),hp.1 (y,false)]
  exact mul_div_cancel₀ _ h

theorem ratio {p q : Law} (hp : prob p) (hq : prob q) (y : Bool) :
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
    (hp : design p κ) (y : Bool) :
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

theorem upper {n : ℕ} (hn : 0 < (n:ℝ)) {κ : ℝ} (hk : 0 < κ) (s : Bool) (r : ℝ) :
    uniform n s r κ (8 * rate n s r κ) := by
  refine ⟨fun x k => edge s r (emp x) k,fun p hp k => ?_⟩
  let z := fun x : Fin n → Obs => discord (emp x) - discord p
  let v := fun x : Fin n → Obs => extreme s (emp x) k - extreme s p k
  have dz : ∑ x, iid n p x * (z x)^2 ≤ 2/(n:ℝ) := by
    have h := pairBound hn hp.1 (false,true) (true,true) 1 z (by
      intro x
      unfold z discord
      nlinarith [sq_nonneg ((emp x (false,true)-p (false,true)) -
        (emp x (true,true)-p (true,true)))])
    rw [one_mul] at h
    exact h.trans (div_le_div_of_nonneg_right (by
      change 2*discord p ≤ 2
      linarith [(db hp.1).2]) hn.le)
  have dv : ∑ x, iid n p x * (v x)^2 ≤
      (if s then 4*min 1 (1/((n:ℝ)*κ)) else 0) := by
    unfold v
    cases s
    · simp [extreme]
    have h := sum_le_sum (s:=univ) fun (x : Fin n → Obs) _ =>
      mul_le_mul_of_nonneg_left
        (extSq (freq (emp x) false) (freq (emp x) true) (freq p false) (freq p true) k)
        (show 0 ≤ iid n p x from prod_nonneg fun t _ => hp.1.1 _)
    simp only [mul_add,sum_add_distrib] at h
    apply h.trans
    simp only [ite_true]
    linarith [freqRisk hn hk hp false,freqRisk hn hk hp true]
  have pt (x : Fin n → Obs) :
      (edge s r (emp x) k - edge s r p k)^2 ≤ 2*r^2*(z x)^2+2*(1-r)^2*(v x)^2 := by
    have e : edge s r (emp x) k - edge s r p k = -(r*z x+(1-r)*v x) := by
      unfold edge z v
      ring
    rw [e]
    nlinarith [sq_nonneg (r*z x-(1-r)*v x)]
  have h := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (pt x) (show 0 ≤ iid n p x from prod_nonneg fun t _ => hp.1.1 _)
  simp only [mul_add,mul_left_comm (iid n p _) (2*r^2),mul_left_comm (iid n p _) (2*(1-r)^2),
    sum_add_distrib,← mul_sum] at h
  apply h.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left dz (show 0 ≤ 2*r^2 by positivity))
    (mul_le_mul_of_nonneg_left dv (show 0 ≤ 2*(1-r)^2 by positivity))).trans
  have e : 0 ≤ r^2 * (n:ℝ)⁻¹ := by positivity
  cases s <;> simp only [rate,ite_true,Bool.false_eq_true,ite_false,div_eq_mul_inv] <;> linarith

theorem testing {n : ℕ} {s : Bool} {r κ B : ℝ} (hg : uniform n s r κ B)
    (p q g : Law) (hp : design p κ) (hq : design q κ)
    (he : ∀ o, q o = p o * g o)
    (hs : (n:ℝ)*((∑ o, p o*g o^2)-1) ≤ 1/16) :
    3*(edge s r p false - edge s r q false)^2 ≤ 16*B := by
  obtain ⟨E,hE⟩ := hg
  have ov := productOverlap n p g hp.1.1 hp.1.2 (by simp_rw [← he]; exact hq.1.2) hs
  simp_rw [← he] at ov
  let a := edge s r p false
  let b := edge s r q false
  have pt (x : Fin n → Obs) : min (iid n p x) (iid n q x)*(a-b)^2 ≤
      2*(iid n p x*(E x false-a)^2)+2*(iid n q x*(E x false-b)^2) := by
    have nn : 0 ≤ min (iid n p x) (iid n q x) := le_min
      (prod_nonneg fun _ _ => hp.1.1 _) (prod_nonneg fun _ _ => hq.1.1 _)
    have le : (a-b)^2 ≤ 2*(E x false-a)^2 + 2*(E x false-b)^2 := by
      nlinarith [sq_nonneg (2*E x false-a-b)]
    apply (mul_le_mul_of_nonneg_left le nn).trans
    linarith [mul_le_mul_of_nonneg_right (min_le_left (iid n p x) (iid n q x)) (sq_nonneg (E x false-a)),
      mul_le_mul_of_nonneg_right (min_le_right (iid n p x) (iid n q x)) (sq_nonneg (E x false-b))]
  have w := sum_le_sum (s:=univ) fun x _ => pt x
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at w
  have l := hE p hp false
  have u := hE q hq false
  unfold risk at l u
  unfold a b at w
  linarith [mul_le_mul_of_nonneg_right ov (sq_nonneg (edge s r p false-edge s r q false))]

def hard (a t : ℝ) (o : Obs) :=
  if o.1 then (1-a)/2 else a*(if o.2 then 1/2+t else 1/2-t)

theorem hardMass (a t : ℝ) (y : Bool) : mass (hard a t) y = if y then 1-a else a := by
  cases y <;> simp [mass,hard]; ring

theorem hardLaw {a t κ : ℝ} (hk : 0 < κ) (ha : κ ≤ a) (hu : a ≤ 1/2)
    (ht : 0 ≤ t) (hb : t ≤ 1/8) : design (hard a t) κ := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro o
    unfold hard
    split
    · linarith
    apply mul_nonneg (by linarith)
    split <;> linarith
  · rw [Fintype.sum_prod_type]
    simp [hard]
    ring
  intro y
  rw [hardMass]
  split <;> linarith

theorem hardEdge (s : Bool) (r : ℝ) {a t : ℝ} (ha : 0 < a) (hu : a ≤ 1/2)
    (ht : 0 ≤ t) : edge s r (hard a t) false =
      -(r*(1/2 + a*t)+(1-r)*(if s then 1/2+t else 1)) := by
  have e : freq (hard a t) false = 1/2+t := by
    unfold freq
    rw [hardMass]
    change a * (1/2+t)/a = _
    field_simp
  have f : freq (hard a t) true = 1/2 := by
    unfold freq
    rw [hardMass]
    change (1-a)/2/(1-a) = _
    have h : 0 < 1-a := by linarith
    field_simp
  have d : discord (hard a t) = 1/2 + a*t := by simp [discord,hard]; ring
  simp only [edge,extreme,Bool.false_eq_true,ite_false,d,e,f,
    max_eq_left (by linarith : (1:ℝ)/2 ≤ 1/2+t),zero_sub]

theorem hardTest {n : ℕ} {s : Bool} {r κ B : ℝ} (hg : uniform n s r κ B)
    (hn : 0 < (n:ℝ)) (hk : 0 < κ) (a : ℝ) (ha : κ ≤ a) (hu : a ≤ 1/2) :
    (r*a + (if s then 1-r else 0))^2 * min 1 (1/((n:ℝ)*a)) ≤ 1024*B := by
  have pa := hk.trans_le ha
  let m := min 1 (1/((n:ℝ)*a))
  let t := Real.sqrt m / 8
  have pm : 0 ≤ m := le_min zero_le_one (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  have ts : t^2 = m/64 := by unfold t; rw [div_pow,Real.sq_sqrt pm]; norm_num
  have tu : t ≤ 1/8 := by nlinarith [show m ≤ 1 from min_le_left _ _]
  let g := fun o : Obs => if o.1 then (1:ℝ) else if o.2 then 1+2*t else 1-2*t
  have eq : ∑ o, hard a 0 o * g o^2 = 1 + 4*a*t^2 := by
    rw [Fintype.sum_prod_type]
    simp [hard,g]
    ring
  have h := testing hg (hard a 0) (hard a t) g
    (hardLaw hk ha hu le_rfl (by norm_num)) (hardLaw hk ha hu ht tu) (by
      rintro ⟨(_|_),(_|_)⟩ <;> simp [hard,g] <;> ring) (by
      rw [eq,ts]
      have z := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*a)).mp
        (show m ≤ 1/((n:ℝ)*a) from min_le_right _ _)
      linarith)
  have d : edge s r (hard a 0) false - edge s r (hard a t) false =
      (r*a + (if s then 1-r else 0))*t := by
    rw [hardEdge s r pa hu le_rfl, hardEdge s r pa hu ht]
    cases s <;> simp <;> ring
  rw [d,mul_pow,ts] at h
  change _ * m ≤ _
  linarith [mul_nonneg (sq_nonneg (r*a + (if s then 1-r else 0))) pm]

theorem lower {n : ℕ} {s : Bool} {r κ B : ℝ} (hg : uniform n s r κ B)
    (hn : 0 < (n:ℝ)) (hr : r ∈ Set.Icc (0:ℝ) 1) (hk : 0 < κ) (hu : κ ≤ 1/2) :
    rate n s r κ / 5120 ≤ B := by
  have hw : 0 ≤ (if s then 1-r else 0) := by split <;> linarith [hr.2]
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  have base := hardTest hg hn hk (1/2) hu le_rfl
  have e : 1/(n:ℝ) ≤ min 1 (1/((n:ℝ)*(1/2))) :=
    le_min ((div_le_one hn).mpr one)
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have h : r^2 / n ≤ 4096*B := by
    have v := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hr.1 (by norm_num))
      (le_add_of_nonneg_right hw : r*(1/2) ≤ _) 2) e (by positivity) (sq_nonneg _)
    simp only [div_eq_mul_inv] at v base ⊢
    linarith
  have u := hardTest hg hn hk κ le_rfl hu
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw
    (le_add_of_nonneg_left (mul_nonneg hr.1 hk.le)) 2)
    (show 0 ≤ min 1 (1/((n:ℝ)*κ)) from le_min zero_le_one (by positivity))).trans u
  unfold rate
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at v ⊢ <;> linarith


end Boundless.Curated.CS_H_CI_0097

open Boundless.Curated.CS_H_CI_0097 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0097.OpenProblem := by
  intro s r hr hu
  refine ⟨fun p hp _ => ⟨sharp s hp ⟨hr.le,hu⟩,shrink s p r⟩,?_⟩
  intro n hn κ hk hκ
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨upper h hk s r,fun _ hg => lower hg h ⟨hr.le,hu⟩ hk hκ⟩

#print axioms BR.solution

import Boundless.Problems.Curated.CS_H_CI_0004
/- CS-H-CI-0004. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0004
open Finset
variable {S Y : Type} [Fintype S] [Fintype Y]

variable {p g : S → ℝ} {K : S → Y → ℝ}
theorem channel (h : path p g) (k : kernel K) :
    path (push p K) (post p g K) ∧
    (∀ t, push (law p g t) K = law (push p K) (post p g K) t) ∧
    info (push p K) (post p g K) ≤ info p g ∧
    (info (push p K) (post p g K) = 0 ↔ ∀ j, slope p g K j = 0) := by
  have a (i : S) (j : Y) := mul_nonneg (h.1.1 i) ((k i).1 j)
  have b (j : Y) : 0 ≤ push p K j := sum_nonneg fun i _ => a i j
  have c (j : Y) : |slope p g K j| ≤ push p K j := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (a i j)]
    exact mul_le_of_le_one_right (a i j) (h.2.1 i)
  have e (j : Y) : push p K j * post p g K j = slope p g K j := by
    rcases (b j).eq_or_lt with u|u
    · rw [← u,zero_mul]
      exact (abs_nonpos_iff.mp ((c j).trans u.ge)).symm
    unfold post
    field_simp
  refine ⟨⟨⟨b,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · unfold push
    rw [sum_comm]
    simp only [← mul_sum,fun i => (k i).2,mul_one,h.1.2]
  · intro j
    unfold post
    rw [abs_div,abs_of_nonneg (b j)]
    rcases (b j).eq_or_lt with u|u
    · rw [← u,div_zero]; norm_num
    exact (div_le_one u).mpr (c j)
  · simp only [e,slope]
    rw [sum_comm]
    simp only [← sum_mul,← mul_sum,fun i => (k i).2,mul_one,h.2.2]
  · intro t
    funext j
    have f (i : S) : law p g t i*K i j = p i*K i j + t*(p i*K i j*g i) := by unfold law; ring
    unfold push
    simp only [f,sum_add_distrib,← mul_sum]
    change push p K j + t*slope p g K j = push p K j*(1+t*post p g K j)
    rw [← e j]; ring
  · have v (j : Y) : push p K j * (post p g K j)^2 ≤ ∑ i, p i*K i j*(g i)^2 := by
      have f : 0 ≤ (∑ i, p i*K i j*(g i)^2) - 2*post p g K j*slope p g K j +
          push p K j*(post p g K j)^2 := by
        generalize post p g K j = z
        unfold slope push
        rw [mul_sum _ _ (2*z),sum_mul,← sum_sub_distrib,← sum_add_distrib]
        apply sum_nonneg
        intro i _
        linarith [mul_nonneg (a i j) (sq_nonneg (g i-z))]
      rw [← e j] at f
      linarith
    apply (sum_le_sum (s:=univ) fun j _ => v j).trans
    rw [sum_comm]
    simp only [← sum_mul,← mul_sum,fun i => (k i).2,mul_one,info,le_refl]
  constructor
  · intro hz j
    have f := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (fun i _ => mul_nonneg (b i) (sq_nonneg (post p g K i)))).mp hz j (mem_univ _)
    rw [← e j]
    rcases mul_eq_zero.mp f with u|u
    · rw [u,zero_mul]
    rw [sq_eq_zero_iff.mp u,mul_zero]
  intro hz
  simp [info,post,hz]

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

theorem lawProb (h : path p g) {t : ℝ} (ht : |t| ≤ 1) : prob (law p g t) := by
  constructor
  · intro i
    have v : |t*g i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.1 i)).trans ht
    exact mul_nonneg (h.1.1 i) (by linarith [(abs_le.mp v).1])
  have e (i : S) : law p g t i = p i+t*(p i*g i) := by unfold law; ring
  simp only [e,sum_add_distrib,← mul_sum,h.2.2,mul_zero,add_zero,h.1.2]

theorem upper (h : path p g) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    risk n p g t (estimate n p g) ≤ 2*rate n p g := by
  have hp := lawProb h ht
  by_cases k : n*info p g ≤ 1
  · simp only [risk,estimate,rate,ite_eq_left k,← sum_mul,total,hp.2,one_pow]
    nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hn : 0 < (n:ℝ)*info p g := by linarith
  have e : mean (law p g t) g = t*info p g := by
    have f (i : S) : law p g t i*g i = p i*g i+t*(p i*(g i)^2) := by unfold law; ring
    simp only [mean,f,sum_add_distrib,← mul_sum,h.2.2,zero_add,info]
  have d : (∑ i, law p g t i*(g i)^2) ≤ 2*info p g := by
    unfold info
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have v : |t*g i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.2.1 i)).trans ht
    unfold law
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp v).2 (mul_nonneg (h.1.1 i) (sq_nonneg (g i)))]
  have u := (variance _ g hp.2 n).trans (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n))
  rw [e] at u
  simp only [risk,estimate,rate,ite_eq_right k]
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [mul_sum]
  have f (x : Fin n → S) : ((n:ℝ)*info p g)^2*(iid n (law p g t) x*
      ((∑ i, g (x i))/(n*info p g)-t)^2) =
      iid n (law p g t) x*((∑ i, g (x i))-n*(t*info p g))^2 := by
    rw [mul_left_comm,← mul_pow,mul_sub,mul_div_cancel₀ _ hn.ne']
    ring
  simp_rw [f]
  exact u.trans (le_of_eq (by rw [show (n:ℝ)*(2*info p g) = 2*(n*info p g) by ring]; field_simp))

theorem scaled (h : path p g) (n : ℕ) (b c : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    loss n p g b c t (rule n p g b c) ≤ 2*c^2*rate n p g := by
  have v := mul_le_mul_of_nonneg_left (upper h n ht) (sq_nonneg c)
  apply le_trans _ (v.trans (le_of_eq (by ring)))
  unfold loss risk
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold rule; ring)

theorem lower (h : path p g) (n : ℕ) (b c : ℝ) (T : (Fin n → S) → ℝ) {R : ℝ}
    (hr : ∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ R) :
    3*c^2*rate n p g ≤ 256*R := by
  have v : 0 ≤ rate n p g ∧ rate n p g ≤ 1 ∧ n*info p g*rate n p g ≤ 1 := by
    unfold rate
    split
    · rename_i k
      simp [k]
    rename_i k
    have hp : 0 < (n:ℝ)*info p g := by linarith
    exact ⟨by positivity,(div_le_one hp).mpr (by linarith),by rw [mul_one_div_cancel hp.ne']⟩
  let u := Real.sqrt (rate n p g)/4
  have hs : u^2 = rate n p g/16 := by unfold u; rw [div_pow,Real.sq_sqrt v.1]; norm_num
  have hu : |u| ≤ 1 := abs_le.mpr ⟨by nlinarith [v.2.1],by nlinarith [v.2.1]⟩
  have a := lawProb h hu
  have e : (∑ i, p i*(1+u*g i)^2) = 1+u^2*info p g := by
    have f (i : S) : p i*(1+u*g i)^2 = p i+2*u*(p i*g i)+u^2*(p i*(g i)^2) := by ring
    simp only [f,sum_add_distrib,← mul_sum,h.1.2,h.2.2,mul_zero,add_zero,info]
  have k := productOverlap n p (fun i => 1+u*g i) h.1.1 h.1.2 a.2
    (by rw [e,hs]; linarith [v.2.2])
  have z : law p g 0 = p := by funext i; simp [law]
  have w : 3/4*(c*u)^2 ≤ 2*(loss n p g b c 0 T + loss n p g b c u T) := by
    apply (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans
    unfold loss
    rw [z,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro x _
    let A := iid n p x
    let B := iid n (law p g u) x
    have hm : 0 ≤ min A B := le_min (prod_nonneg fun _ _ => h.1.1 _)
      (prod_nonneg fun _ _ => a.1 _)
    have j : (c*u)^2 ≤ 2*((T x-(b+c*0))^2+(T x-(b+c*u))^2) := by
      linarith [sq_nonneg (2*T x-2*b-c*u)]
    apply (mul_le_mul_of_nonneg_left j hm).trans
    change _ ≤ 2*(A*_+B*_)
    linarith [mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg (T x-(b+c*0))),
      mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg (T x-(b+c*u)))]
  rw [mul_pow,hs] at w
  linarith [hr 0 (by norm_num),hr u hu]

theorem blind (h : path p g) (hz : info p g = 0) (n : ℕ) (b c : ℝ) :
    (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t (fun _ => b) ≤ c^2) ∧
    ∀ T R, (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ R) → c^2 ≤ R := by
  have e (t : ℝ) : law p g t = p := by
    funext i
    have f := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (fun i _ => mul_nonneg (h.1.1 i) (sq_nonneg (g i)))).mp hz i (mem_univ _)
    rcases mul_eq_zero.mp f with u|u
    · simp [law,u]
    simp [law,sq_eq_zero_iff.mp u]
  have tot : ∑ x, iid n p x = 1 := by rw [total,h.1.2,one_pow]
  constructor
  · intro t ht
    unfold loss
    rw [e,← sum_mul,tot]
    have v := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,one_pow] at v
    linarith [mul_le_mul_of_nonneg_left v (sq_nonneg c)]
  intro T R hr
  have k : 2*c^2 ≤ loss n p g b c (-1) T + loss n p g b c 1 T := by
    unfold loss
    rw [e,e,← sum_add_distrib]
    apply le_trans (le_of_eq (show 2*c^2 = ∑ x, iid n p x*(2*c^2) by rw [← sum_mul,tot,one_mul]))
    apply sum_le_sum
    intro x _
    linarith [mul_nonneg (show 0 ≤ iid n p x from prod_nonneg fun _ _ => h.1.1 _)
      (sq_nonneg (T x-b))]
  linarith [hr (-1) (by norm_num),hr 1 (by norm_num)]

theorem missing [DecidableEq S] (p g a : S → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    kernel (reveal a) ∧
    info (push p (reveal a)) (post p g (reveal a)) =
      (∑ i, p i*a i*(g i)^2) + (∑ i, p i*(1-a i)*g i)^2 / (∑ i, p i*(1-a i)) := by
  constructor
  · intro i
    constructor
    · intro j
      cases j with
      | none => exact sub_nonneg.mpr (ha i).2
      | some j => dsimp only [reveal]; split; exact (ha i).1; exact le_rfl
    rw [Fintype.sum_option]
    simp [reveal]
  have e (x y : ℝ) : x*(y/x)^2 = y^2/x := by
    by_cases h : x = 0
    · simp [h]
    field_simp
  have v (i : S) : push p (reveal a) (some i) * post p g (reveal a) (some i)^2 =
      p i*a i*(g i)^2 := by
    have u : push p (reveal a) (some i) = p i*a i := by simp [push,reveal]
    have w : slope p g (reveal a) (some i) = p i*a i*g i := by simp [slope,reveal,ite_mul]
    unfold post
    rw [u,w]
    by_cases f : p i*a i = 0
    · simp [f]
    rw [mul_div_cancel_left₀ _ f]
  unfold info
  rw [Fintype.sum_option,add_comm]
  simp only [v]
  exact congrArg (fun z => (∑ i, p i*a i*(g i)^2)+z) (e _ _)

theorem positiveRate (n : ℕ) (p g : S → ℝ) : 0 < rate n p g := by
  unfold rate
  split
  · exact one_pos
  rename_i k
  exact one_div_pos.mpr (by linarith)

theorem exactTest (h : path p g) (n : ℕ) (b c : ℝ) :
    (∃ T, ∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ 0) ↔ c = 0 := by
  constructor
  · rintro ⟨T,hr⟩
    by_contra hc
    have a := lower h n b c T hr
    have v := mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) (sq_pos_of_ne_zero hc)) (positiveRate n p g)
    linarith
  intro e
  exact ⟨fun _ => b,fun t _ => by simp [loss,e]⟩

theorem testRat (u v : S → ℚ) (W : S → Y → ℚ)
    (h : path (fun i => (u i : ℝ)) (fun i => (v i : ℝ)))
    (k : kernel (fun i j => (W i j : ℝ))) :
    disappears u v W = true ↔
      info (push (fun i => (u i : ℝ)) (fun i j => (W i j : ℝ)))
        (post (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) (fun i j => (W i j : ℝ))) = 0 := by
  rw [(channel h k).2.2.2]
  simp only [disappears,decide_eq_true_eq,slope]
  apply forall_congr'
  intro j
  norm_cast


theorem bounds (h : path p g) (n : ℕ) (b c : ℝ) : certificate n p g b c :=
  ⟨fun _ ht => scaled h n b c ht,fun T _ hr => lower h n b c T hr,
    exactTest h n b c,fun hz => blind h hz n b c⟩

end Boundless.Curated.CS_H_CI_0004
open Boundless.Curated.CS_H_CI_0004 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0004.OpenProblem := by
  refine ⟨?_,?_,?_⟩
  · intro A B _ _ p g K h k
    obtain ⟨hp,e,v,w⟩ := channel h k
    exact ⟨hp,e,v,w,fun n b c => ⟨bounds h n b c,bounds hp n b c⟩⟩
  · intro A _ _ p g a ha
    exact missing p g a ha
  intro A B _ _ u v W h k
  exact testRat u v W h k

#print axioms BR.solution

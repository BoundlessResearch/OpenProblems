import Boundless.Problems.Curated.CS_H_CI_0040
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0040
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace Clip
noncomputable section
def cap (t p : ℝ) := min p t / t
lemma shrink (t p x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    |cap t x - cap t p| * max t p ≤ |x-p| := by
  unfold cap
  rw [← sub_div,abs_div,abs_of_pos ht,div_mul_eq_mul_div,div_le_iff₀ ht]
  rcases le_total p t with h|h
  · rw [max_eq_left h,min_eq_left h]
    apply mul_le_mul_of_nonneg_right _ ht.le
    rcases le_total x t with g|g
    · rw [min_eq_left g]
    · rw [min_eq_right g, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (h.trans g))]
      linarith
  · rw [max_eq_right h,min_eq_right h]
    rcases le_total x t with g|g
    · rw [min_eq_left g,abs_of_nonpos (sub_nonpos.mpr g),
        abs_of_nonpos (sub_nonpos.mpr (g.trans h))]
      nlinarith
    · rw [min_eq_right g,sub_self,abs_zero,zero_mul]
      exact mul_nonneg (abs_nonneg _) ht.le

variable {Ω : Type} [Fintype Ω]
theorem cappedRisk (μ x : Ω → ℝ) (hm : ∀ o, 0 ≤ μ o) (one : ∑ o, μ o = 1)
    (hx : ∀ o, 0 ≤ x o) (p t n : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (hn : 0 < n)
    (var : (∑ o, μ o * (x o-p)^2)*n ≤ p) :
    (∑ o, μ o * (cap t (x o)-cap t p)^2) ≤ min 1 (1/(n*t)) := by
  have unit (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cap t y ∧ cap t y ≤ 1 :=
    ⟨div_nonneg (le_min hy ht.le) ht.le,(div_le_iff₀ ht).mpr (by rw [one_mul];exact min_le_right _ _)⟩
  apply le_min
  · apply le_trans _ one.le
    apply Finset.sum_le_sum
    intro o _
    apply mul_le_of_le_one_right (hm o)
    obtain ⟨a,b⟩ := unit (x o) (hx o)
    obtain ⟨c,d⟩ := unit p hp
    nlinarith [mul_nonneg (show 0 ≤ 1+(cap t (x o)-cap t p) by linarith)
      (show 0 ≤ 1-(cap t (x o)-cap t p) by linarith)]
  · let M := max t p
    have hm' : 0 < M := ht.trans_le (le_max_left _ _)
    have h : (∑ o, μ o * (cap t (x o)-cap t p)^2)*M^2 ≤ ∑ o, μ o * (x o-p)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro o _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hm o)
      have a := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hm'.le) (shrink t p (x o) ht (hx o)) 2
      simpa only [mul_pow,sq_abs,M] using a
    rw [le_div_iff₀ (mul_pos hn ht)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm')
    have g := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h hn.le).trans var) ht.le
    have b : p*t ≤ M^2 := by rw [sq];exact mul_le_mul (le_max_right _ _) (le_max_left _ _) ht.le hm'.le
    linarith
end
end Clip
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
def affinity (p q : X → ℝ) := ∑ i, √(p i) * √(q i)
lemma two (p q g : X → ℝ) (x y : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (h : 3/4 ≤ affinity p q) :
    (y-x)^2/8 ≤ max (err p g x) (err q g y) := by
  have k (i : X) :
      (4*(√(p i)*√(q i)) - (p i+q i))*(y-x)^2 ≤
        4*(p i*(g i-x)^2 + q i*(g i-y)^2) := by
    have a := sq_nonneg (2*√(p i)*(g i-x)-√(q i)*(y-x))
    have b := sq_nonneg (2*√(q i)*(y-g i)-√(p i)*(y-x))
    simp only [sub_sq,mul_pow,sq_sqrt (hp i),sq_sqrt (hq i)] at a b
    linarith
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i
  simp only [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,sp,sq] at b
  unfold affinity at h
  apply le_trans _ (show (err p g x + err q g y)/2 ≤ max (err p g x) (err q g y) from by
    linarith [le_max_left (err p g x) (err q g y),le_max_right (err p g x) (err q g y)])
  unfold err
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (y-x))]
end
end Clip

namespace Clip
open Real
noncomputable section
lemma cell (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (h : (a-b)^2 ≤ c*a) :
    a+b-2*√a*√b ≤ c := by
  have h1 : (√a-√b)^2 * (√a+√b)^2 = (a-b)^2 := by
    rw [← mul_pow,mul_comm,← sq_sub_sq,sq_sqrt ha.le,sq_sqrt hb]
  have h2 : a ≤ (√a+√b)^2 := by
    nlinarith [sq_sqrt ha.le,sqrt_nonneg a,sqrt_nonneg b]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (√a-√b))
  have h4 := le_of_mul_le_mul_right (h3.trans (h1.le.trans h)) ha
  nlinarith [sq_sqrt ha.le,sq_sqrt hb]
end
end Clip

namespace Clip
open Real
noncomputable section
def rate (n : ℕ) (t : ℝ) := min 1 (1/((n:ℝ)*t))
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
lemma averageRisk (μ : Ω → ℝ) (n : ℕ) (hn : 0 < n) (X : Ω → Fin n → ℝ)
    (V : ℝ) (diag : ∀ i, ∑ o, μ o * (X o i)^2 ≤ V)
    (off : ∀ i j, i ≠ j → ∑ o, μ o * (X o i * X o j) = 0) :
    ∑ o, μ o * ((∑ i, X o i) / (n : ℝ))^2 ≤ V/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have eq (o : Ω) : μ o * ((∑ i, X o i) / (n : ℝ))^2 =
      (∑ i, ∑ j, μ o * (X o i * X o j)) * ((n : ℝ)^2)⁻¹ := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  simp_rw [eq]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, V := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm,Finset.sum_eq_single i]
      · simpa only [sq] using diag i
      · exact fun j _ h => off i j (Ne.symm h)
      · simp
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

variable {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
def freq (B : Ω → ℝ) (x : Fin n → Ω) := (∑ i, B (x i)) / n
theorem moment2 (p f : Ω → ℝ) (one : ∑ o, p o = 1)
    (zero : ∑ o, p o * f o = 0) (i j : Fin n) :
    ∑ x, draws n p x * (f (x i) * f (x j)) =
      if i=j then ∑ o, p o * (f o)^2 else 0 := by
  let g := fun k (o : Ω) => p o * ((if k = i then f o else 1) * (if k = j then f o else 1))
  have eq (x : Fin n → Ω) : ∏ k, g k (x k) = draws n p x * (f (x i)*f (x j)) := by
    simp only [g,Finset.prod_mul_distrib,draws];simp
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g]
  split
  · rename_i e
    subst j
    rw [Finset.prod_eq_single i]
    · simp [g,sq]
    · intro k _ hk
      simp [g,hk,one]
    · simp
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g,h,zero])

theorem frequency (p B : Ω → ℝ) (hp : ∀ o, 0 ≤ p o) (one : ∑ o, p o = 1)
    (hb : ∀ o, B o = 0 ∨ B o = 1) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) :
    let b := ∑ o, p o * B o
    ∑ x, draws n p x * (cap t (freq B x) - cap t b)^2 ≤ rate n t := by
  intro b
  have bp (o : Ω) : 0 ≤ B o := by rcases hb o with h|h <;> linarith
  have dn : (0:ℝ) < n := by exact_mod_cast hn
  apply cappedRisk (n := n) _ _ (fun x => Finset.prod_nonneg fun i _ => hp (x i))
    _ (fun x => div_nonneg (Finset.sum_nonneg fun i _ => bp (x i)) dn.le)
    _ _ (Finset.sum_nonneg fun o _ => mul_nonneg (hp o) (bp o)) ht dn
  · let f := fun o => B o - b
    have z : ∑ o, p o * f o = 0 := by
      simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul,b,sub_self]
    have v : ∑ o, p o * (f o)^2 ≤ b := by
      have e (o : Ω) : p o * (f o)^2 = p o*B o*(1-2*b)+p o*b^2 := by
        unfold f
        rcases hb o with h|h <;> rw [h] <;> ring
      simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,one]
      change b*(1-2*b)+1*b^2 ≤ b
      nlinarith [sq_nonneg b]
    have e (x : Fin n → Ω) : freq B x - b = (∑ i, f (x i))/n := by
      simp only [freq,f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp
    change (∑ x, draws n p x * (freq B x - b)^2) * n ≤ b
    simp_rw [e]
    apply (le_div_iff₀ dn).mp
    refine averageRisk (draws n p) n hn (fun x i => f (x i)) b ?_ ?_
    · intro i
      simpa only [sq] using (moment2 p f one z i i).le.trans (by simp;exact v)
    · intro i j hij
      simpa only [ite_eq_right hij] using moment2 p f one z i j
  · simpa only [draws,one,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
end
end Clip
namespace Mis
noncomputable section
def witness (e b : ℝ) : Model :=
  ⟨e,fun u a y =>
    let d := if u then b else -b
    if a then (if y then 1/4 else 1/4+d) else (if y then 0 else 1/2-d)⟩
lemma admissible (r e b : ℝ) (he : 0 ≤ e) (hr : 4*e ≤ r)
    (hb : 0 ≤ b) (hu : b ≤ 1/4) : valid (witness e b) r := by
  refine ⟨he,hr,?_,?_,?_⟩
  · intro u a y;cases u <;> cases a <;> cases y <;> simp [witness] <;> linarith
  · intro u;cases u <;> simp [den,witness] <;> ring
  · intro u a;cases u <;> cases a <;> simp [den,witness] <;> linarith
lemma value (e b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/4) :
    ate (witness e b) = 1/(2-8*b^2) := by
  have h1 : 0 < 1/4+(1/4+b) := by linarith
  have h2 : 0 < 1/4+(1/4-b) := by linarith
  have h3 : 0 < 2-8*b^2 := by nlinarith
  simp only [ate,effect,den,witness,ite_true,Bool.false_eq_true,ite_false,zero_div,sub_zero,
    ← sub_eq_add_neg]
  rw [div_eq_div_iff (by norm_num) h3.ne',div_add_div _ _ h1.ne' h2.ne',div_mul_eq_mul_div,div_eq_iff (mul_ne_zero h1.ne' h2.ne')]
  ring
theorem indist (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ A B, valid A r ∧ valid B r ∧ obs A = obs B ∧ r/16 ≤ ate B - ate A := by
  let b := (1-r/2)/4
  have l : 0 ≤ b := by unfold b;linarith
  have u : b ≤ 1/4 := by unfold b;linarith
  refine ⟨witness 0 b,witness (r/4) (1/4),admissible _ _ _ le_rfl (by linarith) l u,
    admissible _ _ _ (by linarith) (by linarith) (by norm_num) le_rfl,?_,?_⟩
  · funext x
    rcases x with ⟨w,a,y⟩
    cases w <;> cases a <;> cases y <;> simp [obs,witness,b] <;> ring
  · rw [value _ _ (by norm_num) le_rfl,value _ _ l u]
    have h : 0 < 2-8*b^2 := by nlinarith
    rw [le_sub_comm,div_le_iff₀ h]
    unfold b
    nlinarith [mul_nonneg hr (sq_nonneg r)]
end
end Mis

namespace Mis
noncomputable section
lemma law (M : Model) (r : ℝ) (hu : r ≤ 1) (h : valid M r) (n : ℕ) :
    (∀ x, 0 ≤ prob M n x) ∧ ∑ x, prob M n x = 1 := by
  obtain ⟨l,u,nn,one,_⟩ := h
  have s : ∑ x, obs M x = 1 := by
    have a := one true
    have b := one false
    unfold den at a b
    simp [Fintype.sum_prod_type,obs]
    linarith [congrArg (fun z => M.flip*z) a,congrArg (fun z => M.flip*z) b]
  constructor
  · intro x
    unfold prob
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith : 0 ≤ 1-M.flip) (nn _ _ _))
      (mul_nonneg l (nn _ _ _))) (by norm_num)
  · simpa only [prob,s,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Cell) (fun _ => obs M)).symm
theorem floorRisk (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) (g : (Fin n → Cell) → ℝ) :
    ∃ M, valid M r ∧ r^2/1024 ≤ risk M n g := by
  obtain ⟨A,B,ha,hb,e,h⟩ := indist r hr hu
  obtain ⟨hp,hs⟩ := law A r hu ha n
  have eq : prob B n = prob A n := by unfold prob;rw [e]
  have k (x : Fin n → Cell) : prob A n x*(r^2/512) ≤
      prob A n x*(g x-ate A)^2 + prob B n x*(g x-ate B)^2 := by
    rw [eq,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    nlinarith [sq_nonneg (2*g x-ate A-ate B),
      pow_le_pow_left₀ (by linarith : 0 ≤ r/16) h 2]
  have z := Finset.sum_le_sum (s:=Finset.univ) fun x _ => k x
  rw [← Finset.sum_mul,hs,Finset.sum_add_distrib] at z
  by_cases f : r^2/1024 ≤ risk A n g
  · exact ⟨A,ha,f⟩
  · refine ⟨B,hb,?_⟩
    unfold risk at *
    linarith
end
end Mis
namespace Mis
noncomputable section
open Real
def trial (p : ℝ) : Model :=
  ⟨0,fun _ a y => if a = y then p/2 else (1-p)/2⟩
theorem trialSpec (r p : ℝ) (hr : 0 ≤ r) (l : 0 ≤ p) (u : p ≤ 1) :
    valid (trial p) r ∧ ate (trial p) = 2*p-1 := by
  refine ⟨⟨le_rfl,by simp [trial,hr],?_,?_,?_⟩,?_⟩
  · intro i a y; unfold trial;dsimp;split <;> linarith
  · intro i;simp [den,trial];ring
  · intro i a;cases a <;> simp [trial,den] <;> linarith
  · have h : p/2+(1-p)/2 = 1/2 := by ring
    have k : (1-p)/2+p/2 = 1/2 := by ring
    simp [ate,effect,trial,den,h,k]
    ring
lemma tensor (n : ℕ) (A B : Model) (ha : ∀ x, 0 ≤ obs A x) (hb : ∀ x, 0 ≤ obs B x) :
    Clip.affinity (prob A n) (prob B n) = (Clip.affinity (obs A) (obs B))^n := by
  have aux (M : Model) (h : ∀ x, 0 ≤ obs M x) (x : Fin n → Cell) :
      √(prob M n x) = ∏ i, √(obs M (x i)) := by
    unfold prob
    rw [Real.sqrt_prod]
    exact fun i _ => h _
  unfold Clip.affinity
  simp only [aux A ha,aux B hb,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Cell) (fun _ x => √(obs A x)*√(obs B x))]
  simp
lemma trialPos (p : ℝ) (l : 0 ≤ p) (u : p ≤ 1) (x : Cell) : 0 ≤ obs (trial p) x := by
  simp [obs,trial]
  split <;> linarith
lemma trialAff (p q : ℝ) :
    Clip.affinity (obs (trial p)) (obs (trial q)) =
      √p*√q + √(1-p)*√(1-q) := by
  simp [Clip.affinity,Fintype.sum_prod_type,obs,trial]
  ring_nf
  rw [show (√(2:ℝ))⁻¹ ^4 = 1/4 by rw [inv_pow,show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (by norm_num)];norm_num]
  ring
end
end Mis

namespace Mis
open Real
theorem sampling (R : ℝ) (hr : 0 ≤ R) (huR : R ≤ 1) (n : ℕ) (hn : 0 < n)
    (g : (Fin n → Cell) → ℝ) :
    ∃ M, valid M R ∧ (1/(n:ℝ))/32 ≤ risk M n g := by
  let t : ℝ := 1
  have ht : 0 < t := zero_lt_one
  have hu : t ≤ 1 := le_rfl
  let r := √(Clip.rate n t)
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have rr : r^2 = Clip.rate n t := sq_sqrt (le_min zero_le_one (by positivity))
  have ru : r ≤ 1 := by nlinarith [show r^2 ≤ 1 from rr.le.trans (min_le_left _ _)]
  have rl : 0 ≤ r := sqrt_nonneg _
  have nr : n*t*r^2 ≤ 1 := by
    rw [rr,mul_comm]
    exact (le_div_iff₀ (mul_pos nn ht)).mp (min_le_right _ _)
  let p := t/2
  let q := p-t*r/4
  have pp : 0 < p := by unfold p;linarith
  have pt : p ≤ t := by unfold p;linarith
  have qp : q ≤ p := by unfold q;nlinarith
  have ql : 0 ≤ q := by unfold q p;nlinarith
  have pu := pt.trans hu
  have qu := qp.trans pu
  have a : 3/4 ≤ Clip.affinity (prob (trial p) n) (prob (trial q) n) := by
    let c := t*r^2/8
    have cp : 0 ≤ c := by unfold c;positivity
    have e : (p-q)^2 = c*p := by unfold q c p;ring
    have f := Clip.cell p q c pp ql e.le
    have k : p ≤ 1-p := by unfold p;linarith
    have j := Clip.cell (1-p) (1-q) c (pp.trans_le k) (sub_nonneg.mpr qu)
      (by rw [show (1-p-(1-q))^2 = (p-q)^2 by ring,e];exact mul_le_mul_of_nonneg_left k cp)
    rw [tensor n _ _ (trialPos p pp.le pu) (trialPos q ql qu),trialAff]
    let z := √p*√q+√(1-p)*√(1-q)
    have h : -c ≤ z-1 := by unfold z;linarith
    have h0 : 0 ≤ z := by unfold z;positivity
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ z-1 by linarith) n
    rw [show 1+(z-1) = z by ring] at b
    apply le_trans _ b
    have m := mul_le_mul_of_nonneg_left h nn.le
    unfold c at m
    linarith

  obtain ⟨va,ea⟩ := trialSpec R p hr pp.le pu
  obtain ⟨vb,eb⟩ := trialSpec R q hr ql qu
  obtain ⟨pa,pb⟩ := law _ _ huR va n
  obtain ⟨qa,qb⟩ := law _ _ huR vb n
  have z := Clip.two _ _ g (ate (trial p)) (ate (trial q)) pa qa pb qb a
  have gap : ate (trial q)-ate (trial p) = -r/2 := by rw [ea,eb];unfold q t;ring
  have ne : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have re : r^2 = 1/(n:ℝ) := by
    rw [rr,Clip.rate,show t = 1 from rfl,mul_one,min_eq_right]
    exact (div_le_iff₀ nn).mpr (by linarith)
  rw [gap,show (-r/2)^2/8 = (1/(n:ℝ))/32 by rw [← re];ring] at z
  rcases le_max_iff.mp z with h|h
  · exact ⟨_,va,h⟩
  · exact ⟨_,vb,h⟩

theorem lowerBound (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) (hn : 0 < n)
    (g : (Fin n → Cell) → ℝ) :
    ∃ M, valid M r ∧ (r^2 + 1/(n:ℝ))/1056 ≤ risk M n g := by
  obtain ⟨A,a,ha⟩ := sampling r hr hu n hn g
  obtain ⟨B,b,hb⟩ := floorRisk r hr hu n g
  rcases le_total (risk A n g) (risk B n g) with h|h
  · exact ⟨B,b,by linarith⟩
  · exact ⟨A,a,by linarith⟩
end Mis
namespace Mis
noncomputable section
def ratio (x y : ℝ) := x / max (1/8) (x+y)
theorem stable (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1/8 ≤ a+b) :
    |ratio x y - a/(a+b)| ≤ 16*(|x-a|+|y-b|) := by
  let d := max (1/8) (x+y)
  have hd : 1/8 ≤ d := le_max_left _ _
  have dp : 0 < d := by linarith
  have e : |d-(a+b)| ≤ |x-a|+|y-b| := by
    have z := abs_add_le (x-a) (y-b)
    rw [show x-a+(y-b)=x+y-(a+b) by ring] at z
    rcases le_total (1/8:ℝ) (x+y) with u|u
    · unfold d;rw [max_eq_right u];exact z
    · unfold d;rw [max_eq_left u,abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (x+y-(a+b))]
  have p : 0 < a+b := by linarith
  have k : |a/(a+b)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha p.le),div_le_iff₀ p];linarith
  have m : (ratio x y - a/(a+b))*d = (x-a) - a/(a+b)*(d-(a+b)) := by
    change (x/d - a/(a+b))*d = _
    rw [sub_mul,div_mul_cancel₀ _ dp.ne',mul_sub,div_mul_cancel₀ _ p.ne']
    ring
  have l := abs_sub (x-a) (a/(a+b)*(d-(a+b)))
  rw [← m,abs_mul,abs_of_pos dp,abs_mul] at l
  nlinarith [mul_le_mul_of_nonneg_right k (abs_nonneg (d-(a+b))),
    mul_le_mul_of_nonneg_left hd (abs_nonneg (ratio x y-a/(a+b))),abs_nonneg (y-b)]
end
end Mis
namespace Mis
noncomputable def clean (M : Model) (x : Cell) := M.mass x.1 x.2.1 x.2.2 / 2
theorem perturb (M : Model) (r : ℝ) (h : valid M r) (x : Cell) :
    |obs M x-clean M x| ≤ r/8 := by
  obtain ⟨l,u,nn,one,_⟩ := h
  have bound (i a y : Bool) : M.mass i a y ≤ 1 := by
    have e := one i
    unfold den at e
    cases a <;> cases y <;> linarith [nn i true true,nn i true false,nn i false true,nn i false false]
  rcases x with ⟨i,a,y⟩
  have k (j : Bool) : 0 ≤ M.flip*M.mass j a y ∧ M.flip*M.mass j a y ≤ M.flip :=
    ⟨mul_nonneg l (nn j a y),mul_le_of_le_one_right l (bound j a y)⟩
  simp only [obs,clean,abs_le]
  constructor <;> linarith [(k i).1,(k i).2,(k (!i)).1,(k (!i)).2]
end Mis
namespace Mis
noncomputable section
variable {n : ℕ}
def ind (c x : Cell) : ℝ := if x=c then 1 else 0
def emp (c : Cell) (x : Fin n → Cell) := Clip.cap 1 (Clip.freq (ind c) x)
def reg (u a : Bool) (x : Fin n → Cell) :=
  ratio (emp (u,a,true) x) (emp (u,a,false) x)
def estimate (x : Fin n → Cell) :=
  ((reg true true x - reg true false x)+(reg false true x-reg false false x))/2
def ms (M : Model) (n : ℕ) (f : (Fin n → Cell) → ℝ) := ∑ x, prob M n x * (f x)^2

lemma combine (M : Model) (hp : ∀ x, 0 ≤ prob M n x)
    (f g h : (Fin n → Cell) → ℝ) (K : ℝ) (_hk : 0 ≤ K)
    (a b : ℝ) (hf : ms M n f ≤ a) (hg : ms M n g ≤ b)
    (he : ∀ x, |h x| ≤ K*(|f x|+|g x|)) :
    ms M n h ≤ 2*K^2*(a+b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity : 0 ≤ 2*K^2))
  unfold ms
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add,mul_left_comm (2*K^2)]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  have z := pow_le_pow_left₀ (abs_nonneg _) (he x) 2
  rw [sq_abs,mul_pow] at z
  refine z.trans ?_
  rw [mul_assoc]
  have w := sq_nonneg (|f x|-|g x|)
  rw [sub_sq,sq_abs,sq_abs] at w
  rw [add_sq,sq_abs,sq_abs]
  nlinarith [mul_nonneg (sq_nonneg K) w]

lemma empirical (M : Model) (r : ℝ) (hu : r ≤ 1) (h : valid M r) (hn : 0 < n)
    (c : Cell) : ms M n (fun x => emp c x-clean M c) ≤ 2*(1/(n:ℝ)+r^2) := by
  obtain ⟨hp,one⟩ := law M r hu h n
  have pos (x : Cell) : 0 ≤ obs M x := by
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith [h.2.1] : 0 ≤ 1-M.flip) (h.2.2.1 _ _ _))
      (mul_nonneg h.1 (h.2.2.1 _ _ _))) (by norm_num)
  have s : ∑ x, obs M x = 1 := by
    have a := h.2.2.2.1 true
    have b := h.2.2.2.1 false
    unfold den at a b
    simp [Fintype.sum_prod_type,obs]
    linarith [congrArg (fun z => M.flip*z) a,congrArg (fun z => M.flip*z) b]
  have u : obs M c ≤ 1 := (Finset.single_le_sum (f:=obs M) (fun i _ => pos i) (Finset.mem_univ c)).trans_eq s
  have hf : ms M n (fun x => emp c x-obs M c) ≤ 1/(n:ℝ) := by
    have g := Clip.frequency (obs M) (ind c) pos s (by intro x;unfold ind;split <;> simp) hn 1 one_pos
    have e : ∑ o, obs M o * ind c o = obs M c := by simp [ind]
    dsimp only at g
    rw [e,show Clip.cap 1 (obs M c) = obs M c by simp [Clip.cap,min_eq_left u],Clip.rate,mul_one] at g
    exact g.trans (min_le_right _ _)
  have hg : ms M n (fun _ => obs M c-clean M c) ≤ r^2 := by
    unfold ms
    rw [← Finset.sum_mul,one,one_mul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((perturb M r h c).trans (by linarith [h.1,h.2.1])) 2
  have k := combine M hp _ _ (fun x => emp c x-clean M c) 1 zero_le_one _ _ hf hg
    (fun x => by rw [one_mul];exact abs_sub_le _ _ _)
  simpa using k
end
end Mis
namespace Mis
variable {n : ℕ}
theorem upperBound (M : Model) (r : ℝ) (hu : r ≤ 1) (h : valid M r) (hn : 0 < n) :
    risk M n estimate ≤ 8192*(r^2+1/(n:ℝ)) := by
  have hp := (law M r hu h n).1
  let R := 1/(n:ℝ)+r^2
  let m := fun u a => M.mass u a true / den M u a
  have k (u a : Bool) : ms M n (fun x => reg u a x-m u a) ≤ 2048*R := by
    have aux (x : Fin n → Cell) :
        |reg u a x-m u a| ≤ 16*(|emp (u,a,true) x-clean M (u,a,true)|+
          |emp (u,a,false) x-clean M (u,a,false)|) := by
      have e : m u a = clean M (u,a,true) / (clean M (u,a,true)+clean M (u,a,false)) := by
        simp only [clean,← add_div,m,den]
        rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
      rw [e]
      apply stable
      · exact div_nonneg (h.2.2.1 _ _ _) (by norm_num)
      · exact div_nonneg (h.2.2.1 _ _ _) (by norm_num)
      · have l := h.2.2.2.2 u a
        unfold den at l
        simp only [clean]
        linarith
    apply le_trans (combine M hp _ _ _ 16 (by norm_num) _ _
      (empirical M r hu h hn (u,a,true)) (empirical M r hu h hn (u,a,false)) aux)
    unfold R
    exact le_of_eq (by ring)
  let z := fun u (x : Fin n → Cell) => reg u true x-reg u false x-effect M u
  have b (u : Bool) : ms M n (z u) ≤ 8192*R := by
    apply le_trans (combine M hp _ _ (z u) 1 zero_le_one _ _ (k u true) (k u false) ?_)
    · exact le_of_eq (by ring)
    · intro x
      rw [one_mul,show z u x = (reg u true x-m u true)-(reg u false x-m u false) by
        unfold z m effect;ring]
      exact abs_sub _ _
  apply le_trans (combine M hp _ _ (fun x => estimate x-ate M) (1/2) (by norm_num)
    _ _ (b true) (b false) ?_)
  · unfold R;exact le_of_eq (by ring)
  · intro x
    rw [show estimate x-ate M = (1/2)*(z true x+z false x) by unfold estimate ate z;ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
end Mis
namespace Coarse
noncomputable section
open Mis
def build (t b : ℝ) : Law :=
  ⟨fun i => sign i.1 + t * sign i.2, fun _ => 1/4, Prod.fst, fun i => (witness 0 b).mass i.2⟩
lemma geometry (t b : ℝ) : variance (build t b) = 1+t^2 ∧ noise (build t b) = t^2 := by
  simp [variance,noise,avg,Fintype.sum_prod_type,build,sign]
  ring
lemma good (t b r : ℝ) (ht : 0 < t) (hu : t < 1) (hr : t^2 ≤ r)
    (hb : 0 ≤ b) (hc : b ≤ 1/4) : ok (build t b) r := by
  obtain ⟨_,_,nn,s,h⟩ := admissible 0 0 b le_rfl (by norm_num) hb hc
  obtain ⟨v,e⟩ := geometry t b
  refine ⟨?_,by rw [v]; positivity,?_,fun _ => by norm_num [build],?_,
    fun i => nn i.2,fun i => s i.2,fun i => h i.2⟩
  · rintro ⟨a,c⟩ ⟨f,g⟩
    cases a <;> cases c <;> cases f <;> cases g <;> simp [build,sign] <;> linarith
  · rw [v,e]
    nlinarith [mul_nonneg (show 0 ≤ r by nlinarith) (sq_nonneg t)]
  · norm_num [build,Fintype.sum_prod_type]
lemma same (t b : ℝ) : dist (build t b) = obs (witness 0 0) := by
  funext c
  rcases c with ⟨w,a,y⟩
  cases w <;> cases a <;> cases y <;>
    norm_num [dist,avg,Fintype.sum_prod_type,build,obs,witness] <;> ring
lemma gap (t : ℝ) : target (build t (1/4)) - target (build t 0) = 1/6 := by
  norm_num [target,avg,d,Fintype.sum_prod_type,build,witness]
theorem obstruction (r : ℝ) (hr : 0 < r) (n : ℕ) (g : (Fin n → Cell) → ℝ) :
    ∃ L, ok L r ∧ 1/144 ≤ mse L n g := by
  let t := min r (1/2)
  have ht : 0 < t := lt_min hr (by norm_num)
  have hu : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs : t^2 ≤ r := by nlinarith [show t ≤ r from min_le_left _ _]
  obtain ⟨hp,one⟩ := law (witness 0 0) 0 (by norm_num)
    (admissible _ _ _ le_rfl (by norm_num) le_rfl (by norm_num)) n
  have k (x : Fin n → Cell) : prob (witness 0 0) n x * (1/72) ≤
      prob (witness 0 0) n x * (g x-target (build t 0))^2 +
      prob (witness 0 0) n x * (g x-target (build t (1/4)))^2 := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    rw [show target (build t (1/4)) = target (build t 0)+1/6 by linarith [gap t]]
    nlinarith [sq_nonneg (g x-target (build t 0)-1/12)]
  have z := Finset.sum_le_sum (s:=Finset.univ) fun x _ => k x
  rw [← Finset.sum_mul,one,Finset.sum_add_distrib] at z
  by_cases h : 1/144 ≤ mse (build t 0) n g
  · exact ⟨_,good t 0 r ht hu hs le_rfl (by norm_num),h⟩
  · refine ⟨_,good t (1/4) r ht hu hs (by norm_num) le_rfl,?_⟩
    simp only [mse,same] at h ⊢
    unfold prob at z
    linarith
theorem upper (L : Law) (r : ℝ) (h : ok L r) (n : ℕ) :
    mse L n (fun _ => 0) ≤ 1 := by
  obtain ⟨_,_,_,p,s,m,b,e⟩ := h
  have q (i : I) (a : Bool) : L.m i a true / d L i a ≤ 1 ∧
      0 ≤ L.m i a true / d L i a := by
    have u : 0 < d L i a := by linarith [e i a]
    refine ⟨(div_le_iff₀ u).mpr ?_,div_nonneg (m _ _ _) u.le⟩
    unfold d
    linarith [m i a false]
  have bound : |target L| ≤ 1 := by
    unfold target avg
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [← s]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (p i)]
    apply mul_le_of_le_one_right (p i)
    rw [abs_le]
    constructor <;> linarith [(q i true).1,(q i true).2,(q i false).1,(q i false).2]
  have total : ∑ c, dist L c = 1 := by
    unfold dist avg
    rw [Finset.sum_comm,← s]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have z := b i
    unfold d at z
    cases w : L.w i <;> simp [Fintype.sum_prod_type,w] <;> rw [show
      L.m i true true + L.m i true false + (L.m i false true + L.m i false false) = 1 from z] <;> ring
  have one : ∑ x : Fin n → Cell, (∏ i, dist L (x i)) = 1 := by
    simpa only [total,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Cell) (fun _ => dist L)).symm
  unfold mse
  simp only [zero_sub,neg_sq,← Finset.sum_mul,one,one_mul]
  rw [abs_le] at bound
  nlinarith [mul_nonneg (sub_nonneg.mpr bound.2) (sub_nonneg.mpr bound.1)]
end
end Coarse

end Boundless.Curated.CS_H_CI_0040
open Boundless.Curated.CS_H_CI_0040
theorem BR.solution : Boundless.Curated.CS_H_CI_0040.OpenProblem := by
  constructor
  · intro r hr hu n hn
    exact ⟨⟨Mis.estimate,fun M h => Mis.upperBound M r hu h hn⟩, Mis.lowerBound r hr hu n hn⟩
  · intro r hr n _ extra
    refine ⟨⟨fun _ => 0,fun L h => Coarse.upper L r h n,?_⟩,Coarse.obstruction r hr n⟩
    intro E _
    have one : ∑ x : Fin n → Mis.Cell, (∏ i, E.pmf (x i)) = 1 := by
      simpa only [E.total,Finset.prod_const_one] using
        (Fintype.prod_sum (κ:=fun _ : Fin n => Mis.Cell) (fun _ => E.pmf)).symm
    simp only [loss,zero_sub,neg_sq,← Finset.sum_mul,one,one_mul]
    obtain ⟨a,b⟩ := abs_le.mp E.bounded
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
#print axioms BR.solution

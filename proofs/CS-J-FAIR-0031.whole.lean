import Boundless.Problems.Curated.CS_J_FAIR_0031
/- CS-J-FAIR-0031. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0031
open Finset Real
variable {S : Type} [Fintype S]

theorem existsScale (n : ℕ) : ∃ r, scale n r := by
  let g : ℝ → ℝ := fun r => r * exp (n*r^2)
  have c : Continuous g := continuous_id.mul (continuous_const.mul (continuous_id.pow 2)).rexp
  have a : 1 ∈ Set.Icc (g 0) (g 1) := by
    simp [g]
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn a
  exact ⟨r,⟨lt_of_le_of_ne hr.1 (by intro h; rw [← h] at e; simp [g] at e),hr.2,e⟩⟩

theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm

def tilt (r : ℝ) (z : S → ℝ) (i : S) := exp (r*z i-2*r^2)
theorem mgf {p : S → ℝ} (hp : law p) (z : S → ℝ) (hz : mean p z = 0)
    (hb : ∀ i, |z i| ≤ 1) {n : ℕ} {r : ℝ} (hr : scale n r) :
    ∑ x, iid n p x * iid n (tilt r z) x ≤ r := by
  have pr := hr.1
  have step (i : S) : exp (r*z i) ≤ 1+r*z i+r^2 := by
    have h : |r*z i| ≤ r := by
      rw [abs_mul,abs_of_pos pr]
      exact mul_le_of_le_one_right pr.le (hb i)
    have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hr.2.1))).2
    linarith [sq_le_sq.mpr (h.trans (le_abs_self _))]
  have a : ∑ i, p i * exp (r*z i) ≤ exp (r^2) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hp.1 i)).trans ?_
    simp only [mul_add,mul_one,mul_left_comm (p _) r (z _),sum_add_distrib,← mul_sum,← sum_mul,hp.2]
    unfold mean at hz
    linarith [add_one_le_exp (r^2),congrArg (fun x => r*x) hz]
  have e (x : Fin n → S) : iid n p x * iid n (tilt r z) x =
      iid n (fun i => p i * exp (r*z i)) x * exp (-(n:ℝ)*(2*r^2)) := by
    simp only [iid,tilt,sub_eq_add_neg,exp_add,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,← Real.exp_nat_mul]
    rw [show -(n:ℝ)*(2*r^2) = n * -(2*r^2) by ring]
    ring
  simp only [e,← sum_mul,total]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sum_nonneg fun i _ => mul_nonneg (hp.1 i) (exp_pos _).le) a n) (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← exp_add,show (n:ℝ)*r^2 + -↑n*(2*r^2) = -(n*r^2) by ring,exp_neg]
  exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (hr.2.2.ge)

/-- In the paired experiment the utility is b and the path effect is
b times the mean sign. A randomized rule can use its conditional mean. -/
def coin (δ : ℝ) (x : Bool) := (1 + if x then δ else -δ)/2

theorem twoPoint (n : ℕ) (r : ℝ) (hr : scale n r)
    (b : (Fin n → Bool) → ℝ) (hb : ∀ s, 0 ≤ b s ∧ b s ≤ 1) :
    r/4 ≤ mean (iid n (coin 0)) (fun s => 1-b s) ∨
    r/4 ≤ mean (iid n (coin r)) (fun s => r*b s) := by
  let p := coin 0
  let g := fun x : Bool => 1 + if x then r else -r
  have e : coin r = fun x => p x*g x := by
    funext x
    cases x <;> simp [coin,p,g] <;> ring
  have eq (s : Fin n → Bool) : iid n (coin r) s = iid n p s * iid n g s := by
    rw [e]; exact prod_mul_distrib
  have mass : ∑ s, iid n (coin r) s = 1 := by
    rw [total,show ∑ x, coin r x = 1 by simp [coin]; ring,one_pow]
  have m2 : ∑ s, iid n p s * iid n g s ^ 2 ≤ exp (n*r^2) := by
    have a (s : Fin n → Bool) : iid n p s * iid n g s ^ 2 =
        iid n (fun x => p x*g x^2) s := by simp only [iid,prod_mul_distrib,prod_pow]
    simp only [a,total]
    rw [show ∑ x, p x*g x^2 = 1+r^2 by simp [g,p,coin]; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (r^2)]) n
  have pr := hr.1
  have point (s : Fin n → Bool) :
      r * iid n (coin r) s ≤ iid n p s * (1-b s) +
      (r^2/4)*(iid n p s * iid n g s ^ 2) + iid n (coin r) s * (r*b s) := by
    rw [eq]
    have a := mul_nonneg (sub_nonneg.mpr (hb s).2) (sq_nonneg (2-r*iid n g s))
    have c := mul_nonneg (hb s).1 (sq_nonneg (r*iid n g s))
    have pp : 0 ≤ iid n p s := prod_nonneg fun i _ => by simp [p,coin]
    linarith only [mul_nonneg pp a,mul_nonneg pp c]
  have h := sum_le_sum (s:=univ) fun s _ => point s
  rw [← mul_sum,mass,mul_one,sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have v := mul_le_mul_of_nonneg_left m2 (show 0 ≤ r^2/4 by positivity)
  have t := congrArg (fun y => r*y) hr.2.2
  change r/4 ≤ mean (iid n p) _ ∨ _
  unfold mean
  by_contra! bad
  linarith only [bad.1,bad.2,h,v,t,pr]

open scoped Classical in
def freq {n : ℕ} (x : Fin n → S) (i : S) :=
  (∑ j, if x j = i then (1:ℝ) else 0) / n

theorem eventBound {p : S → ℝ} (hp : law p) {n : ℕ} {r : ℝ} (hr : scale n r)
    (z : S → ℝ) (hz : mean p z = 0) (hb : ∀ i, |z i| ≤ 1) :
    ∃ a : (Fin n → S) → ℝ, (∀ x, 0 ≤ a x) ∧ mean (iid n p) a ≤ r ∧
      ∀ x, a x < 1 → ∑ j, z (x j) < 2*r*n := by
  refine ⟨iid n (tilt r z),fun x => prod_nonneg fun j _ => (exp_pos _).le,mgf hp z hz hb hr,?_⟩
  intro x h
  unfold iid tilt at h
  rw [← Real.exp_sum,Real.exp_lt_one_iff,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  apply (mul_lt_mul_iff_right₀ hr.1).mp
  linarith

theorem uniform {p : S → ℝ} (hp : law p) {n : ℕ} {r : ℝ} (hr : scale n r)
    (hn : 0 < n) :
    ∃ a : (Fin n → S) → ℝ, (∀ x, 0 ≤ a x) ∧ mean (iid n p) a ≤ 2*Fintype.card S*r ∧
      ∀ x, a x < 1 → ∀ z : S → ℝ, (∀ i, |z i| ≤ 1) →
        |mean (freq x) z - mean p z| ≤ 2*Fintype.card S*r := by
  classical
  have one (i : S) : ∃ a : (Fin n → S) → ℝ, (∀ x, 0 ≤ a x) ∧ mean (iid n p) a ≤ 2*r ∧
      ∀ x, a x < 1 → |freq x i - p i| ≤ 2*r := by
    let z := fun j => (if j = i then (1:ℝ) else 0) - p i
    have hz : mean p z = 0 := by simp [mean,z,mul_sub,sum_sub_distrib,← sum_mul,hp.2]
    have hb (j : S) : |z j| ≤ 1 := by
      have b : p i ≤ 1 := (single_le_sum (f:=p) (fun k _ => hp.1 k) (mem_univ i)).trans_eq hp.2
      unfold z
      split <;> exact abs_le.mpr ⟨by linarith [hp.1 i],by linarith [hp.1 i]⟩
    obtain ⟨a,pa,ma,ta⟩ := eventBound hp hr z hz hb
    obtain ⟨b,pb,mb,tb⟩ := eventBound hp hr (fun j => -z j)
      (by simpa [mean] using congrArg Neg.neg hz) (by simpa)
    refine ⟨fun x => a x+b x,fun x => add_nonneg (pa x) (pb x),?_,?_⟩
    · unfold mean at *
      simp only [mul_add,sum_add_distrib]
      linarith
    intro x h
    have u := ta x (by linarith [pb x])
    have l := tb x (by linarith [pa x])
    simp only [sum_neg_distrib,z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u l
    have pn : 0 < (n:ℝ) := by positivity
    unfold freq
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pn,div_le_iff₀ pn]
    constructor <;> linarith
  choose a pa ma ta using one
  refine ⟨fun x => ∑ i, a i x,fun x => sum_nonneg fun i _ => pa i x,?_,?_⟩
  · simp only [mean,mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => ma i).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)
  intro x h z hz
  unfold mean
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e (i : S) : |freq x i*z i - p i*z i| ≤ 2*r := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz i)).trans
      (ta i x (lt_of_le_of_lt (single_le_sum (f:=fun k => a k x) (fun k _ => pa k x) (mem_univ i)) h))
  refine (sum_le_sum fun i _ => e i).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)

namespace Pair
variable {X : Type} (M : Pair S X)
theorem selectRule {K : Set (X → ℝ)} (hk : valid K) (q : S → ℝ) (e : ℝ) (he : 0 ≤ e) :
    ∃ b ∈ K, |mean q (M.effect b)| ≤ e ∧
      ∀ a ∈ K, |mean q (M.effect a)| ≤ e → mean q (M.gain a) ≤ mean q (M.gain b) := by
  have cg : Continuous (fun b => mean q (M.gain b)) := by
    apply continuous_finsetSum
    intro i _
    by_cases h : M.label i = true
    · simp only [gain,h,ite_true]; exact continuous_const.mul (continuous_apply _)
    · simp only [gain,ite_eq_right h]; exact continuous_const.mul (continuous_const.sub (continuous_apply _))
  have cp : Continuous (fun b => mean q (M.effect b)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply _).sub (continuous_apply _))
  obtain ⟨b,hb,m⟩ := (hk.1.inter_right (isClosed_le cp.abs (continuous_const (y:=e)))).exists_isMaxOn
    ⟨0,hk.2.1,by simpa [mean,effect] using he⟩ cg.continuousOn
  exact ⟨b,hb.1,hb.2,fun a ha h => m ⟨ha,h⟩⟩

theorem upper {K : Set (X → ℝ)} (hk : valid K) {n : ℕ} {r : ℝ} (hr : scale n r)
    (hn : 0 < n) :
    ∃ L : (Fin n → S) → X → ℝ, (∀ s, L s ∈ K) ∧
      ∀ p, law p → ∀ a ∈ K, mean p (M.effect a) = 0 →
        mean (iid n p) (fun s => M.cost p a (L s)) ≤ 8*Fintype.card S*r := by
  let e := 2*Fintype.card S*r
  have pr := hr.1
  have pe : 0 ≤ e := by unfold e; positivity
  choose L hL hm using fun x : Fin n → S => M.selectRule hk (freq x) e pe
  refine ⟨L,hL,?_⟩
  intro p hp a ha fair
  obtain ⟨w,pw,ew,h⟩ := uniform hp hr hn
  have ge (b) (hb : b ∈ K) (i : S) : |M.gain b i| ≤ 1 := by
    have u := hk.2.2 b hb (M.base i)
    unfold gain
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have fe (b) (hb : b ∈ K) (i : S) : |M.effect b i| ≤ 1 := by
    have u := hk.2.2 b hb (M.base i)
    have v := hk.2.2 b hb (M.path i)
    unfold effect
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have point (x : Fin n → S) : M.cost p a (L x) ≤ 2*e + 2*w x := by
    by_cases hx : w x < 1
    · have close (z) (hz : ∀ i, |z i| ≤ 1) : |mean (freq x) z - mean p z| ≤ e := h x hx z hz
      have u := close _ (fe a ha)
      rw [fair,sub_zero] at u
      have v := (hm x).2 a ha u
      have b := abs_le.mp (close _ (ge a ha))
      have c := abs_le.mp (close _ (ge _ (hL x)))
      have f := abs_le.mp (close _ (fe _ (hL x)))
      have g := abs_le.mp (hm x).1
      exact max_le (by linarith [pw x]) (abs_le.mpr ⟨by linarith [pw x],by linarith [pw x]⟩)
    have bd (z) (hz : ∀ i, |z i| ≤ 1) : -1 ≤ mean p z ∧ mean p z ≤ 1 := by
      apply abs_le.mp
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hp.2.le)
      exact sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (hp.1 i)]
        exact mul_le_of_le_one_right (hp.1 i) (hz i)
    have b := bd _ (ge a ha)
    have c := bd _ (ge _ (hL x))
    have f := bd _ (fe _ (hL x))
    exact max_le (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have j (x : Fin n → S) : iid n p x * M.cost p a (L x) ≤
      iid n p x * (2*e) + 2*(iid n p x * w x) := by
    rw [mul_left_comm (2:ℝ) (iid n p x) (w x),← mul_add]
    exact mul_le_mul_of_nonneg_left (point x) (prod_nonneg fun i _ => hp.1 _)
  refine (sum_le_sum fun i _ => j i).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,total,hp.2,one_pow]
  unfold mean at ew
  unfold e
  linarith
end Pair

theorem hard (n : ℕ) (r : ℝ) (hr : scale n r)
    (L : (Fin n → Bool) → Bool → ℝ) (hL : ∀ s, L s ∈ allScores) :
    ∃ p, law p ∧ ∃ a ∈ allScores, mean p (flipPair.effect a) = 0 ∧
      r/8 ≤ mean (iid n p) (fun s => flipPair.cost p a (L s)) := by
  let b := fun s => max 0 (L s true - L s false)
  have hb (s) : 0 ≤ b s ∧ b s ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ ((hL s).1 false)).trans ((hL s).2 true))⟩
  have prob (δ : ℝ) (h : 0 ≤ δ) (u : δ ≤ 1) : law (coin δ) := by
    constructor
    · intro i; cases i <;> simp [coin] <;> linarith
    · simp [coin]; ring
  have p0 := prob 0 le_rfl zero_le_one
  have pr := hr.1
  have p1 := prob r pr.le hr.2.1
  rcases twoPoint n r hr b hb with h|h
  · let a := fun i : Bool => if i then (1:ℝ) else 0
    refine ⟨coin 0,p0,a,⟨fun i => by cases i <;> simp [a],fun i => by cases i <;> simp [a]⟩,
      by simp [flipPair,Pair.effect,a,mean,coin],?_⟩
    have e (s) : 1-b s ≤ 2*flipPair.cost (coin 0) a (L s) := by
      have m : 1-b s ≤ 2*(mean (coin 0) (flipPair.gain a)-mean (coin 0) (flipPair.gain (L s))) := by
        simp [mean,flipPair,Pair.gain,a,coin]
        linarith [show L s true - L s false ≤ b s from le_max_right _ _]
      exact m.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have u := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (e i)
      (show 0 ≤ iid n (coin 0) i from prod_nonneg fun j _ => p0.1 _)
    simp only [mul_left_comm (iid n (coin 0) _) (2:ℝ),← mul_sum] at u
    unfold mean at h ⊢
    linarith
  refine ⟨coin r,p1,0,⟨le_rfl,zero_le_one⟩,by simp [mean,Pair.effect],?_⟩
  have e (s) : r*b s ≤ flipPair.cost (coin r) 0 (L s) := by
    apply le_trans _ (le_max_right _ _)
    have eq : mean (coin r) (flipPair.effect (L s)) = -(r*(L s true-L s false)) := by
      simp [coin,mean,Pair.effect,flipPair]; ring
    rw [eq,abs_neg]
    unfold b
    rw [mul_max_of_nonneg _ _ pr.le,mul_zero]
    exact max_le (abs_nonneg _) (le_abs_self _)
  exact (show r/8 ≤ r/4 by linarith).trans (h.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (e i) (prod_nonneg fun j _ => p1.1 _)))

end Boundless.Curated.CS_J_FAIR_0031

open Boundless.Curated.CS_J_FAIR_0031 in
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0031.OpenProblem := by
  refine ⟨⟨isCompact_Icc,⟨le_rfl,zero_le_one⟩,fun b hb i => ⟨hb.1 i,hb.2 i⟩⟩,?_⟩
  intro n hn
  exact ⟨existsScale n, fun r hr => ⟨fun _ _ _ M _ hk => M.upper hk hr hn,hard n r hr⟩⟩

#print axioms BR.solution

import Boundless.Problems.Curated.CS_H_CI_0051
/- CS-H-CI-0051. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051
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

theorem reduceLaw (d t : ℝ) (o : Obs) : law d t o = (1+d*t*sign o)/4 := by
  obtain ⟨x,y⟩ := o
  cases x <;> cases y <;> simp [law,channel,sign] <;> ring
theorem normLaw (d t : ℝ) : ∑ o, law d t o = 1 := by
  simp [Fintype.sum_prod_type,reduceLaw,sign]
  ring
theorem small (d t : ℝ) (n : ℕ) (hn : (n:ℝ)*(d*t)^2 ≤ 1/16) :
    3/4 ≤ ∑ x, min (iid n (law d 0) x) (iid n (law d t) x) := by
  let g := fun o => 1+d*t*sign o
  have e : law d t = fun o => law d 0 o * g o := by
    funext o
    simp [reduceLaw,g]
    ring
  rw [e]
  apply productOverlap n _ g (by intro o; simp [reduceLaw]) (normLaw d 0) (by rw [← e]; exact normLaw d t)
  simp [Fintype.sum_prod_type,reduceLaw,sign,g]
  linarith
theorem necessary (d t : ℝ) (n : ℕ) (α β : ℝ) (hab : α+β < 3/4)
    (test : (Fin n → Obs) → ℝ) (ht : ∀ x, 0 ≤ test x ∧ test x ≤ 1)
    (h0 : mean (iid n (law d 0)) test ≤ α)
    (h1 : mean (iid n (law d t)) (fun x => 1-test x) ≤ β) :
    1/16 < (n:ℝ)*(d*t)^2 := by
  by_contra! h
  apply (not_le.mpr hab)
  refine (small d t n h).trans (le_trans ?_ (add_le_add h0 h1))
  unfold mean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  generalize iid n (law d 0) x = a
  generalize iid n (law d t) x = b
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left a b) (ht x).1,
    mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr (ht x).2)]

theorem monoG {a b : ℝ} (h : a ≤ b) (hb : b < 1) : gamma a ≤ gamma b := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1-a) (by linarith : 0 < 1-b)).mpr
  linarith
theorem oddsMap (t G : ℝ) (ht : 0 ≤ t) (hu : t < 1) (hg : 1 ≤ G) :
    (∀ u, 1/G ≤ odds t u ∧ odds t u ≤ G) ↔ gamma t ≤ G := by
  have e : odds t true = gamma t := by
    simp [odds,channel,sign,gamma,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have f : odds t false = 1/gamma t := by
    simp [odds,channel,sign,gamma,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have g : 1 ≤ gamma t := by
    simpa [gamma] using monoG ht hu
  constructor
  · intro h
    rw [← e]
    exact (h true).2
  intro h u
  cases u
  · rw [f]
    exact ⟨one_div_le_one_div_of_le (by linarith) h, (one_div_le_one_div_of_le (by norm_num) g).trans (by simpa)⟩
  · rw [e]
    exact ⟨(one_div_le_one_div_of_le (by norm_num) hg).trans (by simpa),h⟩
theorem continuousBound (n : ℕ) (d M ε t α : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (ht : 0 ≤ t) (hm : t ≤ M) (hu : M < 1) (he : 0 < ε)
    (hn : 0 < (n:ℝ)) (ha : 1 ≤ α*n*(d*ε)^2) :
    mean (iid n (law d t)) (failure d M ε t) ≤ α := by
  have hp (o : Obs) : 0 ≤ law d t o := by
    rw [reduceLaw]
    unfold sign
    split <;> nlinarith [mul_nonneg hd.le ht, mul_le_of_le_one_left ht hd1]
  have hm' : mean (law d t) sign = d*t := by
    simp [mean,Fintype.sum_prod_type,reduceLaw,sign]
    ring
  have hs : ∑ i, law d t i*sign i^2 = 1 := by
    simp [Fintype.sum_prod_type,reduceLaw,sign]
    ring
  have hv := variance (law d t) sign (normLaw d t) n
  rw [hm',hs] at hv
  have hnd : 0 < (n:ℝ)*d := by positivity
  have hr : 0 < (n:ℝ)*d*ε := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  unfold mean
  rw [sum_mul]
  refine le_trans ?_ (hv.trans ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
    unfold failure
    split
    · rw [zero_mul]
      exact sq_nonneg _
    rename_i H
    rw [one_mul]
    by_contra! bad
    have low : t-ε ≤ (∑ i, sign (x i))/((n:ℝ)*d) := by
      apply (le_div_iff₀ hnd).mpr
      by_contra! l
      nlinarith [pow_le_pow_left₀ hr.le (show (n:ℝ)*d*ε ≤ -((∑ i, sign (x i))-n*(d*t)) by linarith) 2]
    have high : (∑ i, sign (x i))/((n:ℝ)*d) ≤ t+ε := by
      apply (div_le_iff₀ hnd).mpr
      by_contra! l
      linarith [pow_le_pow_left₀ hr.le (show (n:ℝ)*d*ε ≤ (∑ i, sign (x i))-n*(d*t) by linarith) 2]
    apply H
    exact ⟨monoG (le_min hm (le_max_of_le_right (by linarith))) (lt_of_le_of_lt (min_le_left _ _) hu),
      monoG (min_le_min le_rfl (max_le (by linarith) (by linarith))) (lt_of_le_of_lt (min_le_left _ _) hu)⟩
  · linarith [mul_le_mul_of_nonneg_left ha hn.le]
theorem marginal (t : ℝ) (b : Bool) : (∑ u, channel t u b / 2) = 1/2 := by
  cases b <;> simp [channel,sign] <;> ring
theorem nonneg (d t : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 ≤ t) (hu : t < 1)
    (x : Obs) : 0 ≤ law d t x := by
  rw [reduceLaw]
  unfold sign
  split <;> nlinarith [mul_nonneg hd ht, mul_le_of_le_one_left ht hd1]
theorem lowerSelector (n : ℕ) (d M ε t α β : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (he : 0 < ε) (ht : 2*ε < t) (hm : t ≤ M) (hu : M < 1)
    (hab : α+β < 3/4) (T : (Fin n → Obs) → ℝ)
    (a : mean (iid n (law d 0)) (fun x => if T x ≤ gamma (2*ε) then 0 else 1) ≤ α)
    (b : mean (iid n (law d t)) (fun x => if T x < gamma t then 1 else 0) ≤ β) :
    1/16 < (n:ℝ)*(d*t)^2 := by
  have g : gamma (2*ε) < gamma t := by
    apply (div_lt_div_iff₀ (by linarith : 0 < 1-2*ε) (by linarith : 0 < 1-t)).mpr
    linarith
  refine necessary d t n α β hab _ ?_ a (le_trans ?_ b)
  · intro x
    split <;> norm_num
  unfold mean
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => nonneg d t hd hd1 (by linarith) (by linarith) _)
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left (lt_of_le_of_lt h g)]
    simp
  split <;> norm_num

theorem diameter {l a b A B t s δ η : ℝ}
    (hl : 0 < l) (hA : l ≤ A) (hB : l ≤ B)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hx : s*A ≤ t*a+δ) (hy : s*B ≤ t*b+δ) (hz : a*b ≤ A*B+η) :
    s ≤ t + δ/l + t*η/l^2 := by
  have pa := hl.trans_le hA
  have pb := hl.trans_le hB
  have pr : 0 ≤ η/l^2 := by positivity
  have aux (c C : ℝ) (hc : l ≤ C) (h : s*C ≤ t*c+δ) (hu : c ≤ C*(1+η/l^2)) :
      s ≤ t + δ/l + t*η/l^2 := by
    apply le_of_mul_le_mul_right _ (hl.trans_le hc)
    have hh := mul_le_mul_of_nonneg_left hc (div_nonneg hd hl.le)
    rw [div_mul_cancel₀ _ hl.ne'] at hh
    linarith [mul_le_mul_of_nonneg_left hu ht,show t*η/l^2=t*(η/l^2) by ring,
      show t*η/l^2*C=t*(C*(η/l^2)) by ring]
  by_cases h : a ≤ A*(1+η/l^2)
  · exact aux a A hA hx h
  apply aux b B hB hy
  by_contra! hb
  have p := mul_lt_mul_of_pos_right (lt_of_not_ge h) (show 0 < b by
    exact lt_trans (by positivity) hb)
  have q := mul_le_mul_of_nonneg_left (show B ≤ b by nlinarith) (show 0 ≤ A*(1+η/l^2) by positivity)
  have k := mul_le_mul_of_nonneg_right (show l^2 ≤ A*B by nlinarith [mul_le_mul hA hB hl.le pa.le]) pr
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')] at k
  linarith


end Boundless.Curated.CS_H_CI_0051
open Boundless.Curated.CS_H_CI_0051 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0051.OpenProblem := by
  refine ⟨marginal,fun d t a b c e => ⟨nonneg d t a b c e,normLaw d t⟩,oddsMap,?_,?_,?_,?_,@diameter⟩
  · intro d t a b h
    funext x
    rw [reduceLaw,reduceLaw,h]
  · intro n d M ε t α hd h1 ht hm hu he _ _ hn ha
    exact continuousBound n d M ε t α hd h1 ht hm hu he hn ha
  · intro n d M ε t α β hd h1 he ht hm hu _ _ hab
    exact lowerSelector n d M ε t α β hd h1 he ht hm hu hab
  · intro d t n α β _ _ _ _ _ _ hab
    exact necessary d t n α β hab

#print axioms BR.solution

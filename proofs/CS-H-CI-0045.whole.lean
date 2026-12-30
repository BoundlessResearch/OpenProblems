import Boundless.Problems.Curated.CS_H_CI_0045
/- CS-H-CI-0045. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0045
open Finset
variable {S Z : Type} [Fintype S] [Fintype Z]

theorem total (n : ℕ) (p : S → ℝ) : ∑ x, iid n p x = (∑ i, p i)^n := by
  simpa [iid] using (Fintype.prod_sum (κ:=fun _ : Fin n => S) (fun _ i => p i)).symm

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


variable {p q D : S → ℝ} {n : ℕ} {ε θ l u b α : ℝ}

theorem mixed (hp : prob p) (hq : prob q) (he : 0 ≤ ε) (hu : ε ≤ 1) :
    prob (mix ε p q) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hp.1 i)) (mul_nonneg he (hq.1 i)),?_⟩
  simp only [mix,sum_add_distrib,← mul_sum,hp.2,hq.2]
  ring

theorem mixMean (p q D : S → ℝ) (ε : ℝ) :
    mean (mix ε p q) D = (1-ε)*mean p D + ε*mean q D := by
  simp only [mix,mean,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem meanBounds (hp : prob p) (hd : extremes D l u) :
    l ≤ mean p D ∧ mean p D ≤ u := by
  have a := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hd.1 i).1 (hp.1 i)
  have c := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hd.1 i).2 (hp.1 i)
  rw [← sum_mul,hp.2,one_mul] at a c
  exact ⟨a,c⟩

theorem linear (D : S → ℝ) (hp : prob p) (n : ℕ) :
    ∑ x, iid n p x * (∑ i, D (x i)) = n * mean p D := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F := fun s : Fin (n+1) → S => iid (n+1) p s * (∑ i, D (s i))
    have e (x : S) (s : Fin n → S) :
        F (Fin.cons x s) = iid n p s * (p x*D x) + iid n p s * (∑ i, D (s i)) * p x := by
      unfold F iid
      rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    change ∑ s, F s = _
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp F,Fintype.sum_prod_type,sum_comm]
    change ∑ s : Fin n → S, ∑ x : S, F (Fin.cons x s) = _
    simp only [e,sum_add_distrib,← mul_sum,hp.2,mul_one]
    rw [← sum_mul,total,hp.2,one_pow,ih,Nat.cast_succ]
    unfold mean
    ring

theorem unbiased (hp : prob p) (D : S → ℝ) (hn : 0 < (n:ℝ)) :
    mean (iid n p) (avg n D) = mean p D := by
  unfold mean avg
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [linear D hp]
  unfold mean
  field_simp

theorem bias {z : S → Z} {Y : S → ℝ} {W : S → Z → ℝ} {m h : Z → ℝ}
    (hc : calibrated p z Y W m h) (g a : Z → ℝ) :
    mean p (score z Y W g a) - mean p (direct W m) = remainder p z m h g a := by
  have f := hc.1 a
  have v := hc.2 g
  have w := hc.2 m
  unfold score remainder mean at *
  simp only [mul_add,sum_add_distrib,v,w]
  rw [← sum_add_distrib,← sum_sub_distrib,← sub_zero (∑ i, (_ - _)),← f,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem exactBreak (hp : prob p) (hd : extremes D l u) (hn : 0 < (n:ℝ))
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    breaks n p D θ ε ↔
      se n p D - (mean p D-θ) < ε*(u-mean p D) ∨
      se n p D + (mean p D-θ) < ε*(mean p D-l) := by
  classical
  have eq (q : S → ℝ) (hq : prob q) :
      mean (iid n (mix ε p q)) (avg n D) = (1-ε)*mean p D+ε*mean q D := by
    rw [unbiased (mixed hp hq he he') D hn,mixMean]
  let dirac := fun i j : S => if j = i then (1:ℝ) else 0
  have dp (i : S) : prob (dirac i) := by
    exact ⟨fun j => by unfold dirac; split <;> norm_num,by simp [dirac]⟩
  have dm (i : S) : mean (dirac i) D = D i := by simp [mean,dirac]
  constructor
  · rintro ⟨q,hq,h⟩
    rw [eq q hq,lt_abs] at h
    rcases h with h|h
    · left; linarith [mul_le_mul_of_nonneg_left (meanBounds hq hd).2 he]
    right; linarith [mul_le_mul_of_nonneg_left (meanBounds hq hd).1 he]
  rintro (h|h)
  · obtain ⟨i,hi⟩ := hd.2.2
    refine ⟨dirac i,dp i,?_⟩
    rw [eq _ (dp i),dm,hi,lt_abs]
    left; linarith
  obtain ⟨i,hi⟩ := hd.2.1
  refine ⟨dirac i,dp i,?_⟩
  rw [eq _ (dp i),dm,hi,lt_abs]
  right; linarith

theorem mse (hp : prob p) (D : S → ℝ) (hn : 0 < (n:ℝ)) :
    mean (iid n p) (fun x => (avg n D x-mean p D)^2) =
    mean p (fun i => (D i-mean p D)^2)/(n:ℝ) := by
  have cm : ∑ i, p i*(D i-mean p D) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,mean,sub_self]
  have a := moment p (fun i => D i-mean p D) hp.2 cm n
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have e (x : Fin n → S) : (avg n D x-mean p D)^2 =
      ((∑ i, D (x i))-n*mean p D)^2 * ((n:ℝ)^2)⁻¹ := by
    unfold avg; field_simp
  change (∑ x, iid n p x * (avg n D x-mean p D)^2) = _
  simp only [e,← mul_assoc,← sum_mul]
  rw [a]
  unfold mean
  field_simp

theorem cover (hp : prob p) (hq : prob q) (hd : extremes D l u) (hn : 0 < (n:ℝ))
    (he : 0 ≤ ε) (he' : ε < 1) (ha : 0 < α) (hb : |mean p D-θ| ≤ b) :
    1-α ≤ coverage n p q D θ ε l u b α := by
  let P := mix ε p q
  have hm : prob P := mixed hp hq he he'.le
  have h := meanBounds hm hd
  have v : mean P (fun i => (D i-mean P D)^2) ≤ (u-l)^2 := by
    have m (i : S) : (D i-mean P D)^2 ≤ (u-l)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by
        constructor <;> linarith [(hd.1 i).1,(hd.1 i).2])) 2
    apply (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (m i) (hm.1 i)).trans
    rw [← sum_mul,hm.2,one_mul]
  have a := (mse hm D hn).le.trans (div_le_div_of_nonneg_right v hn.le)
  let good := fun x : Fin n → S =>
    lower n l u ε b α (avg n D x) ≤ θ ∧ θ ≤ upper n l u ε b α (avg n D x)
  have incl (x : Fin n → S) (hx : |avg n D x-mean P D| ≤ radius n l u α) : good x := by
    unfold P at hx
    rw [mixMean,abs_le] at hx
    rw [abs_le] at hb
    have d := meanBounds hq hd
    have k : 0 < 1-ε := by linarith
    unfold good lower upper
    constructor
    · rw [sub_le_iff_le_add,div_le_iff₀ k]
      linarith [mul_le_mul_of_nonneg_left d.2 he,mul_le_mul_of_nonneg_left hb.2 k.le]
    rw [← sub_le_iff_le_add,le_div_iff₀ k]
    linarith [mul_le_mul_of_nonneg_left d.1 he,mul_le_mul_of_nonneg_left hb.1 k.le]
  let c := fun x => if good x then (1:ℝ) else 0
  have mass : ∑ x, iid n P x = 1 := by rw [total,hm.2,one_pow]
  change 1-α ≤ ∑ x, iid n P x * c x
  by_cases z : l=u
  · have const (i : S) : D i = u := by linarith [(hd.1 i).1,(hd.1 i).2]
    have all (x : Fin n → S) : c x = 1 := by
      apply ite_eq_left
      apply incl
      simp [avg,const,show mean P D = u by linarith,hn.ne',radius,z]
    simp only [all,mul_one,mass]; linarith
  have pos : 0 < radius n l u α := Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero
    (sub_ne_zero.mpr (Ne.symm z))) (by positivity))
  have point (x : Fin n → S) :
      (radius n l u α)^2*iid n P x ≤
      (radius n l u α)^2*(iid n P x*c x)+iid n P x*(avg n D x-mean P D)^2 := by
    have nn : 0 ≤ iid n P x := prod_nonneg fun i _ => hm.1 _
    unfold c
    split
    · simp only [mul_one]; exact le_add_of_nonneg_right (by positivity)
    next hx =>
      have t := pow_le_pow_left₀ pos.le (le_of_not_ge (mt (incl x) hx)) 2
      rw [sq_abs] at t
      linarith [mul_le_mul_of_nonneg_left t nn]
  have g := sum_le_sum (s:=univ) fun x _ => point x
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass] at g
  have r : (radius n l u α)^2*α = (u-l)^2/n := by
    unfold radius; rw [Real.sq_sqrt (by positivity)]; field_simp
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  change (∑ x, iid n P x * (avg n D x-mean P D)^2) ≤ _ at a
  linarith


end Boundless.Curated.CS_H_CI_0045

open Finset Boundless.Curated.CS_H_CI_0045 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0045.OpenProblem := by
  intro S Z _ _ p z Y W m h hp hc n hn g a
  dsimp only
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [unbiased hp _ hpos,bias hc]
  · rintro (rfl|rfl) <;> simp [remainder,mean]
  · intro t
    rw [bias hc]
    unfold remainder mean
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · rw [mse hp _ hpos]
    unfold se mean
    rw [Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)) hpos.le)]
  intro l u hd ε he hu
  rw [← bias hc g a]
  exact ⟨exactBreak hp hd hpos he hu,fun he' _ _ hb ha _ _ hq => cover hp hq hd hpos he he' ha hb⟩

#print axioms BR.solution

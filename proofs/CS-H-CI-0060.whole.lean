import Boundless.Problems.Curated.CS_H_CI_0060
/- CS-H-CI-0060. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0060
open Finset
variable {S : Type} [Fintype S]

theorem lengthFloor {l h P Q : S → ℝ} {x y α : ℝ}
    (hl : ∀ s, l s ≤ h s) (hp : ∀ s, 0 ≤ P s) (hq : ∀ s, 0 ≤ Q s)
    (hx : ∑ s, missed l h x P s ≤ α) (hy : ∑ s, missed l h y Q s ≤ α) :
    |x-y| * ((∑ s, min (P s) (Q s)) - 2*α) ≤ width l h P := by
  have point (s : S) : |x-y| * (min (P s) (Q s) - missed l h x P s -
      missed l h y Q s) ≤ P s * (h s - l s) := by
    have nn := mul_nonneg (hp s) (sub_nonneg.mpr (hl s))
    unfold missed
    split
    · next a =>
      split
      · next b =>
        have ht : |x-y| ≤ h s - l s := abs_le.mpr
          ⟨by linarith [a.1,b.2],by linarith [b.1,a.2]⟩
        rw [sub_zero,sub_zero,mul_comm]
        exact mul_le_mul (min_le_left _ _) ht (abs_nonneg _) (hp s)
      · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by
          linarith [min_le_right (P s) (Q s)])).trans nn
    · split <;> exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
        (by linarith [min_le_left (P s) (Q s),hq s])).trans nn
  have le := sum_le_sum (s:=univ) fun i _ => point i
  rw [← mul_sum, sum_sub_distrib,sum_sub_distrib] at le
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) le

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

theorem lower (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ) {α : ℝ} (ha : α ≤ 1/4)
    (hp : ∀ s, 0 ≤ μ s) (sp : ∑ s, μ s = 1)
    (f : S → ℝ) (hf : ∀ s, |f s| ≤ 1) (hz : (0 : S → ℝ) ∈ F)
    (hm : (fun i => f i/2) ∈ F) (he : (n:ℝ)*(∑ i, μ i * f i ^ 2) ≤ 1)
    (l h : (Fin n → S × Bool) → ℝ) (hc : honest μ ν F n α l h) :
    |mean ν f|/8 ≤ width l h (iid n (row μ 0)) := by
  let p := row μ 0
  let g := fun x : S × Bool => 1 + (if x.2 then f x.1 else -f x.1)/4
  have ep : ∀ i, 0 ≤ p i := by intro i; simp [p,row]; exact div_nonneg (hp _) (by norm_num)
  have eg (x : S × Bool) : 0 ≤ g x := by
    have a := abs_le.mp (hf x.1)
    unfold g
    split <;> linarith
  have pq : row μ (fun i => f i / 2) = fun x => p x * g x := by
    funext x
    obtain ⟨x,b⟩ := x
    cases b <;> simp [row,p,g] <;> (left; ring)
  have e₁ : ∑ i, p i = 1 := by
    rw [Fintype.sum_prod_type,← sp]
    exact sum_congr rfl fun i _ => by simp [p,row]; ring
  have e₂ : ∑ i, p i*g i = 1 := by
    rw [Fintype.sum_prod_type,← sp]
    exact sum_congr rfl fun i _ => by simp [p,row,g]; ring
  have e₃ : ∑ i, p i*g i^2 = 1 + (∑ i, μ i * f i^2)*(1/16) := by
    rw [Fintype.sum_prod_type,sum_mul,← sp,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [p,row,g,sp]; ring
  have ov := productOverlap n p g ep e₁ e₂ (by rw [e₃]; linarith)
  have hy := hc.2 _ hm
  rw [pq] at hy
  have H := lengthFloor hc.1 (fun s => prod_nonneg fun i _ => ep (s i))
    (fun s => prod_nonneg fun i _ => mul_nonneg (ep (s i)) (eg (s i))) (hc.2 _ hz) hy
  have em : mean ν (fun i => f i / 2) = mean ν f / 2 := by
    simp only [mean,div_eq_mul_inv,mul_assoc,sum_mul]
  rw [em,show mean ν 0 = 0 by simp [mean],zero_sub,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  change _ ≤ width l h (iid n p)
  have zz : (1:ℝ)/4 ≤ (∑ s, min (iid n p s) (iid n (fun i => p i*g i) s)) - 2*α := by linarith only [ov,ha]
  exact le_trans (le_of_eq (show |mean ν f| / 8 = |mean ν f| / 2 * (1/4) by ring)) ((mul_le_mul_of_nonneg_left zz (by positivity)).trans H)
theorem firstOrder (u v w : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → u ≤ (1-t)*u + t*v + t^2*w) : u ≤ v := by
  apply le_of_forall_pos_le_add
  intro ε he
  have den : 0 < |w| + ε := by positivity
  let t := ε / (|w| + ε)
  have ht : 0 < t := div_pos he den
  have hu : t ≤ 1 := (div_le_one den).mpr (le_add_of_nonneg_left (abs_nonneg w))
  have eq : t * (|w| + ε) = ε := div_mul_cancel₀ _ den.ne'
  have b : t*w ≤ ε := (mul_le_mul_of_nonneg_left
    ((le_abs_self w).trans (le_add_of_nonneg_right he.le)) ht.le).trans_eq eq
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith [h t ht hu,mul_le_mul_of_nonneg_left b ht.le]

theorem support (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ)
    (hp : ∀ s, 0 ≤ μ s) (hz : (0 : S → ℝ) ∈ F) (hc : IsCompact F)
    (cv : Convex ℝ F) (sym : ∀ f ∈ F, -f ∈ F) :
    ∃ h ∈ F, ∃ d : ℝ, 0 ≤ d ∧ d ≤ mean ν h ∧ dot n μ h h ≤ 1 ∧
    ∀ f ∈ F, |mean ν f - 2*d*dot n μ h f| ≤ d := by
  have pos (f : S → ℝ) : 0 ≤ dot n μ f f := by
    refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
    rw [mul_assoc]; exact mul_nonneg (hp i) (mul_self_nonneg _)
  let r := fun f => mean ν f / (1 + dot n μ f f)
  have cr : Continuous r := by
    unfold r mean dot
    apply Continuous.div
    · exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    · exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).mul (continuous_apply i)))
    · exact fun f => (by linarith [pos f] : 0 < 1 + dot n μ f f).ne'
  obtain ⟨h,hh,m⟩ := hc.exists_isMaxOn ⟨0,hz⟩ cr.continuousOn
  let d := r h
  have dp : 0 ≤ d := by simpa [r,mean] using (show r 0 ≤ d from m hz)
  have eq : mean ν h = d*(1+dot n μ h h) :=
    (div_mul_cancel₀ _ (by linarith [pos h] : 1 + dot n μ h h ≠ 0)).symm
  have bound (f) (hf : f ∈ F) : mean ν f ≤ d*(1+dot n μ f f) :=
    (div_le_iff₀ (by linarith [pos f] : 0 < 1 + dot n μ f f)).mp (m hf)
  have dir (f) (hf : f ∈ F) :
      mean ν f - 2*d*dot n μ h f ≤ mean ν h - 2*d*dot n μ h h := by
    apply neg_le_neg_iff.mp
    refine firstOrder _ _ (d*(dot n μ h h - 2*dot n μ h f + dot n μ f f)) ?_
    intro t ht hu
    let y := (1-t) • h + t • f
    have b : mean ν y ≤ d*(1+dot n μ y y) :=
      bound _ (cv hh hf (sub_nonneg.mpr hu) ht.le (sub_add_cancel _ _))
    have e : mean ν y = (1-t)*mean ν h + t*mean ν f := by
      simp only [mean,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have q : dot n μ y y = (1-t)^2*dot n μ h h + 2*t*(1-t)*dot n μ h f + t^2*dot n μ f f := by
      simp only [dot,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e,q] at b
    linarith only [eq,b]
  have en : d*dot n μ h h ≤ d := by
    have b := dir _ hz
    rw [show mean ν 0 = 0 by simp [mean],show dot n μ h 0 = 0 by simp [dot]] at b
    linarith
  rcases dp.eq_or_lt with z|p
  · refine ⟨0,hz,0,le_rfl,by simp [mean],by simp [dot],fun f hf => ?_⟩
    have u := bound _ hf
    have v := bound _ (sym f hf)
    rw [show mean ν (-f) = -mean ν f by simp [mean]] at v
    rw [← z] at u v
    simp only [mul_zero,zero_mul,sub_zero]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨h,hh,d,dp,by linarith [mul_nonneg dp (pos h)],(mul_le_mul_iff_right₀ p).mp ?_,?_⟩
  · simpa using en
  intro f hf
  have v := dir _ (sym f hf)
  rw [show mean ν (-f) = -mean ν f by simp [mean],
    show dot n μ h (-f) = -dot n μ h f by simp [dot]] at v
  exact abs_le.mpr ⟨by linarith [mul_nonneg dp (pos h)],by linarith [dir f hf,mul_nonneg dp (pos h)]⟩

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

theorem upper (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ)
    (hp : ∀ s, 0 ≤ μ s) (sp : ∑ s, μ s = 1)
    (bd : ∀ f ∈ F, ∀ s, |f s| ≤ 1)
    (h : S → ℝ) (d t α : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (ha : 16 ≤ α*t^2)
    (en : dot n μ h h ≤ 1) (bias : ∀ f ∈ F, |mean ν f - 2*d*dot n μ h f| ≤ d) :
    ∃ l u, honest μ ν F n α l u ∧ ∀ s, u s - l s = 2*(1+t)*d := by
  let z := fun x : S × Bool => 4*d*(if x.2 then h x.1 else -h x.1)
  let c := fun s : Fin n → S × Bool => ∑ i, z (s i)
  let w := (1+t)*d
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨fun s => c s-w,fun s => c s+w,⟨fun s => by linarith,?_⟩,fun s => by unfold w; ring⟩
  intro f hf
  let p := row μ f
  have pp (x : S × Bool) : 0 ≤ p x := by
    have a := abs_le.mp (bd f hf x.1)
    exact mul_nonneg (div_nonneg (hp _) (by norm_num)) (by split <;> linarith)
  have mass : ∑ x, p x = 1 := by
    rw [Fintype.sum_prod_type,← sp]
    exact sum_congr rfl fun i _ => by simp [p,row]; ring
  have e : n * mean p z = 2*d*dot n μ h f := by
    unfold mean dot
    rw [Fintype.sum_prod_type]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => by simp [p,row,z]; ring
  have q : (n:ℝ)*(∑ x, p x*z x^2) = 16*d^2*dot n μ h h := by
    unfold dot
    rw [Fintype.sum_prod_type]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => by simp [p,row,z]; ring
  have b := abs_le.mp (bias f hf)
  rw [← e] at b
  have aa : 0 ≤ α := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ α*t^2) (by positivity)
  rcases hd.eq_or_lt with r|r
  · have fz : mean ν f = 0 := by have a := abs_le.mp (bias f hf); rw [← r] at a; linarith
    simpa [missed,c,w,z,← r,fz] using aa
  have pt (s : Fin n → S × Bool) :
      (t*d)^2 * missed (fun x => c x-w) (fun x => c x+w) (mean ν f) (iid n p) s ≤
        iid n p s * (c s - n * mean p z)^2 := by
    have a : 0 ≤ iid n p s := prod_nonneg fun i _ => pp _
    unfold missed
    split
    · rw [mul_zero]; positivity
    next bad =>
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ a
      apply sq_le_sq.mpr
      rw [abs_of_pos (by positivity : 0 < t*d)]
      by_contra! small
      have sm := abs_lt.mp small
      unfold w at bad
      exact bad ⟨by linarith, by linarith⟩
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (t*d)^2)).mp
  rw [mul_sum]
  refine (sum_le_sum fun i _ => pt i).trans ((variance p z mass n).trans ?_)
  rw [q]
  linarith only [mul_le_mul_of_nonneg_left en (show 0 ≤ 16*d^2 by positivity),
    mul_le_mul_of_nonneg_right ha (sq_nonneg d)]
theorem avg (μ f : S → ℝ) (G : Finset S) :
    mean (weights μ G) f = (∑ i ∈ G, μ i*f i)/mass μ G := by
  classical
  unfold mean weights
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem avgBound (μ f : S → ℝ) (G : Finset S) (hp : ∀ i, 0 ≤ μ i)
    (hg : 0 < mass μ G) (a b : ℝ) (h : ∀ i ∈ G, |a-f i| ≤ b) :
    |a - mean (weights μ G) f| ≤ b := by
  rw [avg,abs_le]
  have e : ∑ i ∈ G, μ i*(a-f i) = mass μ G*a - ∑ i ∈ G, μ i*f i := by
    simp only [mass,mul_sub,sum_sub_distrib,sum_mul]
  have l : mass μ G*(-b) ≤ ∑ i ∈ G, μ i*(a-f i) := by
    rw [mass,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (abs_le.mp (h i hi)).1 (hp i)
  have u : ∑ i ∈ G, μ i*(a-f i) ≤ mass μ G*b := by
    rw [mass,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (abs_le.mp (h i hi)).2 (hp i)
  constructor
  · rw [le_sub_comm,div_le_iff₀ hg]; linarith
  · rw [sub_le_comm,le_div_iff₀ hg]; linarith

theorem region (μ D : S → ℝ) (d : S → S → ℝ) (G B N : Finset S)
    (n : ℕ) (r α t : ℝ) (hp : ∀ i, 0 ≤ μ i) (sp : ∑ i, μ i = 1)
    (geo : geometry μ D d G B N n r) (ha : α ≤ 1/4) (ht : 0 < t)
    (htα : 16 ≤ α*t^2) : regionRate μ d G n r α t := by
  classical
  obtain ⟨hg,sub,hr,hu,bal,near,nn,zero,lip,cover,vol⟩ := geo
  have hb : 0 < mass μ B := hg.trans_le (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hp i)
  have dp (i j) := (abs_nonneg _).trans (lip i j)
  constructor
  · intro l u hc
    let f := fun i => max 0 (r/2 - D i)
    have lim (i) : 0 ≤ f i ∧ f i ≤ r/2 :=
      ⟨le_max_left _ _,max_le (by positivity) (sub_le_self _ (nn i))⟩
    have df (i j) : |f i - f j| ≤ d i j := by
      have e := abs_le.mp (lip i j)
      have p := dp i j
      unfold f
      rcases le_total 0 (r/2-D i) with a|a <;> rcases le_total 0 (r/2-D j) with b|b <;>
        simp only [max_eq_left,max_eq_right,a,b] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    have small : (fun i => f i/2) ∈ smooth d := by
      constructor
      · intro i; exact abs_le.mpr ⟨by linarith [(lim i).1],by linarith [(lim i).2]⟩
      · intro i j
        have e := abs_le.mp (df i j)
        exact abs_le.mpr ⟨by linarith [dp i j],by linarith [dp i j]⟩
    have energy : ∑ i, μ i * f i^2 ≤ mass μ N * (r/2)^2 := by
      rw [mass,sum_mul]
      have eq : ∑ i, μ i * f i^2 = ∑ i ∈ N, μ i * f i^2 := by
        apply (sum_subset (subset_univ N) ?_).symm
        intro i _ hi
        have a := le_of_not_gt (mt (cover i) hi)
        simp [f,max_eq_left (sub_nonpos.mpr a)]
      rw [eq]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (lim i).1 (lim i).2 2) (hp i)
    have en : (n:ℝ)*(∑ i, μ i*f i^2) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (energy.trans
        (mul_le_mul_of_nonneg_right vol (sq_nonneg _))) (Nat.cast_nonneg n)).trans ?_
      linarith only [bal]
    have target : mean (weights μ G) f = r/2 := by
      rw [avg,div_eq_iff hg.ne',mass,mul_sum]
      exact sum_congr rfl fun i hi => by simp [f,zero i hi,max_eq_right (by positivity : 0 ≤ r/2),mul_comm]
    have hz : (0 : S → ℝ) ∈ smooth d := by simp [smooth,dp]
    have h := lower μ (weights μ G) _ n ha hp sp f (fun i =>
      (abs_of_nonneg (lim i).1).le.trans (by linarith [(lim i).2])) hz small en l u hc
    rw [target,abs_of_pos (by positivity : 0 < r/2)] at h
    linarith
  · let h := fun i => if i ∈ B then r/6 else 0
    have rep (f : S → ℝ) : dot n μ h f = (n:ℝ)*(r/6)*(∑ i ∈ B, μ i*f i) := by
      unfold dot
      rw [mul_assoc]
      congr 1
      rw [mul_sum,← sum_filter_of_ne (s := univ) (p := fun i => i ∈ B)
        (f:=fun i => μ i*h i*f i) (by intro i _ hi; by_contra b; simp [h,b] at hi)]
      rw [filter_mem_eq_inter,univ_inter]
      exact sum_congr rfl fun i hi => by simp [h,hi]; ring
    have en : dot n μ h h ≤ 1 := by
      have e : ∑ i ∈ B, μ i*h i = mass μ B*(r/6) := by
        rw [mass,sum_mul]
        exact sum_congr rfl fun i hi => by simp [h,hi]
      rw [rep,e]
      linarith only [bal]
    have bias (f) (hf : f ∈ smooth d) : |mean (weights μ G) f - 2*(3*r)*dot n μ h f| ≤ 3*r := by
      have eq : 2*(3*r)*dot n μ h f = mean (weights μ B) f := by
        rw [rep,avg,eq_div_iff hb.ne']
        linarith only [congrArg (fun y => y * (∑ i ∈ B, μ i*f i)) bal]
      rw [eq]
      rcases near with e|e
      · rw [e,sub_self,abs_zero]; positivity
      rw [abs_sub_comm]
      apply avgBound μ f G hp hg
      intro i hi
      rw [abs_sub_comm]
      exact avgBound μ f B hp hb _ _ fun j hj => (hf.2 i j).trans (e i hi j hj)
    obtain ⟨l,u,hu',w⟩ := upper μ (weights μ G) (smooth d) n hp sp
      (fun _ hf => hf.1) h (3*r) t α (by positivity) ht htα en bias
    exact ⟨l,u,hu',fun s => by rw [w]; exact le_of_eq (by ring)⟩

end Boundless.Curated.CS_H_CI_0060

open Boundless.Curated.CS_H_CI_0060 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0060.OpenProblem := by
  refine ⟨?_,fun _ _ μ D d G B N n r α t => region μ D d G B N n r α t⟩
  intro S inst μ ν F n α t hp sp hz hc cv sym bd ha ht htα
  constructor
  · intro f hf he l u hu
    have hm := cv hf hz (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [show (1/2:ℝ) • f + (1/2:ℝ) • (0 : S → ℝ) = fun i => f i/2 by
      funext i; simp; ring] at hm
    exact lower μ ν F n ha hp sp f (bd _ hf) hz hm (by simpa only [dot,mul_assoc,← sq] using he) l u hu
  obtain ⟨h,hh,d,hd,b,en,bias⟩ := support μ ν F n hp hz hc cv sym
  obtain ⟨l,u,hu,hw⟩ := upper μ ν F n hp sp bd h d t α hd ht htα en bias
  refine ⟨h,hh,en,l,u,hu,fun s => ?_⟩
  rw [hw]
  exact mul_le_mul_of_nonneg_left (b.trans (le_abs_self _)) (by positivity)

#print axioms BR.solution

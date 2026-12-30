import Boundless.Problems.Curated.CS_H_CI_0078
/- CS-H-CI-0078. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0078
open Finset
variable {I : Type} [LinearOrder I]

variable {G H x y : ℝ}
theorem basic (hg : 1 ≤ G) (hx : 0 ≤ x) : x/G ≤ x ∧ x ≤ G*x := by
  exact ⟨div_le_self hx hg,le_mul_of_one_le_left hx hg⟩

theorem inc (hg : 1 ≤ G) (h : x ≤ y) : band G (y-x) (hi G y-hi G x) := by
  have e := basic hg (sub_nonneg.mpr h)
  unfold hi band
  rw [sub_div]
  rcases le_total (G*x) (1-(1-x)/G) with a|a <;>
    rcases le_total (G*y) (1-(1-y)/G) with b|b <;>
    simp only [min_eq_left a,min_eq_right a,min_eq_left b,min_eq_right b] <;>
    constructor <;> simp only [div_eq_mul_inv] at * <;> linarith

theorem origin (hg : 1 ≤ G) : hi G 0 = 0 ∧ hi G 1 = 1 := by
  simp [hi,min_eq_right hg, show G⁻¹ ≤ 1 by simpa using (basic hg zero_le_one).1]

theorem ratio (hg : 1 ≤ G) (hx : 0 ≤ x) (h : x ≤ y) :
    x * hi G y ≤ y * hi G x := by
  have hy := hx.trans h
  have v := mul_le_mul_of_nonneg_left (min_le_left (G*y) (1-(1-y)/G)) hx
  have u := mul_le_mul_of_nonneg_left (min_le_right (G*y) (1-(1-y)/G)) hx
  unfold hi
  rcases le_total (G*x) (1-(1-x)/G) with a|a
  · rw [min_eq_left a]
    linarith
  rw [min_eq_right a]
  have e := mul_le_mul_of_nonneg_left (basic hg zero_le_one).1 (sub_nonneg.mpr h)
  simp only [div_eq_mul_inv] at *
  linarith

theorem scaled (hg : 1 ≤ G) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ y) : y*(hi G y-hi G x)^2 ≤ G*(y-x)^2 := by
  have e := inc hg h
  have v : 0 ≤ hi G y-hi G x := (div_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ G by linarith)).trans e.1
  have u : hi G y ≤ 1 := (min_le_right _ _).trans
    (sub_le_self _ (div_nonneg (sub_nonneg.mpr hy.2) (by linarith)))
  have d : y*(hi G y-hi G x) ≤ y-x := by
    linarith [ratio hg hx.1 h,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_right d v,mul_le_mul_of_nonneg_left e.2 (sub_nonneg.mpr h)]

theorem stable (hg : 1 ≤ G) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*(hi G y-hi G x)^2 ≤ G*(y-x)^2 := by
  rcases le_total x y with h|h
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (scaled hg hx hy h)
  linarith [scaled hg hy hx h]

theorem phase (hg : 1 < G) :
    G*x ≤ 1-(1-x)/G ↔ (G+1)*x ≤ 1 := by
  have gp : 0 < G := by linarith
  rw [le_sub_comm,div_le_iff₀ gp]
  constructor
  · intro h
    by_contra! hn
    linarith [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hn)]
  · intro h
    linarith [mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr h)]

theorem propagation {S : Type} [Fintype S] (p f : S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : 1 ≤ G)
    (hx : 0 < x) (hu : x ≤ 1) {n : ℝ}
    (hv : ∑ i, p i*(f i-x)^2 ≤ x/n) :
    ∑ i, p i*(hi G (f i)-hi G x)^2 ≤ G/n := by
  apply le_of_mul_le_mul_left _ hx
  rw [mul_sum]
  have k (i : S) : x*(p i*(hi G (f i)-hi G x)^2) ≤ G*(p i*(f i-x)^2) := by
    linarith [mul_le_mul_of_nonneg_left (stable hg ⟨hx.le,hu⟩ (hf i)) (hp i)]
  apply (sum_le_sum (s:=univ) (fun i _ => k i)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ G)).trans (le_of_eq (by ring))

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

theorem cell {n : ℕ} (hn : 0 < (n:ℝ)) {p : Bool → ℝ} (hp : ∑ i, p i = 1) (o : Bool) :
    ∑ x, iid n p x * (emp x o - p o)^2 ≤ p o / n := by
  let z := fun i : Bool => if i = o then (1:ℝ) else 0
  have v := variance p z hp n
  have m : mean p z = p o := by simp [mean,z]
  have e : ∑ i, p i*z i^2 = p o := by simp [z]
  rw [e,m] at v
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [mul_sum]
  have eq (x : Fin n → Bool) : (n:ℝ)^2*(iid n p x*(emp x o-p o)^2) =
      iid n p x*((∑ i, z (x i)) - (n:ℝ)*p o)^2 := by
    unfold emp z
    field_simp
  simp_rw [eq]
  exact v.trans (by field_simp; exact le_rfl)

theorem bernSum (x : ℝ) : ∑ b, bern x b = 1 := by simp [bern]
theorem bernPos (hx : x ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ bern x b := by
  cases b
  · exact sub_nonneg.mpr hx.2
  exact hx.1

theorem unitHi (hg : 1 ≤ G) (hx : x ∈ Set.Icc (0:ℝ) 1) : hi G x ∈ Set.Icc (0:ℝ) 1 := by
  have e := (inc hg hx.1).1
  rw [(origin hg).1,sub_zero,sub_zero] at e
  exact ⟨(div_nonneg hx.1 (by linarith)).trans e,(min_le_right _ _).trans
    (sub_le_self _ (div_nonneg (sub_nonneg.mpr hx.2) (by linarith)))⟩

theorem plugin {n : ℕ} (hn : 0 < (n:ℝ)) (hg : 1 ≤ G) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    risk n G x (fun s => hi G (emp s true)) ≤ min 1 (G/n) := by
  have v := cell hn (bernSum x) true
  change ∑ s, iid n (bern x) s*(emp s true-x)^2 ≤ x/n at v
  have hz (s : Fin n → Bool) : 0 ≤ iid n (bern x) s := prod_nonneg fun _ _ => bernPos hx _
  have he (s : Fin n → Bool) : emp s true ∈ Set.Icc (0:ℝ) 1 := by
    unfold emp
    constructor
    · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hn.le
    apply (div_le_one hn).mpr
    exact (sum_le_sum (fun i _ => show (if s i = true then (1:ℝ) else 0) ≤ 1 by
      split <;> norm_num)).trans (by simp)
  apply le_min
  · apply le_trans _ (show ∑ s, iid n (bern x) s ≤ 1 by rw [total,bernSum,one_pow])
    apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (hz i)
    obtain ⟨a,b⟩ := unitHi hg (he i)
    obtain ⟨c,d⟩ := unitHi hg hx
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(hi G (emp i true)-hi G x))
      (by linarith : 0 ≤ 1+(hi G (emp i true)-hi G x))]
  rcases hx.1.eq_or_lt with h|h
  · subst x
    rw [zero_div] at v
    have k := mul_le_mul_of_nonneg_left v (sq_nonneg G)
    rw [mul_zero,mul_sum] at k
    apply le_trans _ (k.trans (div_nonneg (by linarith : 0 ≤ G) hn.le))
    apply sum_le_sum
    intro i _
    rw [(origin hg).1,sub_zero,sub_zero,mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (unitHi hg (he i)).1
      (min_le_left _ _) _) (hz i)
  exact propagation _ (fun s => emp s true) hz he hg h hx.2 v

theorem testing {n : ℕ} (T : (Fin n → Bool) → ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ho : 3/4 ≤ ∑ s, min (iid n (bern x) s) (iid n (bern y) s)) :
    3/4*(hi G y-hi G x)^2 ≤ 2*(risk n G x T + risk n G y T) := by
  apply (mul_le_mul_of_nonneg_right ho (sq_nonneg _)).trans
  unfold risk
  rw [sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro s _
  let a := iid n (bern x) s
  let b := iid n (bern y) s
  have hm : 0 ≤ min a b := le_min (prod_nonneg fun _ _ => bernPos hx _)
    (prod_nonneg fun _ _ => bernPos hy _)
  have e : (hi G y-hi G x)^2 ≤ 2*((T s-hi G x)^2+(T s-hi G y)^2) := by
    nlinarith [sq_nonneg (2*T s-hi G x-hi G y)]
  apply (mul_le_mul_of_nonneg_left e hm).trans
  change _ ≤ 2*(a*_+b*_)
  linarith [mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg (T s-hi G x)),
    mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg (T s-hi G y))]

theorem small (hg : 1 ≤ G) (h : (G+1)*x ≤ 1) : hi G x = G*x := by
  rcases hg.eq_or_lt with rfl|a
  · simp [hi]
  exact min_eq_left ((phase a).mpr h)

theorem lowerRisk {n : ℕ} (hn : 0 < (n:ℝ)) (hg : 1 ≤ G)
    (T : (Fin n → Bool) → ℝ) {R : ℝ}
    (hr : ∀ x ∈ Set.Icc (0:ℝ) 1, risk n G x T ≤ R) :
    3 * min 1 (G/n) ≤ 65536*R := by
  have gp : 0 < G := by linarith
  let x := 1/(4*G)
  let m := min 1 (G/n)
  let t := Real.sqrt m/8
  let y := x*(1+t*(1-x))
  let g := fun b : Bool => if b then 1+t*(1-x) else 1-t*x
  have ex : G*x = 1/4 := by unfold x; field_simp
  have hx : 0 < x := by unfold x; positivity
  have ux : x ≤ 1/4 := by nlinarith
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t^2 = m/64 := by unfold t; rw [div_pow,Real.sq_sqrt hm]; norm_num
  have ut : t ≤ 1 := by nlinarith [show m ≤ 1 from min_le_left _ _]
  have hy : 0 ≤ y := mul_nonneg hx.le (by nlinarith)
  have uy : y ≤ 2*x := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left (show 1+t*(1-x) ≤ 2 by nlinarith) hx.le]
  have a : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.le,by linarith⟩
  have b : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy,by linarith⟩
  have eq : (fun i => bern x i*g i) = bern y := by
    funext i
    cases i <;> simp [bern,g,y]; ring
  have v := productOverlap n (bern x) g (bernPos a) (bernSum x)
    (by rw [eq]; exact bernSum y) (by
      have e : (∑ i, bern x i*g i^2)-1 = x*(1-x)*t^2 := by simp [g,bern]; ring
      rw [e,hs]
      have k : m*n ≤ G := (le_div_iff₀ hn).mp (min_le_right _ _)
      have l := mul_le_mul_of_nonneg_left k hx.le
      have d : 0 ≤ (n:ℝ)*x*x*m := by positivity
      linarith)
  rw [eq] at v
  have w := testing (G:=G) T a b v
  have u : t/8 ≤ hi G y-hi G x := by
    rw [small hg (show (G+1)*y ≤ 1 by nlinarith [mul_le_mul_of_nonneg_left uy gp.le]),
        small hg (show (G+1)*x ≤ 1 by linarith)]
    unfold y
    rw [← mul_assoc,ex]
    nlinarith
  have s := pow_le_pow_left₀ (show 0 ≤ t/8 by positivity) u 2
  change 3*m ≤ _
  linarith [hr x a,hr y b]

variable [Fintype I]

theorem single {n : ℕ} (hn : 0 < (n:ℝ)) (hg : 1 ≤ G) (p z : S → ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    ∑ s, iid n p s*(hi G (tailAvg z s)-hi G (mean p z))^2 ≤ min 1 (G/n) := by
  have x : mean p z ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨sum_nonneg fun i _ => mul_nonneg (hp i) (hz i).1,
      (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hz i).2).trans sp.le⟩
  have e (s : Fin n → S) : tailAvg z s ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sum_nonneg fun i _ => (hz _).1) hn.le,
      (div_le_one hn).mpr ((sum_le_sum fun i _ => (hz (s i)).2).trans (by simp))⟩
  have v : ∑ s, iid n p s*(tailAvg z s-mean p z)^2 ≤ mean p z/n := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    rw [mul_sum]
    have eq (s : Fin n → S) : (n:ℝ)^2*(iid n p s*(tailAvg z s-mean p z)^2) =
        iid n p s*((∑ i, z (s i)) - (n:ℝ)*mean p z)^2 := by
      unfold tailAvg
      field_simp
    simp_rw [eq]
    apply (variance p z sp n).trans
    have f : ∑ i, p i * z i ^ 2 ≤ mean p z := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by nlinarith [(hz i).1,(hz i).2]) (hp i)
    exact (mul_le_mul_of_nonneg_left f hn.le).trans (by field_simp; exact le_rfl)
  have k (s : Fin n → S) : 0 ≤ iid n p s := prod_nonneg fun _ _ => hp _
  apply le_min
  · apply le_trans _ (show ∑ s, iid n p s ≤ 1 by rw [total,sp,one_pow])
    apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (k i)
    obtain ⟨a,b⟩ := unitHi hg (e i)
    obtain ⟨c,d⟩ := unitHi hg x
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(hi G (tailAvg z i)-hi G (mean p z)))
      (by linarith : 0 ≤ 1+(hi G (tailAvg z i)-hi G (mean p z)))]
  rcases x.1.eq_or_lt with h|h
  · rw [← h,zero_div] at v
    rw [← h]
    have u := mul_le_mul_of_nonneg_left v (sq_nonneg G)
    rw [mul_zero,mul_sum] at u
    apply le_trans _ (u.trans (div_nonneg (by linarith : 0 ≤ G) hn.le))
    apply sum_le_sum
    intro i _
    rw [(origin hg).1,sub_zero,sub_zero,mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (unitHi hg (e i)).1
      (min_le_left _ _) _) (k i)
  exact propagation _ _ k e hg h x.2 v

omit [LinearOrder I] in
theorem many {n : ℕ} (hn : 0 < (n:ℝ)) (hg : 1 ≤ G) (p : S → ℝ) (z : I → S → ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hz : ∀ i j, z i j ∈ Set.Icc (0:ℝ) 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) :
    ∑ s, iid n p s*(endpoint G w (fun i => tailAvg (z i) s) -
      endpoint G w (fun i => mean p (z i)))^2 ≤ min 1 (G/n) := by
  let d := fun (s : Fin n → S) i => hi G (tailAvg (z i) s)-hi G (mean p (z i))
  have j (s : Fin n → S) : (endpoint G w (fun i => tailAvg (z i) s) -
      endpoint G w (fun i => mean p (z i)))^2 ≤ ∑ i, w i*(d s i)^2 := by
    let a := ∑ i, w i*d s i
    have b : endpoint G w (fun i => tailAvg (z i) s) -
        endpoint G w (fun i => mean p (z i)) = a := by
      simp only [a,d,endpoint,mul_sub,sum_sub_distrib]
    rw [b]
    have h : 0 ≤ ∑ i, w i*(d s i)^2 - 2*a*(∑ i, w i*d s i) + a^2*(∑ i, w i) := by
      rw [mul_sum _ _ (2*a),mul_sum _ _ (a^2),← sum_sub_distrib,← sum_add_distrib]
      apply sum_nonneg
      intro i _
      linarith [mul_nonneg (hw i) (sq_nonneg (d s i-a))]
    rw [sw] at h
    change 0 ≤ _ - 2*a*a + _ at h
    linarith
  apply (sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (j s)
    (show 0 ≤ iid n p s from prod_nonneg fun _ _ => hp _)).trans
  simp only [mul_sum,mul_left_comm (iid n p _) (w _)]
  rw [sum_comm]
  apply le_trans _ (show (∑ i, w i * min 1 (G/n)) ≤ min 1 (G/n) by rw [← sum_mul,sw,one_mul])
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (single hn hg p (z i) hp sp (hz i)) (hw i)
def envelope (G : ℝ) (f : ℝ → ℝ) :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ x y, x ≤ y → band G (y-x) (f y-f x)

theorem topEnv (hg : 1 ≤ G) : envelope G (hi G) :=
  ⟨(origin hg).1,(origin hg).2,fun _ _ h => inc hg h⟩
variable {w p q : I → ℝ}
omit [Fintype I] in
theorem realize (hg : 1 ≤ G) (hp : tails p) {f : ℝ → ℝ} (hf : envelope G f) :
    model G p (fun i => f (p i)) := by
  have mon : Monotone f := fun x y h => sub_nonneg.mp
    ((div_nonneg (sub_nonneg.mpr h) (show 0 ≤ G by linarith)).trans (hf.2.2 x y h).1)
  refine ⟨⟨mon.comp hp.1,fun i => ?_⟩,fun i => ?_,fun i j h => hf.2.2 _ _ (hp.1 h)⟩
  · exact ⟨hf.1 ▸ mon (hp.2 i).1,hf.2.1 ▸ mon (hp.2 i).2⟩
  · constructor
    · simpa only [hf.1,sub_zero] using hf.2.2 _ _ (hp.2 i).1
    · simpa only [hf.2.1] using hf.2.2 _ _ (hp.2 i).2

theorem extremal (hw : ∀ i, 0 ≤ w i) (hq : model G p q) :
    ∑ i, w i*q i ≤ endpoint G w p := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (le_min (hq.2.1 i).1.2 (by linarith [(hq.2.1 i).2.1])) (hw i)

theorem large (hg : 1 ≤ G) (h : 1 ≤ (G+1)*x) : hi G x = 1-(1-x)/G := by
  apply min_eq_right
  rw [sub_le_comm,le_div_iff₀ (show 0 < G by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]

omit [LinearOrder I] in
theorem eventualGap (hg : 1 ≤ G) (h : ∀ i, 1 ≤ (G+1)*p i) (sw : ∑ i, w i = 1) :
    1-endpoint G w p = (1-∑ i, w i*p i)/G := by
  have e (i : I) : w i*hi G (p i) = w i - (w i-w i*p i)/G := by
    rw [large hg (h i)]
    ring
  simp only [endpoint,e,sum_sub_distrib,div_eq_mul_inv,← sum_mul,sw]
  ring

omit [LinearOrder I] in
theorem path (w p : I → ℝ) : ContinuousOn (fun g => endpoint g w p) (Set.Ici 1) := by
  have c : Continuous (fun g => endpoint (max 1 g) w p) := by
    unfold endpoint
    apply continuous_finsetSum
    intro i _
    have m : Continuous (fun g : ℝ => max 1 g) := continuous_const.max continuous_id
    exact continuous_const.mul ((m.mul continuous_const).min (continuous_const.sub
      (continuous_const.div m (fun g => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))))))
  exact c.continuousOn.congr (fun g h => by simp only [max_eq_right (show 1 ≤ g from h)])


end Boundless.Curated.CS_H_CI_0078
open Boundless.Curated.CS_H_CI_0078 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0078.OpenProblem := by
  intro G hg
  have one (x : ℝ) : hi 1 x = x := by simp [hi]
  refine ⟨fun x => ⟨one x,(origin hg).1,small hg,large hg⟩,?_,?_⟩
  · intro J _ _ p w hp hw sw
    exact ⟨realize hg hp (topEnv hg),fun _ hq => extremal hw hq,path w p,
      by simp only [endpoint,one],fun h => eventualGap hg h sw⟩
  intro n hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨?_,fun _ hx => plugin h hg hx,fun T _ hr => lowerRisk h hg T hr⟩
  intro J A _ _ p z w hp sp hz hw sw
  exact many h hg p z hp sp hz w hw sw

#print axioms BR.solution

import Boundless.Problems.Curated.CS_H_CI_0108

/- CS-H-CI-0108. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0108
open Set Finset
variable {U S K : Type} [Fintype S] [Fintype K]
namespace Proof
open scoped Pointwise

theorem cell {I : Type} [Fintype I] (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (x : ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    let m := (∑ i, p i * f i) / ∑ i, p i
    (∑ i, p i * c * (m - f i)^2) ≤ ∑ i, p i * c * (x - f i)^2 := by
  intro m
  have hm : (∑ i, p i) * m = ∑ i, p i * f i := by
    by_cases e : ∑ i, p i = 0
    · have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp e
      simp [show ∀ i, p i = 0 from fun i => z _ (mem_univ i)]
    exact mul_div_cancel₀ _ e
  have eq : (∑ i, p i * c * (x - f i)^2) - (∑ i, p i * c * (m - f i)^2) =
      (∑ i, p i) * (c * (x-m)^2) + ((∑ i, p i)*m - ∑ i, p i*f i) * (2*c*(x-m)) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hm, sub_self, zero_mul, add_zero] at eq
  apply sub_nonneg.mp
  rw [eq]
  exact mul_nonneg (sum_nonneg fun i _ => hp i) (mul_nonneg hc (sq_nonneg _))

theorem postBest {L : U → S → ℝ} {w : K → ℝ} (t : U → K → ℝ)
    (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (J : Finset U) (a : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (x : S × K → ℝ) :
    (∑ i : J, a i * risk L w t (post L t J a) i.val) ≤ ∑ i : J, a i * risk L w t x i.val := by
  simp only [risk, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun (i : J) j =>
    a i * L i.val j.1 * w j.2 * (x j - t i.val j.2)^2)]
  apply sum_le_sum
  intro j _
  exact cell (fun i : J => a i * L i.val j.1) (fun i : J => t i.val j.2)
    (fun i => mul_nonneg (ha i) (hl _ _)) (x j) (w j.2) (hw _)

omit [Fintype S] [Fintype K] in
theorem postBox {L : U → S → ℝ} {t : U → K → ℝ} {B : ℝ}
    (hl : ∀ u s, 0 ≤ L u s) (hb : 0 ≤ B) (ht : ∀ u k, |t u k| ≤ B)
    (J : Finset U) (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) :
    post L t J a ∈ Icc (fun _ => -B) (fun _ => B) := by
  have aux (j : S × K) : |post L t J a j| ≤ B := by
    let p := fun i : J => a i * L i.val j.1
    have hp (i : J) : 0 ≤ p i := mul_nonneg (ha i) (hl _ _)
    change |(∑ i, p i * t i.val j.2) / ∑ i, p i| ≤ B
    rw [abs_div, abs_of_nonneg (sum_nonneg fun i _ => hp i)]
    rcases (sum_nonneg (s:=univ) fun i _ => hp i).eq_or_lt with e|e
    · rwa [← e, div_zero]
    rw [div_le_iff₀ e, mul_comm B, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (ht _ _) (hp _)
  exact ⟨fun j => (abs_le.mp (aux j)).1, fun j => (abs_le.mp (aux j)).2⟩

theorem sqMix (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
  have e : a*u^2+b*v^2-(a*u+b*v)^2 = a*b*(u-v)^2 := by
    rw [show b=1-a by linarith]
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem expand {T : Type} [Fintype T] [DecidableEq T]
    (f : (T → ℝ) →ₗ[ℝ] ℝ) (x : T → ℝ) :
    f x = ∑ t, f (Pi.single t 1) * x t := by
  have e : (∑ t, x t • (Pi.single t 1 : T → ℝ)) = x := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ t, x t • (Pi.single t 1 : T → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

variable {L : U → S → ℝ} {w : K → ℝ} {t : U → K → ℝ} {r B : ℝ}

theorem mix (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (u : U)
    (x y : S × K → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    risk L w t (a • x + b • y) u ≤ a*risk L w t x u + b*risk L w t y u := by
  unfold risk
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e : a*x j + b*y j - t u j.2 = a*(x j-t u j.2)+b*(y j-t u j.2) := by
    rw [show b=1-a by linarith]
    ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (sqMix a b (x j-t u j.2) (y j-t u j.2) ha hb h)
    (mul_nonneg (hl u j.1) (hw j.2))]

theorem cont (u : U) : Continuous (fun x => risk L w t x u) := by
  unfold risk
  fun_prop

def region (L : U → S → ℝ) (w : K → ℝ) (t : U → K → ℝ) (B : ℝ) (J : Finset U) :
    Set (J → ℝ) :=
  {b | ∃ x ∈ Icc (fun _ => -B) (fun _ => B), ∀ i : J, risk L w t x i.val ≤ b i}

theorem sep (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (hb : 0 ≤ B)
    (J : Finset U) (hn : (fun _ => r) ∉ region L w t B J) :
    ∃ z : J → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ x ∈ Icc (fun _ => -B) (fun _ => B),
      (∑ i, z i*r) < ∑ i : J, z i*risk L w t x i.val := by
  classical
  let R := fun (x : S × K → ℝ) (i : J) => risk L w t x i.val
  let D : Set (S × K → ℝ) := Icc (fun _ => -B) (fun _ => B)
  have closed : IsClosed (region L w t B J) := by
    have eq : region L w t B J = (R '' D) + Set.Ici 0 := by
      ext b
      rw [Set.mem_add]
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨_,⟨x,hx,rfl⟩,b-R x,sub_nonneg.mpr (show R x ≤ b from h),add_sub_cancel _ _⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
        exact ⟨x,hx,show R x ≤ R x+c from le_add_of_nonneg_right hc⟩
    rw [eq]
    exact isClosed_Ici.add_left_of_isCompact
      (isCompact_Icc.image (continuous_pi (f:=R) (fun i => cont i.val)))
  have cv : Convex ℝ (region L w t B J) := by
    rintro _ ⟨x,hx,ux⟩ _ ⟨y,hy,uy⟩ a b ha hh h
    exact ⟨_,convex_Icc _ _ hx hy ha hh h, fun i => (mix hl hw i.val x y a b ha hh h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ux i) ha) (mul_le_mul_of_nonneg_left (uy i) hh))⟩
  obtain ⟨f,u,hr,hsep⟩ := geometric_hahn_banach_point_closed cv closed hn
  refine ⟨fun i => f (Pi.single i 1),?_,?_⟩
  · intro i
    let e : J → ℝ := Pi.single i 1
    let y := R 0
    have h0 : (0 : S × K → ℝ) ∈ D := ⟨fun _ => neg_nonpos.mpr hb,fun _ => hb⟩
    have h := hsep y ⟨0,h0,fun _ => le_rfl⟩
    by_contra! he
    change f e < 0 at he
    let c := (u-f y)/f e
    have hc : 0 < c := div_pos_of_neg_of_neg (sub_neg.mpr h) he
    have m : y ≤ y + c • e := by
      apply le_add_of_nonneg_right
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,Pi.zero_apply]
      split <;> simp [hc.le]
    have k := hsep _ ⟨0,h0,m⟩
    rw [map_add,map_smul,smul_eq_mul,show c*f e = u-f y from div_mul_cancel₀ _ he.ne] at k
    linarith
  intro x hx
  have h := hr.trans (hsep (R x) ⟨x,hx,fun _ => le_rfl⟩)
  change f.toLinearMap (fun _ => r) < f.toLinearMap (R x) at h
  rw [expand,expand f.toLinearMap (R x)] at h
  exact h

theorem exactProfile (hl : ∀ u s, 0 ≤ L u s) (hw : ∀ k, 0 ≤ w k) (hb : 0 ≤ B)
    (ht : ∀ u k, |t u k| ≤ B) : feasible L w t r ↔ profile L w t r := by
  classical
  constructor
  · rintro ⟨x,hx⟩ J _ a ha
    exact (postBest t hl hw J a ha x).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx i.val) (ha i))
  intro h
  let D : Set (S × K → ℝ) := Icc (fun _ => -B) (fun _ => B)
  let C := fun u => D ∩ {x | risk L w t x u ≤ r}
  have cv (u : U) : Convex ℝ (C u) := by
    rintro x ⟨hx,ux⟩ y ⟨hy,uy⟩ a b ha hh eq
    refine ⟨convex_Icc _ _ hx hy ha hh eq, (mix hl hw u x y a b ha hh eq).trans ?_⟩
    have k : a*r+b*r=r := by rw [← add_mul,eq,one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ux ha) (mul_le_mul_of_nonneg_left uy hh)).trans k.le
  have cp (u : U) : IsCompact (C u) :=
    isCompact_Icc.inter_right (isClosed_le (cont u) continuous_const)
  have inter : (⋂ u, C u).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜:=ℝ) cv cp
    intro J hj
    simp only [Module.finrank_pi,Fintype.card_prod] at hj
    have hh : (fun _ => r) ∈ region L w t B J := by
      by_contra no
      obtain ⟨a,ha,lt⟩ := sep hl hw hb J no
      exact (lt _ (postBox hl hb ht J a ha)).not_ge (h J hj a ha)
    obtain ⟨x,hx,hb'⟩ := hh
    exact ⟨x,mem_iInter₂.mpr fun i hi => ⟨hx,hb' ⟨i,hi⟩⟩⟩
  obtain ⟨x,hx⟩ := inter
  exact ⟨x,fun u => (mem_iInter.mp hx u).2⟩
end Proof

namespace Model
variable {Z W Y : Type} [Fintype Z] [Fintype W] [Fintype Y] (M : Model U Z W Y)

theorem exactRates (n : ℕ) (w : Bool × W → ℝ) (hw : ∀ k, 0 ≤ w k) : M.rates n w := by
  have hp (u : U) (s : Fin n → Row Z W Y) : 0 ≤ M.sample n u s :=
    prod_nonneg fun i _ => M.nonneg u (s i)
  have hb (u : U) (j : Unit) : |M.ate u j| ≤ M.bound + M.bound := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x, M.p u x * (M.bound + M.bound) := by
        apply sum_le_sum
        intro x _
        rw [abs_mul,abs_of_nonneg (M.nonneg u x)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (M.bh u _) (M.bh u _))) (M.nonneg u x)
      _ = _ := by rw [← sum_mul,M.total,one_mul]
  have h₁ (r : ℝ) := Proof.exactProfile (r:=r) hp hw M.b0 M.bh
  have h₂ (r : ℝ) := Proof.exactProfile (r:=r) hp (fun _ => zero_le_one) (add_nonneg M.b0 M.b0) hb
  exact ⟨h₁,h₂,fun c => by simp only [comparison,test,h₁,h₂]⟩
end Model

namespace Reveal
def decode (d v : K → ℝ) (z : Report) (k : K) :=
  d k * (z.1.map sign).getD 0 + v k * (z.2.map sign).getD 0

theorem attain (w d v : K → ℝ) (a b : ℝ) (s t : Bool) :
    err w d v a b (decode d v) s t = value w d v a b := by
  have h (i : Bool) : sign i ^ 2 = 1 := by cases i <;> norm_num [sign]
  simp [err,loss,decode,value,mul_pow,h]

theorem optimal (w d v : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    optimum w d v a b (value w d v a b) := by
  refine ⟨⟨decode d v,fun s t => (attain w d v a b s t).le⟩,?_⟩
  intro x
  have f (s t : Bool) : 0 ≤ (1-a-b) * loss w d v x s t (some s,some t) :=
    mul_nonneg (by linarith) (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h (t : Bool) :
      2 * (∑ k, w k*(d k)^2) ≤
        loss w d v x false t (none,some t) + loss w d v x true t (none,some t) := by
    unfold loss
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have p := mul_nonneg (hw k) (sq_nonneg (x (none,some t) k - v k*sign t))
    simp only [show sign false = -1 from rfl,show sign true = 1 from rfl]
    linarith
  have g (s : Bool) :
      2 * (∑ k, w k*(v k)^2) ≤
        loss w d v x s false (some s,none) + loss w d v x s true (some s,none) := by
    unfold loss
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have p := mul_nonneg (hw k) (sq_nonneg (x (some s,none) k - d k*sign s))
    simp only [show sign false = -1 from rfl,show sign true = 1 from rfl]
    linarith
  by_contra! no
  unfold value err at no
  linarith only [no false false,no false true,no true false,no true true,
    f false false,f false true,f true false,f true true,
    mul_le_mul_of_nonneg_left (h true) ha,mul_le_mul_of_nonneg_left (h false) ha,
    mul_le_mul_of_nonneg_left (g true) hb,mul_le_mul_of_nonneg_left (g false) hb]

theorem pair {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (m : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    paired p m n := by
  have hq := sub_nonneg.mpr hp.2.le
  have he : p^n+(1-p)^n ≤ 1 := by
    have k := pow_le_pow_of_le_one hp.1.le hp.2.le hn
    have l := pow_le_pow_of_le_one hq (sub_le_self _ hp.1.le) hn
    simp only [pow_one] at k l
    linarith
  have ho := fun (K : Type) [Fintype K] (d v w : K → ℝ) (hw : ∀ k, 0 ≤ w k) =>
    optimal w d v hw (pow_nonneg hp.1.le n) (pow_nonneg hq n) he
  constructor
  · convert ho (Bool × Bool) (level p) slope (fun _ => 1) (by intro; norm_num) using 1
    simp [value,level,slope,sign,Fintype.sum_prod_type]
    ring
  · convert ho Unit (fun _ => 1-p) (fun _ => 2*p*m) (fun _ => 1) (by intro; norm_num) using 1
    simp [value]
    ring

theorem binaryCase {p : ℝ} (hp : 0 < p) (m : ℝ) : binary p m := by
  constructor
  · intro w
    simp only [coin,kernel,Fintype.sum_bool,show sign true = 1 from rfl,show sign false = -1 from rfl]
    ring
  intro s t
  have mom : solves p s t (h p s t) := by
    intro a z
    simp only [kernel,coin,h,level,slope,response,Fintype.sum_bool,show sign true = 1 from rfl,show sign false = -1 from rfl]
    ring
  constructor
  · intro f
    refine ⟨fun hf => ?_,fun e => e.symm ▸ mom⟩
    funext i
    obtain ⟨a,w⟩ := i
    have aa := (hf a true).trans (mom a true).symm
    have bb := (hf a false).trans (mom a false).symm
    simp [kernel,coin,sign] at aa bb
    have eq : (f (a,true)-h p s t (a,true)) + (f (a,false)-h p s t (a,false)) = 0 := by
      linarith
    have eq' : p*((f (a,true)-h p s t (a,true))-(f (a,false)-h p s t (a,false))) = 0 := by
      linarith
    have hz := (mul_eq_zero.mp eq').resolve_left hp.ne'
    cases w <;> linarith
  · simp only [coin,h,level,slope,Fintype.sum_bool,show sign true = 1 from rfl,show sign false = -1 from rfl]
    ring

open Filter Topology
theorem exactLimit {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (m : ℝ) :
    Tendsto (ratio p m) atTop (𝓝 (limit p m)) := by
  have h := hp.1
  have g := sub_pos.mpr hp.2
  rcases lt_trichotomy p (1/2) with l|l|l
  · rw [limit,ite_eq_left l]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h.le g.le)
      ((div_lt_one g).mpr (by linarith : p < 1-p))
    have hu := ht.const_mul ((1-p)^2)
    have hv := (hu.add_const (4*p^2*m^2)).div (hu.add_const 4) (by norm_num)
    have eq : ratio p m = fun n : ℕ =>
        ((1-p)^2*(p/(1-p))^n+4*p^2*m^2)/((1-p)^2*(p/(1-p))^n+4) := by
      funext n
      unfold ratio
      rw [div_pow, ← mul_div_assoc, div_add' _ _ _ (pow_ne_zero n g.ne'),
        div_add' _ _ _ (pow_ne_zero n g.ne'), div_div_div_cancel_right₀ (pow_ne_zero n g.ne')]
    rw [eq]
    convert hv using 2
    ring
  · have eq : ratio p m = fun _ => ((1-p)^2+4*p^2*m^2)/((1-p)^2+4) := by
      funext n
      unfold ratio
      rw [show 1-p=p by linarith, ← add_mul, ← add_mul, mul_div_mul_right _ _ (pow_ne_zero n h.ne')]
    rw [eq,limit,ite_eq_right (by linarith),ite_eq_right (by linarith)]
    exact tendsto_const_nhds
  · rw [limit,ite_eq_right (by linarith),ite_eq_left l]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg g.le h.le)
      ((div_lt_one h).mpr (by linarith : 1-p < p))
    have hv := ((ht.const_mul (4*p^2*m^2)).const_add ((1-p)^2)).div
      ((ht.const_mul 4).const_add ((1-p)^2)) (by simp [g.ne'])
    have eq : ratio p m = fun n : ℕ =>
        ((1-p)^2+4*p^2*m^2*((1-p)/p)^n)/((1-p)^2+4*((1-p)/p)^n) := by
      funext n
      unfold ratio
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, add_div' _ _ _ (pow_ne_zero n h.ne'),
        add_div' _ _ _ (pow_ne_zero n h.ne'), div_div_div_cancel_right₀ (pow_ne_zero n h.ne')]
    rw [eq]
    simp [g.ne'] at hv
    exact hv
end Reveal

end Boundless.Curated.CS_H_CI_0108

open Boundless.Curated.CS_H_CI_0108 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0108.OpenProblem := by
  exact ⟨fun _ _ _ _ _ _ _ M n w hw => M.exactRates n w fun k => (hw k).le,
    fun _ m hp _ => ⟨Reveal.binaryCase hp.1 m,fun _ hn => Reveal.pair hp m hn,Reveal.exactLimit hp m⟩⟩

#print axioms BR.solution

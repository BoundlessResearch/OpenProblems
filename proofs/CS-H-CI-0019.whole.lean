import Boundless.Problems.Curated.CS_H_CI_0019
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Boundless.Curated.CS_H_CI_0019 Boundless.Curated.CS_H_CI_0019.StreamDR Real
namespace Cert353
noncomputable section
theorem drift (p q u v b c : ℝ) :
    p*score q u v 1 b (b-c)+(1-p)*score q u v 0 c (b-c) =
    (p-q)*((1-q)*(b-u)+q*(c-v)) := by unfold score blend; ring
theorem robust (p q u v b c : ℝ) (h : p=q ∨ (u=b ∧ v=c)) :
    p*score q u v 1 b (b-c)+(1-p)*score q u v 0 c (b-c) = 0 := by
  rw [drift]
  rcases h with h|⟨h,k⟩
  · rw [h];ring
  · rw [h,k];ring
lemma prodBound (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a*b ∧ a*b ≤ 1 := by
  rcases le_total 0 a with h|h <;> constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]
theorem factor (q u v a y t s : ℝ) (hq : unit q) (hu : unit u) (hv : unit v)
    (ha : unit a) (hy : unit y) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ 2*s ∧ 2*s ≤ 1) :
    0 ≤ 1+s*score q u v a y t := by
  unfold unit at *
  have B : 0 ≤ blend q u v ∧ blend q u v ≤ 1 := by
    unfold blend
    constructor <;> nlinarith [hq.1,hq.2,hu.1,hu.2,hv.1,hv.2]
  have r := prodBound (a-q) (y-blend q u v) (by constructor <;> linarith [ha.1,ha.2,hq.1,hq.2])
    (by constructor <;> linarith [hy.1,hy.2,B.1,B.2])
  have w := prodBound (q*(1-q)) t (by constructor <;> nlinarith [hq.1,hq.2]) ht
  have z := prodBound (2*s) (score q u v a y t/2) hs (by unfold score;constructor <;> linarith [r.1,r.2,w.1,w.2])
  linarith [z.1]
variable {S B : Type} [Fintype B]
structure Game (S B : Type) [Fintype B] where
  next : S → B → S
  p : S → B → ℝ
  z : S → B → ℝ
  stake : S → ℝ
  nonneg : ∀ x i, 0 ≤ p x i
  total : ∀ x, ∑ i, p x i = 1
  fair : ∀ x, ∑ i, p x i * z x i = 0
  solvent : ∀ x i, 0 ≤ 1 + stake x * z x i
variable {S B C : Type} [Fintype B] [Fintype C]
lemma conditional (A : Adaptive S B) (x : S) (t : ℝ) :
    ∑ i, A.prob x i * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t =
    A.q x*(1-A.q x)*(A.b x-A.c x-t) := by
    let m := blend (A.q x) (A.u x) (A.v x)
    have e (i : B) : A.prob x i * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t =
        A.prob x i*(A.a x i*A.y x i) - A.prob x i*A.a x i*m -
        A.prob x i*A.y x i*A.q x + A.prob x i*(A.q x*m-A.q x*(1-A.q x)*t) := by
      unfold score m; ring
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,A.first,A.treatment,A.second,A.norm]
    have h := robust _ _ _ _ _ _ (A.either x)
    unfold score at h
    unfold m
    linarith
def marginal (P : Population S B C) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, mean P x = t) : Game S (C × B) where
  next := fun x i => (P.arm i.1).next x i.2
  p := fun x i => P.mass x i.1 * (P.arm i.1).prob x i.2
  z := fun x i => let A := P.arm i.1
                  A.s x * score (A.q x) (A.u x) (A.v x) (A.a x i.2) (A.y x i.2) t
  stake := fun _ => 1
  nonneg := fun x i => mul_nonneg (P.nn _ _) ((P.arm i.1).nn x i.2)
  total := by
    intro x
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Adaptive.norm,mul_one,P.norm]
  solvent := by
    intro x i
    let A := P.arm i.1
    rw [one_mul]
    exact factor _ _ _ _ _ _ _ (A.propensity x) (A.treated x) (A.control x)
      (A.act x i.2) (A.outcome x i.2) ht (A.bet x)
  fair := by
    intro x
    rw [Fintype.sum_prod_type]
    have aux (j : C) : let A := P.arm j
                       ∑ i, P.mass x j * A.prob x i *
                         (A.s x * score (A.q x) (A.u x) (A.v x) (A.a x i) (A.y x i) t) =
                       P.rate x * (P.mass x j*(A.b x-A.c x)-P.mass x j*t) := by
      let A := P.arm j
      dsimp only
      simp_rw [mul_mul_mul_comm (P.mass x j) _ ((P.arm j).s x),← Finset.mul_sum,conditional]
      have h : A.s x * (A.q x*(1-A.q x)) = P.rate x := P.equalized x j
      rw [← h]
      ring
    simp_rw [aux,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,P.norm]
    unfold mean at target
    rw [target x];ring
lemma logStep (z : ℝ) (h : -(1/2:ℝ) ≤ z) : z-2*z^2 ≤ log (1+z) := by
  have p : 0 < 1+z := by linarith
  have t := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at t
  have b : (1+z)⁻¹ ≤ 1-z+2*z^2 := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith)]
  linarith
lemma cutoff : log 40 ≤ 4 := by
  have h : log 40 ≤ log (((9:ℝ)/8)^32) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
variable {I : Type} [Fintype I]
lemma oneSide (z v : I → ℝ) (l : ∀ i, -(1/2:ℝ) ≤ z i)
    (b : ∀ i, (z i)^2 ≤ v i) (h : ∏ i, (1+z i) < 40) :
    ∑ i, z i ≤ 4+2*∑ i, v i := by
  have p (i : I) (_ : i ∈ Finset.univ) : 0 < 1+z i := by linarith [l i]
  have t := log_lt_log (Finset.prod_pos p) h
  rw [log_prod (fun i hi => (p i hi).ne')] at t
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => logStep _ (l i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at u
  linarith [cutoff,Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)]
theorem invert (a r v : I → ℝ) (t : ℝ) (p : 0 < ∑ i, r i)
    (l : ∀ i, -(1/2:ℝ) ≤ a i-r i*t) (u : ∀ i, a i-r i*t ≤ 1/2)
    (b : ∀ i, (a i-r i*t)^2 ≤ v i)
    (hp : ∏ i, (1+(a i-r i*t)) < 40) (hm : ∏ i, (1+ -(a i-r i*t)) < 40) :
    ((∑ i, a i)-(4+2*∑ i, v i))/(∑ i, r i) ≤ t ∧
    t ≤ ((∑ i, a i)+(4+2*∑ i, v i))/(∑ i, r i) := by
  have x := oneSide _ _ l b hp
  have y := oneSide (fun i => -(a i-r i*t)) v (fun i => by linarith [u i])
    (fun i => by rw [neg_sq];exact b i) hm
  rw [Finset.sum_neg_distrib] at y
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at x y
  rw [div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> linarith
variable {S B : Type} [Fintype B]
def eitherHit (G : Game S B) : ℕ → S → ℝ → ℝ → ℝ
  | 0, _, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else 0
  | n+1, x, w, v => if 40 ≤ w ∨ 40 ≤ v then 1 else
      ∑ i, G.p x i * eitherHit G n (G.next x i)
        (w*(1+G.stake x*G.z x i)) (v*(1-G.stake x*G.z x i))
lemma paired (G : Game S B) (safe : ∀ x i, 0 ≤ 1-G.stake x*G.z x i)
    (n : ℕ) (x : S) (w v : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    40*eitherHit G n x w v ≤ w+v := by
  induction n generalizing x w v with
  | zero =>
    rw [eitherHit]
    split
    · rename_i h;rcases h with h|h <;> linarith
    · linarith
  | succ n ih =>
    rw [eitherHit]
    split
    · rename_i h;rcases h with h|h <;> linarith
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, G.p x i * (w*(1+G.stake x*G.z x i)+v*(1-G.stake x*G.z x i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ _ _ (mul_nonneg hw (G.solvent x i))
          (mul_nonneg hv (safe x i))) (G.nonneg x i)
      _ = w+v := by
        have e (i : B) : G.p x i * (w*(1+G.stake x*G.z x i)+v*(1-G.stake x*G.z x i)) =
            G.p x i*(w+v)+G.p x i*G.z x i*((w-v)*G.stake x) := by ring
        simp_rw [e,Finset.sum_add_distrib,← Finset.sum_mul,G.total,G.fair]
        ring
variable {C : Type} [Fintype C]
theorem twoSided (P : Population S B C) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1)
    (target : ∀ x, mean P x = t) (x : S) (n : ℕ) :
    eitherHit (marginal P t ht target) n x 1 1 ≤ 1/20 := by
  have h : ∀ y i, 0 ≤ 1-(marginal P t ht target).stake y*(marginal P t ht target).z y i := by
    intro y i
    let A := P.arm i.1
    have b := A.bet y
    have d := factor _ _ _ _ _ _ (-A.s y) (A.propensity y) (A.treated y) (A.control y)
      (A.act y i.2) (A.outcome y i.2) ht (by constructor <;> linarith [b.1,b.2])
    simp only [neg_mul,← sub_eq_add_neg] at d
    simpa only [marginal,one_mul] using d
  linarith [paired _ h n x 1 1 (by norm_num) (by norm_num)]
lemma charge (H h D : ℝ) (p : 0 ≤ H) (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) :
    4*h^2/D^2 ≤ 8*(log (1+(H+h^2))-log (1+H)) := by
  have u : 0 < 1+H := by positivity
  have v : 0 < 1+(H+h^2) := by positivity
  have t := log_le_sub_one_of_pos (div_pos u v)
  rw [log_div u.ne' v.ne'] at t
  have k : 4*h^2/D^2 ≤ 8*(h^2/(1+(H+h^2))) := by
    have pos : 0 < D := by linarith
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) v]
    nlinarith [mul_le_mul_of_nonneg_left (show 1+(H+h^2) ≤ 2*D^2 by nlinarith) (sq_nonneg h)]
  have e : (1+H)/(1+(H+h^2)) + h^2/(1+(H+h^2)) = 1 := by
    rw [← add_div,add_assoc,div_self v.ne']
  linarith
theorem accounting {H R V : ℝ} (run : Run H R V) :
    0 ≤ H ∧ 0 ≤ R ∧ H ≤ R*(2*√(1+H)) ∧ V ≤ 8*log (1+H) := by
  induction run with
  | start => simp
  | @step H R V prev h D a one fits small cost ih =>
    obtain ⟨p,q,b,c⟩ := ih
    have pos : 0 < D := by linarith
    refine ⟨by positivity,by positivity,?_,by linarith [charge H h D p one fits]⟩
    rw [add_mul]
    apply add_le_add
    · exact b.trans (mul_le_mul_of_nonneg_left (by
        have := Real.sqrt_le_sqrt (show 1+H ≤ 1+(H+h^2) by nlinarith)
        linarith) q)
    · exact (div_mul_cancel₀ (h^2) pos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left small (by positivity))
theorem shrink {H R V : ℝ} (run : Run H R V) (large : 1 ≤ H)
    (eps : ℝ) (pe : 0 < eps) (info : (272/eps)^4 ≤ 1+H) :
    0 < R ∧ (4+2*V)/R ≤ eps := by
  obtain ⟨p,q,b,c⟩ := accounting run
  let z := √(1+H)
  let u := √z
  have zp : 0 < z := by unfold z;positivity
  have up : 0 < u := by unfold u;positivity
  have z2 : z^2 = 1+H := Real.sq_sqrt (by positivity)
  have u2 : u^2 = z := Real.sq_sqrt zp.le
  have u4 : u^4 = 1+H := by rw [show (4:ℕ)=2*2 by decide,pow_mul,u2,z2]
  have u1 : 1 ≤ u := by
    have z1 : 1 ≤ z := by nlinarith
    nlinarith
  have e : 272/eps ≤ u := by
    by_contra! h
    have l := pow_lt_pow_left₀ h up.le (by decide : (4:ℕ) ≠ 0)
    linarith
  have r : z ≤ 4*R := by
    change H ≤ R*(2*z) at b
    apply le_of_mul_le_mul_right _ zp
    nlinarith
  have pr : 0 < R := by linarith
  have l := log_le_sub_one_of_pos up
  rw [← u4,log_pow] at c
  norm_num at c
  refine ⟨pr, (div_le_iff₀ pr).mpr ?_⟩
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp e) up.le
  have w := mul_le_mul_of_nonneg_left (show u^2 ≤ 4*R by linarith) pe.le
  linarith
lemma fromPolicy {H R V : ℝ} (run : Run H R V) (h D q u v a y : ℝ)
    (ph : 0 < h) (low : h ≤ q*(1-q)) (hq : unit q) (hu : unit u)
    (hv : unit v) (ha : unit a) (hy : unit y)
    (one : 1 ≤ D) (fits : H+h^2 ≤ D^2) (least : D = 1 ∨ (D/2)^2 < H+h^2) :
    let r := h^2/D
    let s := r/(q*(1-q))
    let z := s*((a-q)*(y-blend q u v))
    0 < s ∧ s ≤ 1/4 ∧ s*(q*(1-q)) = r ∧ |z|+r ≤ 1/2 ∧
      Run (H+h^2) (R+r) (V+(|z|+r)^2) := by
  have H0 := (accounting run).1
  have dd : 0 < D := by linarith
  have pq := ph.trans_le low
  have h4 : h ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  have sm : D ≤ 2*√(1+(H+h^2)) := by
    have t := Real.sq_sqrt (by positivity : 0 ≤ 1+(H+h^2))
    have n := Real.sqrt_nonneg (1+(H+h^2))
    rcases least with l|l <;> nlinarith
  let r := h^2/D
  let s := r/(q*(1-q))
  have ps : 0 < s := div_pos (by unfold r;positivity) pq
  have bs : s ≤ h/D := by
    apply (div_le_iff₀ pq).mpr
    unfold r
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) dd.le
  have br : r ≤ h/D := div_le_div_of_nonneg_right (by nlinarith) dd.le
  have small : h/D ≤ 1/4 := (div_le_iff₀ dd).mpr (by linarith)
  unfold unit at *
  have B : 0 ≤ blend q u v ∧ blend q u v ≤ 1 := by
    unfold blend
    constructor <;> nlinarith [hq.1,hq.2,hu.1,hu.2,hv.1,hv.2]
  have w := prodBound (a-q) (y-blend q u v) (by constructor <;> linarith [ha.1,ha.2,hq.1,hq.2])
    (by constructor <;> linarith [hy.1,hy.2,B.1,B.2])
  have z : |s*((a-q)*(y-blend q u v))| ≤ s := by
    rw [abs_mul,abs_of_pos ps]
    exact mul_le_of_le_one_right ps.le (abs_le.mpr w)
  refine ⟨ps,bs.trans small,div_mul_cancel₀ _ pq.ne',?_,Run.step run h D _ one fits sm ?_⟩
  · change |s*((a-q)*(y-blend q u v))|+r ≤ 1/2
    linarith
  · rw [show 4*h^2/D^2 = (2*(h/D))^2 by rw [mul_pow,div_pow];ring]
    apply pow_le_pow_left₀ (by positivity)
    change |s*((a-q)*(y-blend q u v))|+r ≤ 2*(h/D)
    linarith

end
end Cert353
open Cert353
theorem BR.solution : Boundless.Curated.CS_H_CI_0019.OpenProblem := by
  refine ⟨?_, @invert, @fromPolicy, @shrink⟩
  intro S B C _ _ P t ht target x
  let G := marginal P t ht target
  refine ⟨G.fair x, ?_, ?_⟩
  · intro i
    let A := P.arm i.1
    have b := A.bet x
    have d := factor _ _ _ _ _ _ (-A.s x) (A.propensity x) (A.treated x) (A.control x)
      (A.act x i.2) (A.outcome x i.2) ht (by constructor <;> linarith [b.1,b.2])
    have e := G.solvent x i
    simp only [G,marginal,one_mul] at e
    unfold inc
    dsimp only
    unfold A at d
    constructor <;> linarith
  · intro n
    have eq (y : S) (w v : ℝ) : cross P t n y w v = eitherHit G n y w v := by
      induction n generalizing y w v with
      | zero => rw [cross,eitherHit]
      | succ n ih =>
        rw [cross,eitherHit]
        simp only [ih,G,marginal,one_mul,inc]
    rw [eq]
    exact twoSided P t ht target x n
#print axioms BR.solution

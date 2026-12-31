import Boundless.Problems.Curated.CS_H_CI_0007
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0007
namespace Clip
noncomputable section
def cap (t p : ℝ) := min p t / t
end
end Clip
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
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
def iid (n : ℕ) (p : ℝ) (x : Fin n → Bool) := ∏ i, coin p (x i)
lemma prob (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∀ x, 0 ≤ iid n p x) ∧ (∑ x, iid n p x = 1) := by
  constructor
  · intro x
    unfold iid
    apply Finset.prod_nonneg
    intro i _
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hu
  · have h : ∑ b, coin p b = 1 := by simp [coin]
    simpa only [iid,h,Finset.prod_const_one] using
      (Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ => coin p)).symm
lemma tensor (n : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hq : 0 ≤ q) (hv : q ≤ 1) :
    affinity (iid n p) (iid n q) = (√p*√q+√(1-p)*√(1-q))^n := by
  have aux (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1) (x : Fin n → Bool) :
      √(iid n z x) = ∏ i, √(coin z (x i)) := by
    unfold iid
    rw [Real.sqrt_prod]
    intro i _
    unfold coin
    split <;> linarith
  unfold affinity
  simp only [aux p hp hu,aux q hq hv,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun _ b => √(coin p b)*√(coin q b))]
  simp [coin]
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
theorem lower (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (D : ℝ) (g : (Fin n → Bool) → ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, D^2 * rate n t / 128 ≤ err (iid n p) g (D*cap t p) := by
  let r := √(rate n t)
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have rr : r^2 = rate n t := sq_sqrt (le_min zero_le_one (by positivity))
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
  have a : 3/4 ≤ affinity (iid n p) (iid n q) := by
    let c := t*r^2/8
    have cp : 0 ≤ c := by unfold c;positivity
    have e : (p-q)^2 = c*p := by unfold q c p;ring
    have f := cell p q c pp ql e.le
    have k : p ≤ 1-p := by unfold p;linarith
    have j := cell (1-p) (1-q) c (pp.trans_le k) (sub_nonneg.mpr qu)
      (by rw [show (1-p-(1-q))^2 = (p-q)^2 by ring,e];exact mul_le_mul_of_nonneg_left k cp)
    rw [tensor n p q pp.le pu ql qu]
    let z := √p*√q+√(1-p)*√(1-q)
    have h : -c ≤ z-1 := by unfold z;linarith
    have h0 : 0 ≤ z := by unfold z;positivity
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ z-1 by linarith) n
    rw [show 1+(z-1) = z by ring] at b
    apply le_trans _ b
    have m := mul_le_mul_of_nonneg_left h nn.le
    unfold c at m
    linarith
  obtain ⟨pa,pb⟩ := prob n p pp.le pu
  obtain ⟨qa,qb⟩ := prob n q ql qu
  have l := two _ _ g (D*cap t p) (D*cap t q) pa qa pb qb a
  have gap : D*cap t q-D*cap t p = -D*r/4 := by
    rw [cap,cap,min_eq_left pt,min_eq_left (qp.trans pt)]
    unfold q
    field_simp
    ring
  rw [gap,show (-D*r/4)^2/8 = D^2*rate n t/128 by rw [← rr];ring] at l
  rcases le_max_iff.mp l with h|h
  · exact ⟨p,⟨pp.le,pu⟩,h⟩
  · exact ⟨q,⟨ql,qu⟩,h⟩
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Marginal
noncomputable section
variable {n : ℕ}
abbrev Signs (n : ℕ) := Fin n → Bool
def sign (b : Bool) : ℝ := if b then 1 else -1
def flip (i : Fin n) : Signs n ≃ Signs n where
  toFun e j := if j=i then !(e j) else e j
  invFun e j := if j=i then !(e j) else e j
  left_inv e := by funext j;by_cases h : j=i <;> simp [h]
  right_inv e := by funext j;by_cases h : j=i <;> simp [h]
theorem walk (x : Fin n → ℝ) (s : Finset (Fin n)) :
    ∃ M : Signs n → ℝ,
      (∀ e, 0 ≤ M e) ∧
      (∀ e f, (∀ j ∈ s, e j = f j) → M e = M f) ∧
      (∀ e t, ∑ j ∈ s, sign (e j)*cut (x j) t ≤ M e) ∧
      ∑ e, (M e)^2 ≤ (Fintype.card (Signs n):ℝ)*s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,lo⟩ := Finset.exists_min_image s x ne
      obtain ⟨M,nn,dep,dom,mom⟩ := ih _ (Finset.erase_ssubset hi)
      let N := fun e : Signs n => max 0 (sign (e i)+M e)
      refine ⟨N,fun _ => le_max_left _ _,?_,?_,?_⟩
      · intro e f h
        unfold N
        rw [h i hi,dep e f (fun j hj => h j (Finset.mem_of_mem_erase hj))]
      · intro e t
        by_cases a : x i ≤ t
        · rw [← Finset.sum_erase_add _ _ hi,cut,ite_eq_left a,mul_one]
          exact (add_comm _ _).le.trans ((add_le_add_right (dom e t) _).trans (le_max_right _ _))
        · have z (j : Fin n) (hj : j ∈ s) : sign (e j)*cut (x j) t = 0 := by
            simp [cut,not_le.mpr ((lt_of_not_ge a).trans_le (lo j hj))]
          rw [Finset.sum_eq_zero z]
          exact le_max_left _ _
      · have pair (e : Signs n) : (N e)^2 + (N (flip i e))^2 ≤ 2+2*(M e)^2 := by
          have same := dep e (flip i e) (by
            intro j hj
            simp [flip,(Finset.mem_erase.mp hj).1])
          have opp : sign (flip i e i) = -sign (e i) := by
            cases h : e i <;> simp [flip,sign,h]
          have sq (a : ℝ) : (max 0 a)^2 ≤ a^2 := by rw [max_def];split <;> nlinarith
          unfold N
          rw [← same,opp]
          have one : (sign (e i))^2 = 1 := by unfold sign;split <;> norm_num
          nlinarith [sq (sign (e i)+M e),sq (-sign (e i)+M e)]
        have b := Finset.sum_le_sum (s:=Finset.univ) fun e _ => pair e
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          (flip i).sum_comp (fun e => (N e)^2)] at b
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
        have card : ((s.erase i).card:ℝ)+1 = s.card := by exact_mod_cast Finset.card_erase_add_one hi
        nlinarith [congrArg (fun a : ℝ => (Fintype.card (Signs n):ℝ)*a) card]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0,by simp⟩
end
end Marginal
namespace Marginal
noncomputable section
open Clip
variable {n : ℕ} {Ω : Type}
def negSigns (n : ℕ) : Signs n ≃ Signs n where
  toFun e j := !(e j)
  invFun e j := !(e j)
  left_inv e := by funext j;simp
  right_inv e := by funext j;simp
def partialSum (x : Fin n → ℝ) (e : Signs n) (t : ℝ) :=
  ∑ j, sign (e j)*cut (x j) t
lemma maximal (x : Fin n → ℝ) (T : Signs n → ℝ) :
    ∑ e, (partialSum x e (T e))^2 ≤ 2*(Fintype.card (Signs n):ℝ)*n := by
  obtain ⟨M,nn,_,h,m⟩ := walk x Finset.univ
  have k (e : Signs n) : (partialSum x e (T e))^2 ≤ (M e)^2 + (M (negSigns n e))^2 := by
    have opp : partialSum x (negSigns n e) (T e) = -partialSum x e (T e) := by
      unfold partialSum
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases a : e j <;> simp [negSigns,sign,a]
    have a : partialSum x e (T e) ≤ M e := h _ _
    have b : partialSum x (negSigns n e) (T e) ≤ M (negSigns n e) := h _ _
    rw [opp] at b
    rcases le_total 0 (partialSum x e (T e)) with l|l
    · nlinarith [pow_le_pow_left₀ l a 2,sq_nonneg (M (negSigns n e))]
    · nlinarith [pow_le_pow_left₀ (neg_nonneg.mpr l) b 2,sq_nonneg (M e)]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun e _ => k e).trans
  rw [Finset.sum_add_distrib,(negSigns n).sum_comp (fun e => (M e)^2)]
  simp only [Finset.card_univ,Fintype.card_fin] at m
  linarith
def exchange (e : Signs n) : Pair n Ω ≃ Pair n Ω :=
  let f := fun z : Pair n Ω => ((fun i => if e i then z.1 i else z.2 i),
    (fun i => if e i then z.2 i else z.1 i))
  have inv : Function.Involutive f := by
    intro z
    apply Prod.ext <;> funext i <;> cases h : e i <;> simp [f,h]
  ⟨f,f,inv,inv⟩
def diff (y : Ω → ℝ) (z : Pair n Ω) (t : ℝ) :=
  (∑ j, cut (y (z.1 j)) t) - ∑ j, cut (y (z.2 j)) t
lemma swaps (y : Ω → ℝ) (z : Pair n Ω) (T : Pair n Ω → ℝ) :
    ∑ e : Signs n, (diff y (exchange e z) (T (exchange e z)))^2 ≤
    8*(Fintype.card (Signs n):ℝ)*n := by
  let t := fun e => T (exchange e z)
  have k (e : Signs n) : diff y (exchange e z) (t e) =
      partialSum (y ∘ z.1) e (t e) - partialSum (y ∘ z.2) e (t e) := by
    unfold diff partialSum
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases h : e j <;> simp [sign,exchange,h];ring
  have b (e : Signs n) : (diff y (exchange e z) (t e))^2 ≤
      2*(partialSum (y ∘ z.1) e (t e))^2+2*(partialSum (y ∘ z.2) e (t e))^2 := by
    rw [k];nlinarith [sq_nonneg (partialSum (y ∘ z.1) e (t e)+partialSum (y ∘ z.2) e (t e))]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun e _ => b e).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith [maximal (y ∘ z.1) t,maximal (y ∘ z.2) t]
end
end Marginal
namespace Marginal
noncomputable section
open Clip
variable {n : ℕ} {Ω : Type} [Fintype Ω]
def pairLaw (p : Ω → ℝ) (z : Pair n Ω) := draws n p z.1 * draws n p z.2
lemma norm (p : Ω → ℝ) (one : ∑ i, p i = 1) (n : ℕ) : ∑ x, draws n p x = 1 := by
  simpa only [draws,one,Finset.prod_const_one] using
    (Fintype.prod_sum (κ:=fun _ : Fin n => Ω) (fun _ => p)).symm
theorem ghost (y p : Ω → ℝ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (T : Pair n Ω → ℝ) : ∑ z, pairLaw p z * (diff y z (T z))^2 ≤ 8*n := by
  let F := fun z => (diff y z (T z))^2
  have total : ∑ z : Pair n Ω, pairLaw p z = 1 := by
    simp only [Fintype.sum_prod_type,pairLaw,← Finset.mul_sum,norm p one,mul_one]
  have keep (e : Signs n) (z : Pair n Ω) : pairLaw p (exchange e z) = pairLaw p z := by
    unfold pairLaw draws
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases h : e i <;> simp [exchange,h,mul_comm]
  have eq (e : Signs n) : ∑ z, pairLaw p z * F (exchange e z) =
      ∑ z, pairLaw p z * F z := by
    simpa only [keep] using (exchange e).sum_comp (fun z : Pair n Ω => pairLaw p z * F z)
  have bound (z : Pair n Ω) : pairLaw p z * (∑ e : Signs n, F (exchange e z)) ≤
      pairLaw p z * (8*(Fintype.card (Signs n):ℝ)*n) := by
    have pos (x : Fin n → Ω) : 0 ≤ draws n p x := Finset.prod_nonneg fun _ _ => nn _
    exact mul_le_mul_of_nonneg_left (swaps y z T) (mul_nonneg (pos _) (pos _))
  have h := Finset.sum_le_sum (s:=Finset.univ) fun z _ => bound z
  rw [← Finset.sum_mul,total,one_mul] at h
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Signs n):ℝ) by exact_mod_cast Fintype.card_pos)
  exact h.trans_eq (by ring)
end
end Marginal
namespace Marginal
open Clip
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω]
lemma first (p f : Ω → ℝ) (one : ∑ i, p i = 1) (i : Fin n) :
    ∑ x, draws n p x * f (x i) = ∑ o, p o * f o := by
  let g := fun j (o : Ω) => p o * (if j = i then f o else 1)
  have eq (x : Fin n → Ω) : ∏ j, g j (x j) = draws n p x * f (x i) := by
    simp only [g,Finset.prod_mul_distrib,draws];simp
  simp_rw [← eq]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Ω) g,Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj;simp [g,hj,one]
  · simp
theorem uniform (y p : Ω → ℝ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (T : (Fin n → Ω) → ℝ) :
    ∑ x, draws n p x * (count y x (T x)-n*cdf y p (T x))^2 ≤ 8*n := by
  have h := ghost y p nn one (fun z => T z.1)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro x _
  let t := T x
  let m := n*cdf y p t
  have avg : ∑ z, draws n p z * count y z t = m := by
    unfold count
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e (i : Fin n) := first p (fun o => cut (y o) t) one i
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have k (z : Fin n → Ω) : draws n p z * (count y x t-m)^2 +
      (draws n p z * count y z t - draws n p z * m) * (2*(m-count y x t)) ≤
      draws n p z * (count y x t-count y z t)^2 := by
    have pos : 0 ≤ draws n p z := Finset.prod_nonneg fun _ _ => nn _
    nlinarith [mul_nonneg pos (sq_nonneg (count y z t-m))]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun z _ => k z
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,
    ← Finset.sum_mul,norm p one,avg,one_mul,one_mul,sub_self,zero_mul,add_zero] at b
  apply (mul_le_mul_of_nonneg_left b (show 0 ≤ draws n p x from Finset.prod_nonneg fun _ _ => nn _)).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc]
  rfl
end
end Marginal
namespace Marginal
open Clip
noncomputable section
variable {n : ℕ} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
theorem upper (hn : 0 < n) (y p : Ω → ℝ) (w q : Λ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (T : (Fin n → Ω) × (Fin n → Λ) → ℝ) :
    ∑ z, law p q z * (estimate y w z (T z)-dte y p w q (T z))^2 ≤ 32/n := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let A := fun (x : Fin n → Ω) (v : Fin n → Λ) => count y x (T (x,v))-n*cdf y p (T (x,v))
  let B := fun (x : Fin n → Ω) (v : Fin n → Λ) => count w v (T (x,v))-n*cdf w q (T (x,v))
  have a : ∑ x, ∑ v, law p q (x,v)*(A x v)^2 ≤ 8*n := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ v, draws n q v * (8*n) := by
        apply Finset.sum_le_sum
        intro v _
        have h := mul_le_mul_of_nonneg_left (uniform y p hp sp (fun x => T (x,v)))
          (show 0 ≤ draws n q v from Finset.prod_nonneg fun _ _ => hq _)
        simp only [Finset.mul_sum,← mul_assoc] at h
        simpa only [law,A,mul_comm,mul_left_comm,mul_assoc] using h
      _ = _ := by rw [← Finset.sum_mul,norm q sq,one_mul]
  have b : ∑ x, ∑ v, law p q (x,v)*(B x v)^2 ≤ 8*n := by
    calc
      _ ≤ ∑ x, draws n p x * (8*n) := by
        apply Finset.sum_le_sum
        intro x _
        have h := mul_le_mul_of_nonneg_left (uniform w q hq sq (fun v => T (x,v)))
          (show 0 ≤ draws n p x from Finset.prod_nonneg fun _ _ => hp _)
        simp only [Finset.mul_sum,← mul_assoc] at h
        simpa only [law,B,← mul_assoc] using h
      _ = _ := by rw [← Finset.sum_mul,norm p sp,one_mul]
  rw [Fintype.sum_prod_type]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^2 by positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x, ∑ v, (2*(law p q (x,v)*(A x v)^2)+2*(law p q (x,v)*(B x v)^2)) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v _
      have k : (estimate y w (x,v) (T (x,v))-dte y p w q (T (x,v)))*n = A x v-B x v := by
        unfold estimate dte A B
        rw [sub_mul,div_mul_cancel₀ _ np.ne'];ring
      rw [mul_assoc,← mul_pow,k]
      have h : 0 ≤ law p q (x,v) := mul_nonneg (Finset.prod_nonneg fun _ _ => hp _)
        (Finset.prod_nonneg fun _ _ => hq _)
      nlinarith [mul_nonneg h (sq_nonneg (A x v+B x v))]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [show (32:ℝ)/n*n^2 = 32*n by field_simp]
      linarith
end
end Marginal
namespace Marginal
open Clip Real
noncomputable section
lemma collapse (p : ℝ) (n : ℕ) (g : Sample n → ℝ) (t : ℝ) :
    err (law (coin p) ctrl) g t = err (iid n p) (fun x => g (x,fun _ => ())) t := by
  unfold err
  rw [Fintype.sum_prod_type]
  simp [law,draws,ctrl,iid]
theorem lower (n : ℕ) (hn : 0 < n) (g : Sample n → ℝ → ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, 1/(128*n:ℝ) ≤
    err (law (coin p) ctrl) (fun z => g z 0) (dte binary (coin p) fixed ctrl 0) := by
  obtain ⟨p,hp,k⟩ := Clip.lower n hn 1 (by norm_num) le_rfl 1 (fun x => g (x,fun _ => ()) 0)
  have a : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by rw [one_mul];exact_mod_cast hn)
  have eq : dte binary (coin p) fixed ctrl 0 = p := by
    norm_num [dte,cdf,binary,fixed,ctrl,coin,cut]
  refine ⟨p,hp,?_⟩
  rw [collapse,eq]
  simp only [cap,min_eq_left hp.2,div_one,one_mul,one_pow,rate,mul_one,min_eq_right a] at k
  rw [show (1:ℝ)/(128*n) = 1/n/128 by ring]
  exact k
lemma binQ (a p : ℝ) (ha : 0 < a) (hu : a ≤ 1) :
    quantile binary (coin p) a (if a ≤ p then 0 else 1) := by
  have eq (s : ℝ) : cdf binary (coin p) s =
      p * (if 0 ≤ s then 1 else 0)+(1-p)*(if 1 ≤ s then 1 else 0) := by
    simp [cdf,binary,coin,cut]
  unfold quantile
  simp_rw [eq]
  split
  · rename_i h
    refine ⟨by simpa only [ite_eq_left (le_refl (0:ℝ)),ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0),mul_one,mul_zero,add_zero] using h,?_⟩
    intro s hs
    simp [not_le.mpr hs,show ¬1 ≤ s by linarith,ha]
  · rename_i h
    refine ⟨by simp;linarith,?_⟩
    intro s hs
    rw [ite_eq_right (not_le.mpr hs)]
    split <;> simp <;> linarith
end
end Marginal
namespace Marginal
open Clip Filter Topology
noncomputable section
theorem phase (n : ℕ) (a : ℝ) (ha : 0 < a) (hu : a < 1)
    (g : Pair n Bool → ℝ) (r : ℝ)
    (bound : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ x y, quantile binary (coin p) a x →
      quantile binary (coin q) a y → err (law (coin p) (coin q)) g (x-y) ≤ r) :
    1 ≤ r := by
  let R := fun p q t => err (law (coin p) (coin q)) g t
  have cont (t : ℝ) : Continuous (fun z : ℝ × ℝ => R z.1 z.2 t) := by
    unfold R err law draws
    have c (b : Bool) : Continuous (fun p => coin p b) := by
      cases b <;> simp [coin] <;> fun_prop
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply Continuous.mul
    · exact continuous_finsetProd (f:=fun i (a : ℝ × ℝ) => coin a.1 (x.1 i)) Finset.univ fun i _ => (c (x.1 i)).comp continuous_fst
    · exact continuous_finsetProd (f:=fun i (a : ℝ × ℝ) => coin a.2 (x.2 i)) Finset.univ fun i _ => (c (x.2 i)).comp continuous_snd
  have qa := binQ a a ha hu.le
  rw [ite_eq_left le_rfl] at qa
  have left : R a a 1 ≤ r := by
    have h : Continuous (fun p => R p a 1) :=
      by simpa only [Function.comp_def] using (cont 1).comp (show Continuous (fun p : ℝ => (p,a)) by fun_prop)
    refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio a) (h.tendsto a)) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with p hp
    have qp := binQ a p ha hu.le
    rw [ite_eq_right (not_le.mpr hp.2)] at qp
    simpa only [sub_zero] using bound p ⟨hp.1.le,hp.2.le.trans hu.le⟩ a ⟨ha.le,hu.le⟩ 1 0 qp qa
  have right : R a a (-1) ≤ r := by
    have h : Continuous (fun p => R a p (-1)) :=
      by simpa only [Function.comp_def] using (cont (-1)).comp (show Continuous (fun p : ℝ => (a,p)) by fun_prop)
    refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio a) (h.tendsto a)) ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with p hp
    have qp := binQ a p ha hu.le
    rw [ite_eq_right (not_le.mpr hp.2)] at qp
    simpa only [zero_sub] using bound a ⟨ha.le,hu.le⟩ p ⟨hp.1.le,hp.2.le.trans hu.le⟩ 0 1 qa qp
  obtain ⟨nn,one⟩ := prob n a ha.le hu.le
  have k (z : Pair n Bool) : 2 * law (coin a) (coin a) z ≤
      law (coin a) (coin a) z * (g z-1)^2 + law (coin a) (coin a) z * (g z- -1)^2 := by
    have pos : 0 ≤ law (coin a) (coin a) z := mul_nonneg (nn z.1) (nn z.2)
    nlinarith [mul_nonneg pos (sq_nonneg (g z))]
  have m : ∑ z : Pair n Bool, law (coin a) (coin a) z = 1 := by
    change ∑ z : Pair n Bool, iid n a z.1 * iid n a z.2 = 1
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,one,mul_one]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun z _ => k z
  rw [← Finset.mul_sum,m,Finset.sum_add_distrib] at b
  unfold R err at left right
  linarith
end
end Marginal
namespace Marginal
open Clip
lemma rangeQ {Ω : Type} [Fintype Ω] (y p : Ω → ℝ) (a x : ℝ)
    (h : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) (s : ∑ i,p i = 1)
    (ha : 0 < a) (hu : a < 1) (q : quantile y p a x) : x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · by_contra! e
    have z : cdf y p x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [cut,not_le.mpr (e.trans_le (h i).1)]
    exact ha.not_ge (q.1.trans z.le)
  · by_contra! e
    have z : cdf y p 1 = 1 := by
      rw [cdf,← s]
      apply Finset.sum_congr rfl
      intro i _
      rw [s];simp [cut,(h i).2]
    linarith [q.2 1 e]
theorem safe {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (n : ℕ) (p : Ω → ℝ) (q : Λ → ℝ)
    (sp : ∑ i,p i = 1) (sq : ∑ i,q i = 1) (x y : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    err (law (n:=n) p q) (fun _ => 0) (x-y) ≤ 1 := by
  have m : ∑ z : (Fin n → Ω) × (Fin n → Λ), law p q z = 1 := by
    simp only [Fintype.sum_prod_type,law,← Finset.mul_sum,norm q sq,mul_one,norm p sp]
  rw [err,← Finset.sum_mul,m,one_mul]
  nlinarith [mul_nonneg (show 0 ≤ 1-(x-y) by linarith [hx.2,hy.1])
    (show 0 ≤ 1+(x-y) by linarith [hx.1,hy.2])]
end Marginal
end Boundless.Curated.CS_H_CI_0007
open Boundless.Curated.CS_H_CI_0007.Marginal
theorem BR.solution : Boundless.Curated.CS_H_CI_0007.OpenProblem := by
  refine ⟨@upper,lower,phase,?_⟩
  intro Ω Λ _ _ n y p w q a x z ha hu _ _ sp sq hy hw hx hz
  exact safe n p q sp sq x z (rangeQ y p a x hy sp ha hu hx) (rangeQ w q a z hw sq ha hu hz)
#print axioms BR.solution

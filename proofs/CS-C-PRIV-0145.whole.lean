import Boundless.Problems.Curated.ApproxZcdpConcurrentComposition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-
Refutation of the tight simultaneous additive parameters, CS-C-PRIV-0145.
The question is motivated by D. Desfontaines (2023), How generic can composition
results be? We use the mixture condition of Bun and Steinke (2016), Section 8.
Two interleaved machines on unequal Boolean inputs, with three rounds in total.
The first reveals a branch, the second gives an offset, then the first is asked
the offset-specific question. Alone, the first must handle just six policies.
For each we give integer weights and two complementary exponent vectors.
For both signs the pair polynomial is checked against a sparse Horner list.
At x = 1+y each multiplication by x drops a nonnegative cubic remainder.
The second machine has a binary or ternary response. The combined view violates
a necessary inequality for every candidate mixture, tested at order two.
-/

-- Order-two separation and exact rational margin
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition
namespace Interleave
variable {Ω : Type} [Fintype Ω]

theorem dual (P Q : Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist Ω) (g : Ω → ℝ) (r : ℝ)
    (h : RenyiDivergenceLe P Q 2 (r * 2)) :
    ∑ i, (2 * g i * (P.prob i - Q.prob i) - g i ^ 2 * Q.prob i) ≤
      Real.exp (2*r) - 1 := by
  have t (i : Ω) :
      2 * g i * (P.prob i - Q.prob i) - g i ^ 2 * Q.prob i ≤
        (if 0 < P.prob i then P.prob i ^ (2:ℝ) * Q.prob i ^ (1 - (2:ℝ)) else 0)
          - 2 * P.prob i + Q.prob i := by
    split
    · rename_i hp
      have hq := h.1 i hp
      rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
      rw [← sub_le_iff_le_add, le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ hq]
      nlinarith [sq_nonneg (P.prob i - Q.prob i * (g i + 1))]
    · rename_i hp
      have hz := le_antisymm (le_of_not_gt hp) (P.nonneg i)
      rw [hz]
      nlinarith [mul_nonneg (Q.nonneg i) (sq_nonneg (g i + 1))]
  apply (Finset.sum_le_sum (fun i _ => t i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one]
  have hh := h.2
  rw [show ((2:ℝ) - 1) * (r * 2) = 2*r by ring] at hh
  linarith

theorem witness (P Q : Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist Ω) (g : Ω → ℝ) (r δ c : ℝ)
    (hg : ∀ i, |g i| ≤ c) (h : ApproxZCDPClose P Q r δ) :
    ∑ i, (2 * g i * (P.prob i - Q.prob i) - g i ^ 2 * Q.prob i) ≤
      (1-δ) * (Real.exp (2*r) - 1) + 4*c*δ := by
  obtain ⟨_,hd,hu,U,V,W,X,hp,hq,hk⟩ := h
  have t (i : Ω) : 2 * g i * (P.prob i - Q.prob i) - g i ^ 2 * Q.prob i ≤
      (1-δ) * (2 * g i * (U.prob i - W.prob i) - g i ^ 2 * W.prob i) +
      2*c*δ * (V.prob i + X.prob i) := by
    rw [hp,hq]
    obtain ⟨hl,hh⟩ := abs_le.mp (hg i)
    have a := mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hd (V.nonneg i))
    have b := mul_nonneg (show 0 ≤ c + g i by linarith) (mul_nonneg hd (X.nonneg i))
    have e := mul_nonneg (sq_nonneg (g i)) (mul_nonneg hd (X.nonneg i))
    linarith
  apply (Finset.sum_le_sum (fun i _ => t i)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    V.sum_one, X.sum_one]
  have a := mul_le_mul_of_nonneg_left (dual U W g r (hk 2 (by norm_num)).1) (sub_nonneg.mpr hu)
  linarith

noncomputable section
def w : ℝ := 1/1000
def e : ℝ := 1/10^16
def cost : ℝ := e^2 * ((8 + 25*w - w/32) + (1 + w/128) + 2/10^7)
def v : Fin 5 → ℝ := ![-1,1,-3/2,0,3/2]
def p : Fin 5 → ℝ := ![1/4,1/4,1/9,5/18,1/9]
def q (b : ℝ) : Fin 5 → ℝ :=
  let t := (8 - w*b^2)/9
  ![(t-w*b/3)/2, 1-w-t, (t+w*b/3)/2, w/2, w/2]
def x (b : ℝ) : Fin 5 → ℝ := ![-3,0,3,-9-b,9-b]
def g (b : ℝ) : Fin 5 → ℝ := ![e*(b-3),e*b,e*(b+3),-5*e,5*e]
def wt (d : ℝ) (i j : Fin 5) : ℝ :=
  p i * q (v i) j * (1+d*e*v i/2) * (1+d*e*x (v i) j/2)

theorem score :
    ∑ i, ∑ j, (2*g (v i) j*(wt 1 i j - wt (-1) i j) - (g (v i) j)^2*wt (-1) i j) >
      (1-(2*w*e+20000*e^2))*(cost/(1-cost)) + 4*(5*e)*((2*w*e+20000*e^2)) := by
  norm_num [Fin.sum_univ_succ, wt, p, q, g, v, x, cost, e, w]

theorem geombound (z : ℝ) (hz : z < 1) : Real.exp z - 1 ≤ z / (1-z) := by
  have h := Real.add_one_le_exp (-z)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  rw [le_div_iff₀ (by linarith : 0 < 1-z)]
  linarith

theorem defeat (P Q : Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist (Fin 5 × Fin 5))
    (hp : ∀ i j, P.prob (i,j) = wt 1 i j) (hq : ∀ i j, Q.prob (i,j) = wt (-1) i j) :
    ¬ ApproxZCDPClose P Q (cost/2) ((2*w*e+20000*e^2)) := by
  intro h
  have aux : ∀ a : Fin 5 × Fin 5, |g (v a.1) a.2| ≤ 5*e := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [g,v,e]
  have t := witness P Q (fun a => g (v a.1) a.2) _ _ (5*e) aux h
  rw [Fintype.sum_prod_type] at t
  simp only [hp, hq, show 2 * (cost / 2) = cost by ring] at t
  apply (not_le.mpr score)
  exact t.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (geombound cost (by norm_num [cost,e,w]))
      (by norm_num [w,e])) _)
def plus : Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist (Fin 5 × Fin 5) where
  prob a := wt 1 a.1 a.2
  nonneg := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [wt, p, q, v, x, e, w]
  sum_one := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ, wt, p, q, v, x, e, w]

def minus : Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist (Fin 5 × Fin 5) where
  prob a := wt (-1) a.1 a.2
  nonneg := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [wt, p, q, v, x, e, w]
  sum_one := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ, wt, p, q, v, x, e, w]

theorem separated : ¬ ApproxZCDPClose plus minus (cost/2) ((2*w*e+20000*e^2)) :=
  defeat plus minus (fun _ _ => rfl) (fun _ _ => rfl)
end
end Interleave
end

-- Exponential tilting for all real orders
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Real
noncomputable section
namespace Tilt
variable {Ω : Type} [Fintype Ω]
abbrev Law (α : Type) [Fintype α] := Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist α

theorem outside (f g d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : ∀ x, d x ≤ 0)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (t : ℝ) (ht : t < 0 ∨ 1 < t) : f t ≤ 0 := by
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv.symm ▸ hd x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have slope {a b : ℝ} (hab : a < b) := exists_hasDerivAt_eq_slope f g hab
    hc.continuousOn (fun x _ => hf x)
  obtain ⟨z,hz,ez⟩ := slope zero_lt_one
  rw [h0,h1] at ez
  norm_num at ez
  rcases ht with h|h
  · obtain ⟨u,hu,eu⟩ := slope h
    have hm := hanti (hu.2.trans hz.1).le
    rw [ez,eu,h0] at hm
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hm
    linarith
  · obtain ⟨u,hu,eu⟩ := slope h
    have hm := hanti (hz.2.trans hu.1).le
    rw [ez,eu,h1] at hm
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hm
    linarith

def Z (m X : Ω → ℝ) (t : ℝ) := ∑ i, m i * exp (t*X i)
def first (m X : Ω → ℝ) (t : ℝ) := ∑ i, m i * exp (t*X i) * X i
def second (m X : Ω → ℝ) (t : ℝ) := ∑ i, m i * exp (t*X i) * X i * X i
def dispersion (m X : Ω → ℝ) (t : ℝ) :=
  (second m X t * Z m X t - first m X t * first m X t) / (Z m X t)^2

theorem dz (m X : Ω → ℝ) (t : ℝ) : HasDerivAt (Z m X) (first m X t) t := by
  unfold Z first
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul,mul_assoc] using
    (((hasDerivAt_id' t).mul_const (X i)).exp.const_mul (m i))

theorem df (m X : Ω → ℝ) (t : ℝ) : HasDerivAt (first m X) (second m X t) t := by
  unfold first second
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul,mul_assoc] using
    ((((hasDerivAt_id' t).mul_const (X i)).exp.const_mul (m i)).mul_const (X i))

theorem curvature (m X : Ω → ℝ) (h : ∀ t, 0 < Z m X t) (r : ℝ)
    (hv : ∀ t, dispersion m X t ≤ 2*r) (ha : Z m X 0 = 1) (hb : Z m X 1 = 1)
    (t : ℝ) (ht : t < 0 ∨ 1 < t) : Z m X t ≤ exp ((t-1)*(r*t)) := by
  let f := fun u => log (Z m X u) - (u-1)*(r*u)
  let g := fun u => first m X u / Z m X u - (r*u + (u-1)*r)
  have hf (u : ℝ) : HasDerivAt f (g u) u := by
    have z := hasDerivAt_id' u
    simpa [f,g,Pi.sub_def,Pi.mul_def] using! ((dz m X u).log (h u).ne').sub
      ((z.sub_const 1).mul (z.const_mul r))
  have hg (u : ℝ) : HasDerivAt g (dispersion m X u - 2*r) u := by
    have z := hasDerivAt_id' u
    have e := ((df m X u).div (dz m X u) (h u).ne').sub
      ((z.const_mul r).add ((z.sub_const 1).mul_const r))
    simpa [g,dispersion,Pi.div_def,Pi.sub_def,Pi.add_def,two_mul] using! e
  have he := outside f g _ hf hg (fun u => sub_nonpos.mpr (hv u))
    (by simp [f,ha]) (by simp [f,hb]) t ht
  exact (Real.log_le_iff_le_exp (h t)).mp (sub_nonpos.mp he)

def loss (P Q : Law Ω) (i : Ω) := log (P.prob i) - log (Q.prob i)

theorem moment (P Q : Law Ω) (hp : ∀ i, 0 < P.prob i) (hq : ∀ i, 0 < Q.prob i)
    (u : ℝ) : (∑ i, if 0 < P.prob i then P.prob i ^ u * Q.prob i ^ (1-u) else 0)
      = Z Q.prob (loss P Q) u := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [hp i,ite_true,Real.rpow_def_of_pos (hp i),Real.rpow_def_of_pos (hq i),loss]
  rw [← Real.exp_add,show log (P.prob i)*u + log (Q.prob i)*(1-u) =
      log (Q.prob i) + u*(log (P.prob i) - log (Q.prob i)) by ring,
    Real.exp_add,Real.exp_log (hq i)]

theorem both (P Q : Law Ω) (hp : ∀ i, 0 < P.prob i) (hq : ∀ i, 0 < Q.prob i)
    (r : ℝ) (hv : ∀ t, dispersion Q.prob (loss P Q) t ≤ 2*r) :
    ∀ a : ℝ, 1 < a → RenyiDivergenceLe P Q a (r*a) ∧ RenyiDivergenceLe Q P a (r*a) := by
  have h0 : Z Q.prob (loss P Q) 0 = 1 := by simp [Z,Q.sum_one]
  have h1 : Z Q.prob (loss P Q) 1 = 1 := by
    rw [← moment P Q hp hq]
    simp [hp,P.sum_one]
  have pos (t : ℝ) : 0 < Z Q.prob (loss P Q) t := by
    have hn : (Finset.univ : Finset Ω).Nonempty := by
      by_contra he
      have hz := Q.sum_one
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hz
      exact zero_ne_one hz
    exact Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _)) hn
  have ub := curvature Q.prob (loss P Q) pos r hv h0 h1
  intro a ha
  refine ⟨⟨fun i _ => hq i, ?_⟩,⟨fun i _ => hp i, ?_⟩⟩
  · rw [moment P Q hp hq]
    exact ub a (.inr ha)
  · have ht := ub (1-a) (.inl (by linarith))
    rw [← moment P Q hp hq, show (1-a-1)*(r*(1-a)) = (a-1)*(r*a) by ring,
      sub_sub_cancel] at ht
    simpa only [hp,hq,ite_true,mul_comm] using ht

theorem change (m X : Ω → ℝ) (b c d t k : ℝ) :
    dispersion (fun i => m i * exp (d+b*X i)) (fun i => c * X i + k) t =
      c^2 * dispersion m X (b+t*c) := by
  have eq (i : Ω) : m i * exp (d+b*X i) * exp (t*(c*X i+k)) =
      exp (d+t*k) * (m i * exp ((b+t*c)*X i)) := by
    rw [mul_assoc,← Real.exp_add,show d+b*X i + t*(c*X i+k) = (d+t*k)+(b+t*c)*X i by ring,
      Real.exp_add]
    ring
  unfold dispersion second first Z
  simp_rw [eq]
  let E := exp (d+t*k)
  have e1 (a x : ℝ) : E*a*(c*x+k) = (E*c)*(a*x) + (E*k)*a := by ring
  have e2 (a x : ℝ) : E*a*(c*x+k)*(c*x+k) =
      (E*c^2)*(a*x*x) + (2*E*c*k)*(a*x) + (E*k^2)*a := by ring
  change ((∑ i, E * (m i * exp ((b+t*c)*X i)) * (c*X i+k) * (c*X i+k)) * _ - _) / _ = _
  simp_rw [e2]
  unfold E at e1
  simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold E
  rw [mul_pow, ← mul_div_assoc]
  have ee := (exp_pos (d+t*k)).ne'
  rw [← div_div]
  congr 1
  field_simp
  ring

def excess (P U : Law Ω) (δ : ℝ) (hd : 0 < δ)
    (h : ∀ i, (1-δ)*U.prob i ≤ P.prob i) : Law Ω where
  prob i := (P.prob i - (1-δ)*U.prob i)*δ⁻¹
  nonneg i := mul_nonneg (sub_nonneg.mpr (h i)) (by positivity)
  sum_one := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,P.sum_one,U.sum_one]
    field_simp
    ring

theorem mixture (P Q U V : Law Ω) (m X : Ω → ℝ) (b c d k r δ C : ℝ)
    (hr : 0 ≤ r) (hd : 0 < δ) (hu : δ ≤ 1)
    (hp : ∀ i, (1-δ)*U.prob i ≤ P.prob i) (hq : ∀ i, (1-δ)*V.prob i ≤ Q.prob i)
    (ha : ∀ i, 0 < U.prob i) (hb : ∀ i, 0 < V.prob i)
    (hv : ∀ i, V.prob i = m i * exp (d+b*X i))
    (hl : ∀ i, loss U V i = c*X i+k)
    (bound : ∀ t, dispersion m X t ≤ C) (scale : c^2*C ≤ 2*r) :
    ApproxZCDPClose P Q r δ := by
  refine ⟨hr,hd.le,hu,U,excess P U δ hd hp,V,excess Q V δ hd hq,?_,?_,?_⟩
  · intro i
    simp only [excess]
    field_simp
    ring
  · intro i
    simp only [excess]
    field_simp
    ring
  apply both U V ha hb
  intro t
  rw [funext hl,funext hv,change]
  exact (mul_le_mul_of_nonneg_left (bound _) (sq_nonneg _)).trans scale

theorem identity (m X : Ω → ℝ) (C : ℝ) :
    ∑ i, ∑ j, m i * m j * (C - (X i - X j)^2 / 2) =
    C*(∑ i, m i)^2 - ((∑ i, m i * X i * X i) * (∑ i, m i)
      - (∑ i, m i * X i) * (∑ i, m i * X i)) := by
  have e (i j : Ω) : m i * m j * (C - (X i - X j)^2 / 2) =
      C * (m i * m j) - ((m i * X i * X i) * m j) * (2:ℝ)⁻¹ -
      (m i * (m j * X j * X j)) * (2:ℝ)⁻¹ + (m i * X i) * (m j * X j) := by ring
  simp_rw [e, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  ring

theorem fromPairs (m X : Ω → ℝ) (C t : ℝ) (hz : 0 < Z m X t)
    (h : 0 ≤ ∑ i, ∑ j, m i * m j * (C - (X i-X j)^2/2) * exp (t*(X i+X j))) :
    dispersion m X t ≤ C := by
  have e (i j : Ω) : m i * m j * (C - (X i-X j)^2/2) * exp (t*(X i+X j)) =
      m i * exp (t*X i) * (m j * exp (t*X j)) * (C - (X i-X j)^2/2) := by
    rw [mul_add,Real.exp_add]
    ring
  simp_rw [e] at h
  rw [identity (fun i => m i * exp (t*X i)) X C] at h
  exact (div_le_iff₀ (pow_pos hz 2)).mpr (sub_nonneg.mp h)

theorem quadratic (a b c y : ℝ) (ha : 0 < a) (hc : 0 < c) (hy : 0 ≤ y)
    (hb : 0 ≤ b ∨ b^2 < 4*a*c) : 0 ≤ a+b*y+c*y^2 := by
  rcases hb with h|h
  · positivity
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*c by positivity)
    nlinarith [sq_nonneg (b+2*c*y)]


theorem exponential (P Q U V : Law Ω) (m X : Ω → ℝ) (y z u r δ C : ℝ)
    (hr : 0 ≤ r) (hd : 0 < δ) (hu : δ ≤ 1)
    (hp : ∀ i, (1-δ)*U.prob i ≤ P.prob i) (hq : ∀ i, (1-δ)*V.prob i ≤ Q.prob i)
    (hm : ∀ i, 0 < m i)
    (hU : ∀ i, U.prob i = m i * exp (y+4*log u*X i))
    (hV : ∀ i, V.prob i = m i * exp (z+(-4*log u)*X i))
    (bound : ∀ t, 0 ≤ ∑ i, ∑ j, m i * m j * (C - (X i-X j)^2/2) * exp (t*(X i+X j)))
    (scale : (8*log u)^2*C ≤ 2*r) :
    ApproxZCDPClose P Q r δ := by
  have a (i : Ω) : 0 < U.prob i := by rw [hU]; exact mul_pos (hm i) (exp_pos _)
  have b (i : Ω) : 0 < V.prob i := by rw [hV]; exact mul_pos (hm i) (exp_pos _)
  refine mixture P Q U V m X (-4*log u) (8*log u) z (y-z) r δ C hr hd hu hp hq a b hV ?_ ?_ scale
  · intro i
    rw [loss,hU,hV,log_mul (hm i).ne' (exp_pos _).ne', log_mul (hm i).ne' (exp_pos _).ne',
      log_exp,log_exp]
    ring
  · intro t
    apply fromPairs m X C t _ (bound t)
    have hn : (Finset.univ : Finset Ω).Nonempty := by
      by_contra he
      have hz := Q.sum_one
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hz
      exact zero_ne_one hz
    exact Finset.sum_pos (fun i _ => mul_pos (hm i) (Real.exp_pos _)) hn
end Tilt
end
end

-- Finite machines and the interleaving strategy
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave
noncomputable section
namespace Run
abbrev Law (α : Type) [Fintype α] := Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Dist α
variable {α β : Type} [Fintype α] [Fintype β]

def E (P : Law α) (f : α → ℝ) := ∑ i, P.prob i * f i
theorem bindE (P : Law α) (K : α → Law β) (f : β → ℝ) :
    E (Dist.bind P K) f = E P (fun i => E (K i) f) := by
  unfold E
  simp only [Dist.bind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,Finset.mul_sum]

theorem pureE [DecidableEq α] (a : α) (f : α → ℝ) : E (Dist.pure a) f = f a := by
  simp [E,Dist.pure]

theorem mapE [DecidableEq β] (P : Law α) (h : α → β) (f : β → ℝ) :
    E (Dist.map h P) f = E P (fun i => f (h i)) := by
  simp only [Dist.map,bindE,pureE]

theorem eqOfE [DecidableEq α] (P Q : Law α) (e : ∀ f, E P f = E Q f) : P = Q := by
  have h : P.prob = Q.prob := by
    funext i
    simpa [E] using e (fun j => if j = i then 1 else 0)
  cases P
  cases Q
  congr

abbrev Ans := Fin 5
abbrev St := Fin 4
abbrev Query := Fin 3
abbrev Hist (n : ℕ) := Fin n → Ans
abbrev Machine := InteractiveMech Bool 3 5 4
def sign (d : Bool) : ℝ := if d then 1 else -1

def coin : Law (Fin 2) where
  prob _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

def pick (a : Fin 2) (t : Query) : Ans :=
  if a = 0 then (if t = 0 then 0 else 1) else ![2,3,4] t

def finalA (d : Bool) (i : Ans) : Law Ans where
  prob j := q (v i) j * (1+sign d*e*x (v i) j/2)
  nonneg j := by
    cases d <;> fin_cases i <;> fin_cases j <;> norm_num [sign,q,v,x,w,e]
  sum_one := by
    cases d <;> fin_cases i <;> norm_num [sign,q,v,x,w,e,Fin.sum_univ_succ]

def left (d : Bool) : Law (Fin 2) where
  prob i := 2*p (i.castLE (by decide))*(1+sign d*e*v (i.castLE (by decide))/2)
  nonneg i := by cases d <;> fin_cases i <;> norm_num [sign,p,v,e,Fin.castLE]
  sum_one := by cases d <;> norm_num [sign,p,v,e,Fin.sum_univ_succ,Fin.castLE]

def right (d : Bool) : Law (Fin 3) where
  prob i := 2*p (i.natAdd 2)*(1+sign d*e*v (i.natAdd 2)/2)
  nonneg i := by cases d <;> fin_cases i <;> norm_num [sign,p,v,e,Fin.natAdd]
  sum_one := by cases d <;> norm_num [sign,p,v,e,Fin.sum_univ_succ,Fin.natAdd]

def A : Machine where
  initState := 0
  step d s t := if s = 0 then Dist.map (fun a => ((if a = 0 then 1 else 2),
    (if a = 0 then 0 else 1))) coin else if s = 3 then Dist.pure (3,0) else
      Dist.map (fun j => (3,j)) (finalA d (pick (if s = 1 then 0 else 1) t))

def B : Machine where
  initState := 0
  step d s t := if s = 0 then
    (if t = 0 then Dist.map (fun j => (3,j.castLE (by decide))) (left d)
     else Dist.map (fun j => (3,j.natAdd 2)) (right d)) else Dist.pure (3,0)

def machines (i : Fin 2) : Machine := if i = 0 then A else B
def attack : ConcurrentAdversary 2 3 5
  | 0, _ => (0,0)
  | 1, h => (1,if h 0 = 0 then 0 else 1)
  | 2, h => (0,![0,1,0,1,2] (h 1))
  | _+3, _ => (0,0)
end Run
end
end

-- Transcript laws
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave
noncomputable section
namespace Run

def start (a : Fin 2) : Ans := if a = 0 then 0 else 1
def triple (a b c : Ans) : Hist 3 := snocTuple (snocTuple (snocTuple Fin.elim0 a) b) c

theorem bindCoin (f : Fin 2 → ℝ) : E coin f = 1/2 * f 0 + 1/2 * f 1 := by
  simp [coin,E,Fin.sum_univ_succ]

def policy (adv : SingleAdversary 3 5) (a : Fin 2) :=
  adv 1 (snocTuple Fin.elim0 (start a))

def singleA (d : Bool) (s : Fin 2 → Query) : Law (Fin 2 × Ans) where
  prob t := 1/2 * (finalA d (pick t.1 (s t.1))).prob t.2
  nonneg t := mul_nonneg (by norm_num) ((finalA _ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Dist.sum_one,mul_one]
    norm_num [Fin.sum_univ_succ]

def encodeA (t : Fin 2 × Ans) := triple (start t.1) t.2 0

theorem viewA (d : Bool) (adv : SingleAdversary 3 5) :
    singleViewDist A adv d 3 = Dist.map encodeA (singleA d (policy adv)) := by
  apply eqOfE
  intro f
  have h : E (Dist.map encodeA (singleA d (policy adv))) f =
      E coin (fun a => E (finalA d (pick a (policy adv a))) (fun j => f (triple (start a) j 0))) := by
    rw [mapE]
    unfold E
    rw [Fintype.sum_prod_type]
    simp only [singleA,coin,Finset.mul_sum,mul_assoc,encodeA]
  rw [h,bindCoin]
  simp only [singleViewDist,singleJointDist,mapE,bindE,pureE,A,ite_true,bindCoin,show (1 : Fin 2) ≠ 0 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 3 by decide,show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 0 by decide,ite_false]
  rfl

def lcode (j : Fin 2) := triple (j.castLE (by decide)) 0 0
def rcode (j : Fin 3) := triple (j.natAdd 2) 0 0

theorem viewB (d : Bool) (adv : SingleAdversary 3 5) :
    singleViewDist B adv d 3 = if adv 0 Fin.elim0 = 0 then
      Dist.map lcode (left d) else Dist.map rcode (right d) := by
  apply eqOfE
  intro f
  by_cases h : adv 0 Fin.elim0 = 0 <;>
    simp only [singleViewDist,singleJointDist,mapE,bindE,pureE,B,ite_true,h,ite_false,
      show (3 : Fin 4) ≠ 0 by decide] <;> rfl

theorem point {ι : Type} [Fintype ι] {P : Law ι} {f g : ι → ℝ} (h : ∀ x, f x = g x) :
    E P f = E P g := congrArg (E P) (funext h)

theorem concurrent (d : Bool) (f : Hist 3 → ℝ) :
    E (concurrentViewDist machines attack d 3) f =
    1/2 * E (left d) (fun i => E (finalA d (i.castLE (by decide))) (fun j =>
      f (triple 0 (i.castLE (by decide)) j))) +
    1/2 * E (right d) (fun i => E (finalA d (i.natAdd 2)) (fun j =>
      f (triple 1 (i.natAdd 2) j))) := by
  simp only [concurrentViewDist,concurrentJointDist,mapE,bindE,pureE]
  simp only [attack,machines,A,B,ite_true,mapE,bindCoin,show (1 : Fin 2) ≠ 0 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 3 by decide,show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 1 by decide,ite_false,
    Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),Function.update_self,
    show ∀ a : Ans, snocTuple Fin.elim0 a 0 = a by intro; rfl,
    show ∀ (a : Hist 1) (b : Ans), snocTuple a b 1 = b by intros; rfl,
    show (1:Fin 5) ≠ 0 by decide,show (1:Fin 3) ≠ 0 by decide]
  refine congrArg₂ (· + ·) (congrArg ((1/2:ℝ) * ·) (point ?_)) (congrArg ((1/2:ℝ) * ·) (point ?_))
  all_goals intro i; fin_cases i <;> rfl
end Run
end
end

-- Single-machine guarantees via injective encoding
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave
noncomputable section
namespace Run
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
variable {f : α → β}

theorem hit (hf : Function.Injective f) (P : Law α) (i : α) :
    (Dist.map f P).prob (f i) = P.prob i := by
  classical
  simp [Dist.map,Dist.bind,Dist.pure,hf.eq_iff]

theorem miss (P : Law α) (b : β) (hb : ∀ a, b ≠ f a) : (Dist.map f P).prob b = 0 := by
  simp [Dist.map,Dist.bind,Dist.pure,hb]

theorem sendR (hf : Function.Injective f) {P Q : Law α} {u v : ℝ}
    (h : RenyiDivergenceLe P Q u v) :
    RenyiDivergenceLe (Dist.map f P) (Dist.map f Q) u v := by
  constructor
  · intro b hb
    by_cases k : ∃ a, b = f a
    · obtain ⟨a,rfl⟩ := k
      rw [hit hf] at hb ⊢
      exact h.1 _ hb
    · rw [miss _ _ (not_exists.mp k)] at hb
      exact (lt_irrefl _ hb).elim
  · let g := fun b => if 0 < (Dist.map f P).prob b then
        (Dist.map f P).prob b ^ u * (Dist.map f Q).prob b ^ (1-u) else 0
    change ∑ b, g b ≤ _
    have e : ∑ b, g b = ∑ b ∈ Finset.univ.image f, g b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have he : ∀ a, b ≠ f a := fun a e => hb (e.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
      simp [g,miss P b he]
    rw [e,Finset.sum_image hf.injOn]
    simpa only [g,hit hf] using h.2

theorem send (hf : Function.Injective f) {P Q : Law α} {r δ : ℝ}
    (h : ApproxZCDPClose P Q r δ) :
    ApproxZCDPClose (Dist.map f P) (Dist.map f Q) r δ := by
  obtain ⟨a,b,c,U,V,W,X,hp,hq,hr⟩ := h
  refine ⟨a,b,c,Dist.map f U, Dist.map f V, Dist.map f W, Dist.map f X, ?_, ?_,
    fun t ht => ⟨sendR hf (hr t ht).1,sendR hf (hr t ht).2⟩⟩
  all_goals
    intro y
    by_cases k : ∃ i, y = f i
    · obtain ⟨i,rfl⟩ := k
      simp only [hit hf]
      first | exact hp i | exact hq i
    · simp [miss _ y (not_exists.mp k)]

theorem encodeInj : Function.Injective encodeA := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h1 : start i = start k := congrFun h 0
  have h2 : j = l := congrFun h 1
  subst l
  fin_cases i <;> fin_cases k <;> first | rfl | contradiction

theorem leftInj : Function.Injective lcode := by
  intro i j h
  have he : i.castLE (show 2 ≤ 5 by decide) = j.castLE (by decide) := congrFun h 0
  exact Fin.ext (congrArg (@Fin.val 5) he)

theorem rightInj : Function.Injective rcode := by
  intro i j h
  have he : i.natAdd 2 = j.natAdd 2 := congrFun h 0
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

def δA := 2*w*e+10000*e^2
def δB := 10000*e^2
def rA := e^2*(8+25*w-w/32+1/10^7)/2
def rB := e^2*(1+w/128+1/10^7)/2
def adjacent (d d' : Bool) := d ≠ d'
def Alone : Prop := ∀ s, ApproxZCDPClose (singleA true s) (singleA false s) rA δA
def Blone : Prop := ApproxZCDPClose (left true) (left false) rB δB ∧
    ApproxZCDPClose (right true) (right false) rB δB

theorem swap {P Q : Law α} {r δ : ℝ} (h : ApproxZCDPClose P Q r δ) :
    ApproxZCDPClose Q P r δ := by
  obtain ⟨a,b,c,U,V,W,X,hp,hq,hr⟩ := h
  exact ⟨a,b,c,W,X,U,V,hq,hp,fun t ht => (hr t ht).symm⟩

theorem boolAdj (P : Bool → Law α) (r δ : ℝ) (h : ApproxZCDPClose (P true) (P false) r δ)
    (d d' : Bool) (hh : adjacent d d') : ApproxZCDPClose (P d) (P d') r δ := by
  unfold adjacent at hh
  cases d <;> cases d' <;> first | contradiction | exact h | exact swap h

theorem localA (h : Alone) : IsApproxZCDP adjacent A rA δA 3 := by
  intro adv
  refine boolAdj (fun d => singleViewDist A adv d 3) _ _ ?_
  rw [viewA,viewA]
  exact send encodeInj (h _)

theorem localB (h : Blone) : IsApproxZCDP adjacent B rB δB 3 := by
  intro adv
  refine boolAdj (fun d => singleViewDist B adv d 3) _ _ ?_
  rw [viewB,viewB]
  split
  · exact send leftInj h.1
  · exact send rightInj h.2
end Run
end
end

-- Violation on the actual concurrent view
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave
noncomputable section
namespace Run

def view (d : Bool) := concurrentViewDist machines attack d 3

theorem five (f : Ans → ℝ) : ∑ i, f i =
    (∑ i : Fin 2, f (i.castLE (by decide))) + ∑ j : Fin 3, f (j.natAdd 2) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem observe (d : Bool) (f : Ans → Ans → ℝ) :
    E (view d) (fun h => f (h 1) (h 2)) =
      ∑ i, ∑ j, wt (sign d) i j * f i j := by
  rw [view,concurrent,five]
  apply congrArg₂ (· + ·)
  all_goals
    unfold E
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [left,right,finalA,wt,show ∀ a b c, triple a b c 1 = b by intros; rfl,
      show ∀ a b c, triple a b c 2 = c by intros; rfl]
    ring

theorem violated :
    ¬ ApproxZCDPClose (view true) (view false) (cost/2) (2*w*e+20000*e^2) := by
  intro h
  let test := fun u : Hist 3 => g (v (u 1)) (u 2)
  have aux (i j : Ans) : |g (v i) j| ≤ 5*e := by
    fin_cases i <;> fin_cases j <;> norm_num [g,v,e]
  have b := witness _ _ test _ _ (5*e) (fun u => aux (u 1) (u 2)) h
  have eq (u : Hist 3) :
      2*test u*((view true).prob u-(view false).prob u)-test u^2*(view false).prob u =
        (view true).prob u*(2*test u)-(view false).prob u*(2*test u+test u^2) := by ring
  simp_rw [eq,Finset.sum_sub_distrib] at b
  change E (view true) (fun u => 2*test u) - E (view false) (fun u => 2*test u+test u^2) ≤ _ at b
  unfold test at b
  rw [observe true (fun i j => 2*g (v i) j),observe false (fun i j => 2*g (v i) j+g (v i) j^2),
    show 2*(cost/2) = cost by ring] at b
  apply (not_le.mpr score)
  apply le_trans _ (b.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (geombound cost (by norm_num [cost,e,w]))
      (by norm_num [w,e])) _))
  simp only [sign,ite_true,Bool.false_eq_true,ite_false,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq ?_
  ring

theorem finish (ha : Alone) (hb : Blone) : ¬ Goal := by
  intro h
  let R : Fin 2 → ℝ := ![rA,rB]
  let D : Fin 2 → ℝ := ![δA,δB]
  have para (j : Fin 2) : 0 ≤ R j ∧ 0 ≤ D j ∧ D j ≤ 1 := by
    fin_cases j <;> norm_num [R,D,rA,rB,δA,δB,w,e]
  have good (j : Fin 2) : IsApproxZCDP adjacent (machines j) (R j) (D j) 3 := by
    fin_cases j
    · exact localA ha
    · exact localB hb
  have t := h Bool adjacent 2 3 5 4 3 (by decide) (by decide) (by decide) (by decide)
    machines R D para good attack true false (by unfold adjacent; decide)
  rw [show ∑ i, R i = cost/2 by norm_num [Fin.sum_univ_succ,R,rA,rB,cost,w,e],
      show min 1 (∑ i, D i) = 2*w*e+20000*e^2 by norm_num [Fin.sum_univ_succ,D,δA,δB,w,e]] at t
  exact violated t
end Run
end
end

-- Second machine and reduction to six policies
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Tilt Real
noncomputable section
namespace Run

theorem clean {ι : Type} [Fintype ι] (P Q : Law ι) (hp : ∀ i, 0 < P.prob i)
    (hq : ∀ i, 0 < Q.prob i) (h : ∀ t, dispersion Q.prob (loss P Q) t ≤ 2*rB) :
    ApproxZCDPClose P Q rB δB := by
  refine ⟨by norm_num [rB,e,w],by norm_num [δB,e],by norm_num [δB,e],P,P,Q,Q,
    fun i => by ring,fun i => by ring,both P Q hp hq rB h⟩

theorem logBound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    (log y - log x)^2 ≤ (y/x-1)^2 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.log_le_log hx h)) h1 _

theorem binary (a c L : ℝ) (ha : 0 < a) (hc : 0 < c) (hl : L^2 ≤ 2*rB) :
    ((a*(-L)*(-L)+c*L*L)*(a+c) - (a*(-L)+c*L)*(a*(-L)+c*L))/(a+c)^2 ≤ 2*rB := by
  apply le_trans _ hl
  rw [div_le_iff₀ (by positivity : 0 < (a+c)^2)]
  nlinarith only [sq_nonneg ((a-c)*L)]

theorem binaryOK : ApproxZCDPClose (left true) (left false) rB δB := by
  have hp (i) : 0 < (left true).prob i := by fin_cases i <;> norm_num [left,sign,p,v,e,Fin.castLE]
  have hq (i) : 0 < (left false).prob i := by fin_cases i <;> norm_num [left,sign,p,v,e,Fin.castLE]
  apply clean _ _ hp hq
  let L := loss (left true) (left false) 1
  have rev : loss (left true) (left false) 0 = -L := by
    unfold L loss
    rw [show (left true).prob 0 = (left false).prob 1 by norm_num [left,sign,p,v,e,Fin.castLE],
      show (left false).prob 0 = (left true).prob 1 by norm_num [left,sign,p,v,e,Fin.castLE]]
    ring
  have hl : L^2 ≤ 2*rB := by
    apply (logBound (hq 1) (hp 1) (by norm_num [left,sign,p,v,e,Fin.castLE])).trans
    norm_num [left,sign,p,v,e,Fin.castLE,rB,w]
  intro t
  simp only [dispersion,first,second,Z,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,rev]
  exact binary _ _ L (mul_pos (hq _) (exp_pos _)) (mul_pos (hq _) (exp_pos _)) hl

theorem tri (a c L : ℝ) (ha : 0 < a) (hc : 0 < c) (hl : 4/9*L^2 ≤ 2*rB)
    (h : a*c ≤ 4/81) :
    ((a*(-L)*(-L)+c*L*L)*(a+(5/9+c)) - (a*(-L)+c*L)*(a*(-L)+c*L))/
      (a+(5/9+c))^2 ≤ 2*rB := by
  apply le_trans _ hl
  rw [div_le_iff₀ (by positivity : 0 < (a+(5/9+c))^2)]
  have e1 : (a+c)*(a+(5/9+c))-(c-a)^2 ≤ 4/9*(a+(5/9+c))^2 := by
    by_cases h1 : a+c ≤ 4/9
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ a+c+5/9 by positivity),sq_nonneg (c-a)]
    · nlinarith [sq_nonneg (a+c-4/9)]
  linarith only [mul_le_mul_of_nonneg_right e1 (sq_nonneg L)]
theorem ternaryOK : ApproxZCDPClose (right true) (right false) rB δB := by
  have hp (i) : 0 < (right true).prob i := by fin_cases i <;> norm_num [right,sign,p,v,e,Fin.natAdd]
  have hq (i) : 0 < (right false).prob i := by fin_cases i <;> norm_num [right,sign,p,v,e,Fin.natAdd]
  apply clean _ _ hp hq
  let L := loss (right true) (right false) 2
  have rev : loss (right true) (right false) 0 = -L := by
    unfold L loss
    rw [show (right true).prob 0 = (right false).prob 2 by norm_num [right,sign,p,v,e,Fin.natAdd],
      show (right false).prob 0 = (right true).prob 2 by norm_num [right,sign,p,v,e,Fin.natAdd]]
    ring
  have hl : 4/9*L^2 ≤ 2*rB := by
    apply (mul_le_mul_of_nonneg_left (logBound (hq 2) (hp 2) (by norm_num [right,sign,p,v,e,Fin.natAdd])) (by norm_num : (0:ℝ) ≤ 4/9)).trans
    norm_num [right,sign,p,v,e,Fin.natAdd,rB,w]
  have mid : loss (right true) (right false) 1 = 0 := by
    rw [loss,show (right true).prob 1 = (right false).prob 1 by
      norm_num [right,sign,p,v,e,Fin.natAdd],sub_self]
  have wmid : (right false).prob 1 = 5/9 := by norm_num [right,sign,p,v,e,Fin.natAdd]
  intro t
  simp only [dispersion,first,second,Z,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,show (0:Fin 2).succ = 1 by rfl,rev,mid,wmid,mul_zero,exp_zero,mul_one,zero_add]
  refine tri _ _ L (mul_pos (hq _) (exp_pos _)) (mul_pos (hq _) (exp_pos _)) hl ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  change (right false).prob 0 * (right false).prob 2 * exp (t * -L + t * L) ≤ _
  rw [show t * -L + t * L = 0 by ring,exp_zero]
  norm_num [right,sign,p,v,e,Fin.natAdd]

theorem bCertified : Blone := ⟨binaryOK,ternaryOK⟩
theorem reduceA (h : Alone) : ¬ Goal := finish h bCertified

def menu (i j : Query) : Fin 2 → Query := ![i,j]
def checkA (i j : Query) := ApproxZCDPClose (singleA true (menu i j)) (singleA false (menu i j)) rA δA

theorem six (h00 : checkA 0 0) (h01 : checkA 0 1) (h02 : checkA 0 2)
    (h10 : checkA 1 0) (h11 : checkA 1 1) (h12 : checkA 1 2) : ¬ Goal := by
  apply reduceA
  intro s
  let i : Query := if s 0 = 0 then 0 else 1
  have eq (d : Bool) : singleA d s = singleA d (menu i (s 1)) := by
    apply eqOfE
    intro f
    unfold E
    apply Finset.sum_congr rfl
    rintro ⟨a,j⟩ _
    have e : pick a (s a) = pick a (menu i (s 1) a) := by
      fin_cases a
      · by_cases h : s 0 = 0 <;> simp [menu,i,pick,h]
      · rfl
    simp only [singleA,e]
  rw [eq true, eq false]
  change checkA i (s 1)
  unfold i
  split <;> generalize s 1 = t <;> fin_cases t
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
end Run
end
end

-- Horner evaluation with a certified lower quadratic at one
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run
abbrev Terms := List (ℕ × ℤ)
structure Jet where
  a : ℤ
  b : ℤ
  c : ℤ
  ok : Bool

def Jet.bump (s : Jet) (n : ℤ) : Jet := ⟨s.a+n,s.b,s.c,s.ok⟩
def Jet.next (s : Jet) : Jet :=
  ⟨s.a,s.b+s.a,s.c+s.b,s.ok && decide (0 ≤ s.c)⟩
def Jet.shift (s : Jet) : ℕ → Jet
  | 0 => s
  | n+1 => (s.shift n).next
def Jet.atY (s : Jet) (y : ℝ) := s.a+s.b*y+s.c*y^2
def jet : Terms → Jet
  | [] => ⟨0,0,0,true⟩
  | (n,z)::t => ((jet t).bump z).shift n
def valAt (x : ℝ) : Terms → ℝ
  | [] => 0
  | (n,z)::t => (valAt x t + z)*x^n

theorem advance (s : Jet) (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (ok : (s.shift n).ok = true) :
    s.ok = true ∧ (s.shift n).atY (x-1) ≤ s.atY (x-1)*x^n := by
  induction n with
  | zero => simpa [Jet.shift] using ok
  | succ n ih =>
    simp only [Jet.shift,Jet.next,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨h,e⟩ := ih ok.1
    refine ⟨h,?_⟩
    rw [pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right e (by linarith))
    have hc : (0:ℝ) ≤ (s.shift n).c := by exact_mod_cast ok.2
    simp only [Jet.shift,Jet.next,Jet.atY,Int.cast_add]
    linarith only [mul_nonneg hc (pow_nonneg (sub_nonneg.mpr hx) 3)]

theorem lower (l : Terms) (x : ℝ) (hx : 1 ≤ x) (ok : (jet l).ok = true) :
    (jet l).atY (x-1) ≤ valAt x l := by
  induction l with
  | nil => simp [jet,Jet.atY,valAt]
  | cons t l ih =>
    rcases t with ⟨n,z⟩
    rw [jet] at ok ⊢
    rw [valAt]
    obtain ⟨h,e⟩ := advance ((jet l).bump z) x hx n ok
    apply e.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
    simp only [Jet.bump,Jet.atY,Int.cast_add]
    have hh := ih h
    unfold Jet.atY at hh
    linarith

def valid (l : Terms) : Prop :=
  (jet l).ok = true ∧ 0 < (jet l).a ∧ 0 < (jet l).c ∧
    (0 ≤ (jet l).b ∨ (jet l).b^2 < 4*(jet l).a*(jet l).c)
instance (l : Terms) : Decidable (valid l) := by unfold valid; infer_instance

theorem certified (l : Terms) (x : ℝ) (hx : 1 ≤ x) (ok : valid l) :
    0 ≤ valAt x l := by
  obtain ⟨ho,ha,hc,hb⟩ := ok
  apply le_trans _ (lower l x hx ho)
  refine Tilt.quadratic _ _ _ _ ?_ ?_ (sub_nonneg.mpr hx) ?_
  · exact_mod_cast ha
  · exact_mod_cast hc
  · exact_mod_cast hb
end Run
end
end

-- Two directions and normalization on the finite grid
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run

abbrev Atom := Fin 2 × Ans
def cap : ℝ := 8+25*w-w/32
def u : ℝ := 1+e/8
theorem up : 0 < u := by norm_num [u,e]
def total (m : Atom → ℝ) (k : Atom → ℕ) := ∑ i, m i * u^(k i)
theorem totPos (m : Atom → ℝ) (k : Atom → ℕ) (hm : ∀ i, 0 < m i) : 0 < total m k :=
  Finset.sum_pos (fun i _ => mul_pos (hm i) (pow_pos up _)) Finset.univ_nonempty
def good (m : Atom → ℝ) (k : Atom → ℕ) (hm : ∀ i, 0 < m i) : Law Atom where
  prob i := m i*u^(k i)/total m k
  nonneg i := (div_pos (mul_pos (hm _) (pow_pos up _)) (totPos m k hm)).le
  sum_one := by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ (totPos m k hm).ne'

def poly (m X : Atom → ℝ) (k : Atom → ℕ) (z : ℝ) :=
  ∑ i, ∑ j, m i*m j*(cap-(X i-X j)^2/2)*z^(k i+k j)
theorem expo (m X : Atom → ℝ) (k : Atom → ℕ) (s : ℝ)
    (hk : ∀ i, (k i : ℝ) = 28+s*4*X i)
    (h : ∀ z : ℝ, 1 ≤ z → 0 ≤ poly m X k z) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ∑ i, ∑ j, m i*m j*(cap-(X i-X j)^2/2)*exp (s*t*(X i+X j)) := by
  have q := h (exp (t/4)) (Real.one_le_exp_iff.mpr (by positivity))
  have eq (i j : Atom) : exp (t/4)^(k i+k j) =
      exp (s*t*(X i+X j))*exp (14*t) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_add,hk,hk]
    congr 1
    ring
  unfold poly at q
  simp_rw [eq,← mul_assoc,← Finset.sum_mul] at q
  exact nonneg_of_mul_nonneg_left q (exp_pos _)

theorem goodForm (m X : Atom → ℝ) (k : Atom → ℕ) (s : ℝ)
    (hk : ∀ i, (k i : ℝ) = 28+s*4*X i) (hm : ∀ i, 0 < m i) (i : Atom) :
    (good m k hm).prob i = m i * exp ((28*log u - log (total m k))+s*4*log u*X i) := by
  rw [show 28*log u - log (total m k)+s*4*log u*X i =
      (k i:ℝ)*log u - log (total m k) by rw [hk];ring,
      Real.exp_sub,Real.exp_nat_mul,Real.exp_log up,Real.exp_log (totPos m k hm),← mul_div_assoc]
  rfl

def dominates (P : Law Atom) (m : Atom → ℝ) (k : Atom → ℕ) :=
  ∀ i, (1-δA)*(m i*u^(k i)) ≤ P.prob i * total m k

theorem grid (i j : Query) (m X : Atom → ℝ) (a b : Atom → ℕ)
    (hm : ∀ r, 0 < m r) (ha : ∀ r, (a r:ℝ) = 28+1*4*X r)
    (hb : ∀ r, (b r:ℝ) = 28+(-1)*4*X r)
    (hp : dominates (singleA true (menu i j)) m a)
    (hq : dominates (singleA false (menu i j)) m b)
    (fa : ∀ z, 1 ≤ z → 0 ≤ poly m X a z) (fb : ∀ z, 1 ≤ z → 0 ≤ poly m X b z) :
    checkA i j := by
  refine Tilt.exponential _ _ (good m a hm) (good m b hm) m X
    (28*log u - log (total m a)) (28*log u - log (total m b)) u rA δA cap
    (by norm_num [rA,w,e]) (by norm_num [δA,w,e]) (by norm_num [δA,w,e]) ?_ ?_ hm ?_ ?_ ?_ ?_
  · intro r
    simp only [good,← mul_div_assoc]
    exact (div_le_iff₀ (totPos m a hm)).mpr (hp r)
  · intro r
    simp only [good,← mul_div_assoc]
    exact (div_le_iff₀ (totPos m b hm)).mpr (hq r)
  · simpa using goodForm m X a 1 ha hm
  · simpa using goodForm m X b (-1) hb hm
  · intro t
    rcases le_total 0 t with h|h
    · simpa only [one_mul] using expo m X a 1 ha fa t h
    · simpa only [neg_one_mul,neg_neg] using expo m X b (-1) hb fb (-t) (neg_nonneg.mpr h)
  · have low := Real.log_nonneg (show 1 ≤ u by norm_num [u,e])
    have hi := Real.log_le_sub_one_of_pos up
    have h : 8*log u ≤ e := by unfold u at *; linarith
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (by norm_num [cap,w] : 0 ≤ cap))
    norm_num [cap,w,rA,e]
end Run
end
end

-- First machine, policy 00
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C00
def m (r : Atom) : ℝ := ![![640160000000000000000,158720000000000000000,639680000000000000000,719999999999999847,719999999999999865],![640180000000000000000,158920000000000000000,639460000000000000000,719999999999999865,719999999999999847]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-15/4,25/4],![-3,0,3,-15/4,25/4]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,13,53],![16,28,40,13,53]] r.1 r.2
def termsa : Terms := [(26,2080071899999999167971240000000083202876),(3,3569253431174999286149313765000000000000000),(3,1644386832560798437500000000000000000000000000),(9,113632136549999977273572690000000000000000),(3,358389915641268750000000000000000000000000000),(9,-6795125855324998640974828935000000000000000),(3,-3982902152741971875000000000000000000000000000),(10,-21759856199999991296057520000000870394248),(2,358054014319143750000000000000000000000000000),(1,-16019948568824996796010286235000000000000000),(11,1641305870508360937500000000000000000000000000),(1,-1315747863449999736850427310000000000000000),(12,1263456144674999747308771065000000000000000),(13,2080071899999999167971240000000083202876)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 0 0)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,43,3],![40,28,16,43,3]] r.1 r.2
def termsb : Terms := [(6,2080071899999999167971240000000083202876),(13,1263456144674999747308771065000000000000000),(12,-1315747863449999736850427310000000000000000),(1,1641305870508360937500000000000000000000000000),(11,-16019948568824996796010286235000000000000000),(1,358054014319143750000000000000000000000000000),(2,-21759856199999991296057520000000870394248),(10,-3982902152741971875000000000000000000000000000),(3,-6795125855324998640974828935000000000000000),(9,358389915641268750000000000000000000000000000),(3,113632136549999977273572690000000000000000),(9,1644386832560798437500000000000000000000000000),(3,3569253431174999286149313765000000000000000),(3,2080071899999999167971240000000083202876)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 0 0)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 0 0 := by
  refine grid 0 0 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C00
end
end

-- First machine, policy 01
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C01
def m (r : Atom) : ℝ := ![![320080000000000000000,79360000000000000000,319840000000000000000,359999999999999937,359999999999999919],![320000000000000000000,79280000000000000000,320000000000000000000,359999999999999919,359999999999999937]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-9/2,11/2],![-3,0,3,-9/2,11/2]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,10,50],![16,28,40,10,50]] r.1 r.2
def termsa : Terms := [(20,520017974999999791992810000000020800719),(6,794975759549999841004848090000000000000000),(6,410981126019975000000000000000000000000000000),(6,-59966812349999988006637530000000000000000),(6,89483350820850000000000000000000000000000000),(6,-2314944719099999537011056180000000000000000),(6,-996070290607125000000000000000000000000000000),(4,-5439964049999997824014380000000217598562),(6,-3237528240449999352494351910000000000000000),(2,89449798758300000000000000000000000000000000),(10,-202742812349999959451437530000000000000000),(2,410672986479900000000000000000000000000000000),(10,564335280899999887132943820000000000000000),(10,520017974999999791992810000000020800719)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 0 1)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,46,6],![40,28,16,46,6]] r.1 r.2
def termsb : Terms := [(12,520017974999999791992810000000020800719),(10,564335280899999887132943820000000000000000),(10,410672986479900000000000000000000000000000000),(2,-202742812349999959451437530000000000000000),(10,89449798758300000000000000000000000000000000),(2,-3237528240449999352494351910000000000000000),(6,-5439964049999997824014380000000217598562),(4,-996070290607125000000000000000000000000000000),(6,-2314944719099999537011056180000000000000000),(6,89483350820850000000000000000000000000000000),(6,-59966812349999988006637530000000000000000),(6,410981126019975000000000000000000000000000000),(6,794975759549999841004848090000000000000000),(6,520017974999999791992810000000020800719)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 0 1)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 0 1 := by
  refine grid 0 1 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C01
end
end

-- First machine, policy 02
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C02
def m (r : Atom) : ℝ := ![![640160000000000000000,158720000000000000000,639680000000000000000,719999999999999901,719999999999999811],![639460000000000000000,158920000000000000000,640180000000000000000,719999999999999811,719999999999999901]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-21/4,19/4],![-3,0,3,-21/4,19/4]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,7,47],![16,28,40,7,47]] r.1 r.2
def termsa : Terms := [(14,2080071899999999167971240000000083202876),(9,2530754059274999493849188145000000000000000),(9,1642537908650685937500000000000000000000000000),(3,-658233063449999868353387310000000000000000),(9,358188374847993750000000000000000000000000000),(3,-11982383683424997603523263315000000000000000),(7,-21759856199999991296057520000000870394248),(2,-3982903014584671875000000000000000000000000000),(7,-10137483940724997972503211855000000000000000),(5,358255555112418750000000000000000000000000000),(7,-372357063449999925528587310000000000000000),(5,1643154101061173437500000000000000000000000000),(7,2991978316574999401604336685000000000000000),(7,2080071899999999167971240000000083202876)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 0 2)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,49,9],![40,28,16,49,9]] r.1 r.2
def termsb : Terms := [(18,2080071899999999167971240000000083202876),(7,2991978316574999401604336685000000000000000),(7,1643154101061173437500000000000000000000000000),(5,-372357063449999925528587310000000000000000),(7,358255555112418750000000000000000000000000000),(5,-10137483940724997972503211855000000000000000),(7,-3982903014584671875000000000000000000000000000),(2,-21759856199999991296057520000000870394248),(7,-11982383683424997603523263315000000000000000),(3,358188374847993750000000000000000000000000000),(9,-658233063449999868353387310000000000000000),(3,1642537908650685937500000000000000000000000000),(9,2530754059274999493849188145000000000000000),(9,2080071899999999167971240000000083202876)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 0 2)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 0 2 := by
  refine grid 0 2 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C02
end
end

-- First machine, policy 10
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C10
def m (r : Atom) : ℝ := ![![639680000000000000000,158720000000000000000,640160000000000000000,719999999999999811,719999999999999901],![640180000000000000000,158920000000000000000,639460000000000000000,719999999999999901,719999999999999811]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-19/4,21/4],![-3,0,3,-19/4,21/4]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,9,49],![16,28,40,9,49]] r.1 r.2
def termsa : Terms := [(18,2080071899999999167971240000000083202876),(7,2991978316574999401604336685000000000000000),(7,1643154101061173437500000000000000000000000000),(5,-372357063449999925528587310000000000000000),(7,358255555112418750000000000000000000000000000),(5,-10137483940724997972503211855000000000000000),(7,-3982903014584671875000000000000000000000000000),(2,-21759856199999991296057520000000870394248),(7,-11982383683424997603523263315000000000000000),(3,358188374847993750000000000000000000000000000),(9,-658233063449999868353387310000000000000000),(3,1642537908650685937500000000000000000000000000),(9,2530754059274999493849188145000000000000000),(9,2080071899999999167971240000000083202876)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 1 0)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,47,7],![40,28,16,47,7]] r.1 r.2
def termsb : Terms := [(14,2080071899999999167971240000000083202876),(9,2530754059274999493849188145000000000000000),(9,1642537908650685937500000000000000000000000000),(3,-658233063449999868353387310000000000000000),(9,358188374847993750000000000000000000000000000),(3,-11982383683424997603523263315000000000000000),(7,-21759856199999991296057520000000870394248),(2,-3982903014584671875000000000000000000000000000),(7,-10137483940724997972503211855000000000000000),(5,358255555112418750000000000000000000000000000),(7,-372357063449999925528587310000000000000000),(5,1643154101061173437500000000000000000000000000),(7,2991978316574999401604336685000000000000000),(7,2080071899999999167971240000000083202876)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 1 0)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 1 0 := by
  refine grid 1 0 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C10
end
end

-- First machine, policy 11
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C11
def m (r : Atom) : ℝ := ![![319840000000000000000,79360000000000000000,320080000000000000000,359999999999999919,359999999999999937],![320000000000000000000,79280000000000000000,320000000000000000000,359999999999999937,359999999999999919]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-11/2,9/2],![-3,0,3,-11/2,9/2]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,6,46],![16,28,40,6,46]] r.1 r.2
def termsa : Terms := [(12,520017974999999791992810000000020800719),(10,564335280899999887132943820000000000000000),(10,410672986479900000000000000000000000000000000),(2,-202742812349999959451437530000000000000000),(10,89449798758300000000000000000000000000000000),(2,-3237528240449999352494351910000000000000000),(6,-5439964049999997824014380000000217598562),(4,-996070290607125000000000000000000000000000000),(6,-2314944719099999537011056180000000000000000),(6,89483350820850000000000000000000000000000000),(6,-59966812349999988006637530000000000000000),(6,410981126019975000000000000000000000000000000),(6,794975759549999841004848090000000000000000),(6,520017974999999791992810000000020800719)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 1 1)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,50,10],![40,28,16,50,10]] r.1 r.2
def termsb : Terms := [(20,520017974999999791992810000000020800719),(6,794975759549999841004848090000000000000000),(6,410981126019975000000000000000000000000000000),(6,-59966812349999988006637530000000000000000),(6,89483350820850000000000000000000000000000000),(6,-2314944719099999537011056180000000000000000),(6,-996070290607125000000000000000000000000000000),(4,-5439964049999997824014380000000217598562),(6,-3237528240449999352494351910000000000000000),(2,89449798758300000000000000000000000000000000),(10,-202742812349999959451437530000000000000000),(2,410672986479900000000000000000000000000000000),(10,564335280899999887132943820000000000000000),(10,520017974999999791992810000000020800719)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 1 1)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 1 1 := by
  refine grid 1 1 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C11
end
end

-- First machine, policy 12
section
open Boundless.Problems.Curated.ApproxZcdpConcurrentComposition Interleave Real
noncomputable section
namespace Run.C12
def m (r : Atom) : ℝ := ![![639680000000000000000,158720000000000000000,640160000000000000000,719999999999999865,719999999999999847],![639460000000000000000,158920000000000000000,640180000000000000000,719999999999999847,719999999999999865]] r.1 r.2
def X (r : Atom) : ℝ := ![![-3,0,3,-25/4,15/4],![-3,0,3,-25/4,15/4]] r.1 r.2

def a (r : Atom) : ℕ := ![![16,28,40,3,43],![16,28,40,3,43]] r.1 r.2
def termsa : Terms := [(6,2080071899999999167971240000000083202876),(13,1263456144674999747308771065000000000000000),(12,-1315747863449999736850427310000000000000000),(1,1641305870508360937500000000000000000000000000),(11,-16019948568824996796010286235000000000000000),(1,358054014319143750000000000000000000000000000),(2,-21759856199999991296057520000000870394248),(10,-3982902152741971875000000000000000000000000000),(3,-6795125855324998640974828935000000000000000),(9,358389915641268750000000000000000000000000000),(3,113632136549999977273572690000000000000000),(9,1644386832560798437500000000000000000000000000),(3,3569253431174999286149313765000000000000000),(3,2080071899999999167971240000000083202876)]
theorem oka : valid termsa := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signa (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X a z := by
  have eq : poly m X a z * 125 = valAt z termsa := by
    norm_num [poly,m,X,a,cap,w,termsa,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz oka

set_option maxHeartbeats 4000000 in
theorem doma : dominates (singleA true (menu 1 2)) m a := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,a,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,a]

def b (r : Atom) : ℕ := ![![40,28,16,53,13],![40,28,16,53,13]] r.1 r.2
def termsb : Terms := [(26,2080071899999999167971240000000083202876),(3,3569253431174999286149313765000000000000000),(3,1644386832560798437500000000000000000000000000),(9,113632136549999977273572690000000000000000),(3,358389915641268750000000000000000000000000000),(9,-6795125855324998640974828935000000000000000),(3,-3982902152741971875000000000000000000000000000),(10,-21759856199999991296057520000000870394248),(2,358054014319143750000000000000000000000000000),(1,-16019948568824996796010286235000000000000000),(11,1641305870508360937500000000000000000000000000),(1,-1315747863449999736850427310000000000000000),(12,1263456144674999747308771065000000000000000),(13,2080071899999999167971240000000083202876)]
theorem okb : valid termsb := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem signb (z : ℝ) (hz : 1 ≤ z) : 0 ≤ poly m X b z := by
  have eq : poly m X b z * 125 = valAt z termsb := by
    norm_num [poly,m,X,b,cap,w,termsb,valAt,Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 125)
  rw [eq]
  exact certified _ _ hz okb

set_option maxHeartbeats 4000000 in
theorem domb : dominates (singleA false (menu 1 2)) m b := by
  unfold dominates total
  rintro ⟨r,s⟩
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,m,b,u,e]
  fin_cases r <;> fin_cases s <;>
    norm_num [singleA,finalA,pick,menu,x,q,v,sign,e,w,δA,m,b]

theorem checked : checkA 1 2 := by
  refine grid 1 2 m X a b ?_ ?_ ?_ doma domb signa signb
  all_goals rintro ⟨r,s⟩; fin_cases r <;> fin_cases s <;> norm_num [m,X,a,b]
end Run.C12
end
end

theorem BR.solution : ¬ (Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Goal) := by
  exact Run.six Run.C00.checked Run.C01.checked Run.C02.checked
    Run.C10.checked Run.C11.checked Run.C12.checked

theorem BR.disproof : ¬ (Boundless.Problems.Curated.ApproxZcdpConcurrentComposition.Goal) := by
  exact BR.solution

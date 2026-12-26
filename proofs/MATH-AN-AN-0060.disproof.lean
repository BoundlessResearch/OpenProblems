import Boundless.Problems.Curated.MaxFilterBilipschitz
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A separating max filter bank which is not bilipschitz

Consider simultaneous rotation of two planes, fixing the fifth coordinate.
The first three filters measure the lengths of the two vectors and their sum.
Three mixed filters recover the missing orientation and the fifth coordinate,
but the first-order variation of all three lengths can be cancelled by a
single change in the fifth coordinate.
-/
namespace BR.MF
open Boundless.Problems.Curated.MaxFilterBilipschitz
open scoped Matrix
noncomputable section

abbrev Vec := Fin 5 → ℝ
abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

def rot (a b : ℝ) : Mat :=
  !![a, -b, 0, 0, 0;
     b, a, 0, 0, 0;
     0, 0, a, -b, 0;
     0, 0, b, a, 0;
     0, 0, 0, 0, 1]

theorem rot_one : rot 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]

theorem rot_trans (a b : ℝ) : (rot a b)ᵀ = rot a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot]

theorem rot_mul (a b c d : ℝ) : rot a b * rot c d = rot (a*c-b*d) (b*c+a*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem action (a b : ℝ) (x : Vec) :
    rot a b *ᵥ x = ![a*x 0-b*x 1, b*x 0+a*x 1, a*x 2-b*x 3, b*x 2+a*x 3, x 4] := by
  funext i
  fin_cases i <;> norm_num [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

def circle : Set Mat := {M | ∃ a b : ℝ, a^2+b^2 = 1 ∧ M = rot a b}

theorem closed_circle : IsClosed circle := by
  have he : circle = {M : Mat | M 0 0 ^ 2 + M 1 0 ^ 2 = 1} ∩
      {M : Mat | M = rot (M 0 0) (M 1 0)} := by
    ext M
    constructor
    · rintro ⟨a,b,h,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,e⟩
      exact ⟨_,_,h,e⟩
  have ha : Continuous (fun M : Mat => M 0 0) := by fun_prop
  have hb : Continuous (fun M : Mat => M 1 0) := by fun_prop
  rw [he]
  refine (isClosed_eq ((ha.pow 2).add (hb.pow 2)) continuous_const).inter ?_
  apply isClosed_eq continuous_id
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

def group : OrthGroup 5 where
  carrier := circle
  orth := by
    rintro _ ⟨a,b,h,rfl⟩
    rw [rot_trans, rot_mul, show a*a - -b*b = 1 by linarith,
      show -b*a + a*b = 0 by ring, rot_one]
  one_mem := ⟨1,0,by norm_num,rot_one.symm⟩
  mul_mem := by
    rintro _ _ ⟨a,b,h,rfl⟩ ⟨c,d,k,rfl⟩
    refine ⟨_,_,?_,rot_mul a b c d⟩
    linarith only [congrArg (fun z => z*(c^2+d^2)) h, k]
  transpose_mem := by
    rintro _ ⟨a,b,h,rfl⟩
    exact ⟨_,_,by simpa using h,rot_trans a b⟩
  closed := closed_circle

theorem infinite : group.carrier.Infinite := by
  apply Set.Infinite.of_image (fun M : Mat => M 0 0)
  apply Set.Infinite.mono _ (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num))
  rintro x ⟨hl,hu⟩
  have hx : 0 ≤ 1-x^2 := by nlinarith
  exact ⟨rot x (Real.sqrt (1-x^2)), ⟨_,_,by rw [Real.sq_sqrt hx]; ring,rfl⟩,rfl⟩

/-! ## Evaluation of the max filter by maximizing over the unit circle -/

def A (x z : Vec) := x 0*z 0 + x 1*z 1 + x 2*z 2 + x 3*z 3
def B (x z : Vec) := x 0*z 1 - x 1*z 0 + x 2*z 3 - x 3*z 2
def radius (x z : Vec) := Real.sqrt ((A x z)^2 + (B x z)^2)

theorem radius_nonneg (x z : Vec) : 0 ≤ radius x z := Real.sqrt_nonneg _

theorem radius_sq (x z : Vec) : (radius x z)^2 = (A x z)^2 + (B x z)^2 :=
  Real.sq_sqrt (by positivity)

theorem pairing (a b : ℝ) (x z : Vec) :
    dot (rot a b *ᵥ x) z = a * A x z + b * B x z + x 4*z 4 := by
  rw [action, dot, Fin.sum_univ_five]
  simp [A,B]
  ring

private theorem attain (u v r : ℝ) (hr : r^2 = u^2 + v^2) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ r = a*u + b*v := by
  by_cases h : r = 0
  · refine ⟨1,0,by norm_num,?_⟩
    have : u = 0 := by nlinarith [sq_nonneg v]
    simp [this,h]
  · refine ⟨u/r,v/r,?_,?_⟩ <;> field_simp <;> linarith

theorem value (x z : Vec) : maxFilter group x z = radius x z + x 4*z 4 := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨a,b,h,e⟩ := attain _ _ _ (radius_sq x z)
    exact ⟨rot a b,⟨a,b,h,rfl⟩,by rw [pairing, ← e]⟩
  · rintro _ ⟨_,⟨a,b,h,rfl⟩,rfl⟩
    rw [pairing]
    apply add_le_add_left
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg (a * B x z - b * A x z),
      congrArg (fun t => t * ((A x z)^2 + (B x z)^2)) h]

/-! ## The six templates and the orbit invariants -/

def X (x : Vec) := x 0^2 + x 1^2
def Y (x : Vec) := x 2^2 + x 3^2
def R (x : Vec) := x 0*x 2 + x 1*x 3
def S (x : Vec) := x 0*x 3 - x 1*x 2

theorem gram (x : Vec) : (R x)^2 + (S x)^2 = X x * Y x := by
  unfold R S X Y
  ring

def first : Vec := ![1,0,0,0,0]
def second : Vec := ![0,0,1,0,0]
def both : Vec := ![1,0,1,0,0]
def mix (a b : ℝ) : Vec := ![a,0,0,b,1]

def Z : Fin 6 → Vec :=
  ![first, second, both, mix (5/4) (5/3), mix (5/3) (5/4), mix (13/12) (13/5)]

theorem first_sq (x : Vec) : (maxFilter group x first)^2 = X x := by
  rw [value, show first 4 = 0 from rfl, mul_zero, add_zero, radius_sq]
  simp [A,B,first,X]

theorem second_sq (x : Vec) : (maxFilter group x second)^2 = Y x := by
  rw [value, show second 4 = 0 from rfl, mul_zero, add_zero, radius_sq]
  simp [A,B,second,Y]

theorem both_sq (x : Vec) : (maxFilter group x both)^2 = X x + Y x + 2 * R x := by
  rw [value, show both 4 = 0 from rfl, mul_zero, add_zero, radius_sq]
  simp [A,B,both,X,Y,R]
  ring

theorem mix_sq (x : Vec) (a b : ℝ) :
    (radius x (mix a b))^2 = a^2*X x + b^2*Y x + 2*a*b*S x := by
  rw [radius_sq]
  simp [A,B,mix,X,Y,S]
  ring

/-! ## Reconstructing an orbit from two lengths, a dot product, an oriented
area and the last coordinate. Zero vectors are allowed. -/

private theorem turn (x y u v : ℝ) (h : x^2+y^2 = u^2+v^2) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ a*x-b*y = u ∧ b*x+a*y = v := by
  by_cases hz : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    exact ⟨1,0,by norm_num,by simp [hx,hu],by simp [hy,hv]⟩
  · refine ⟨(x*u+y*v)/(x^2+y^2), (x*v-y*u)/(x^2+y^2), ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hz)]
      linear_combination -(x^2+y^2) * h
    · field_simp; ring
    · field_simp; ring

private theorem recover (u v e f g h : ℝ) (hn : u^2+v^2 ≠ 0)
    (hr : u*e + v*f = u*g + v*h) (hs : u*f - v*e = u*h - v*g) :
    e = g ∧ f = h := by
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination u * hr - v * hs
  · apply mul_left_cancel₀ hn
    linear_combination v * hr + u * hs

theorem same_orbit (x y : Vec) (hx : X x = X y) (hy : Y x = Y y)
    (hr : R x = R y) (hs : S x = S y) (ht : x 4 = y 4) :
    ∃ M ∈ group.carrier, M *ᵥ x = y := by
  by_cases hz : X y = 0
  · unfold X at hx hz
    have ex : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have fx : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    have ey : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
    have fy : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
    obtain ⟨a,b,h,h₂,h₃⟩ := turn (x 2) (x 3) (y 2) (y 3) hy
    refine ⟨rot a b, ⟨a,b,h,rfl⟩, ?_⟩
    rw [action]
    funext i
    fin_cases i <;> simp [ex,fx,ey,fy,ht,h₂,h₃]
  · obtain ⟨a,b,h,h₀,h₁⟩ := turn (x 0) (x 1) (y 0) (y 1) hx
    have hr' : y 0*(a*x 2-b*x 3) + y 1*(b*x 2+a*x 3) = R y := by
      rw [← hr, ← h₀, ← h₁]
      unfold R
      linear_combination (x 0*x 2 + x 1*x 3)*h
    have hs' : y 0*(b*x 2+a*x 3) - y 1*(a*x 2-b*x 3) = S y := by
      rw [← hs, ← h₀, ← h₁]
      unfold S
      linear_combination (x 0*x 3 - x 1*x 2)*h
    obtain ⟨h₂,h₃⟩ := recover (y 0) (y 1) (a*x 2-b*x 3) (b*x 2+a*x 3) (y 2) (y 3) hz hr' hs'
    refine ⟨rot a b, ⟨a,b,h,rfl⟩, ?_⟩
    rw [action]
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂,h₃,ht]

/-! ## Separation

Equal bank outputs force equal X,Y,R and hence equal or opposite S. In the
opposite case each mixed measurement gives a common secant equation. The
three distinct ratios rule out any nonzero displacement of coordinate 4.
-/

private theorem shift (x y : Vec) (a b : ℝ)
    (he : maxFilter group x (mix a b) = maxFilter group y (mix a b)) :
    radius x (mix a b) - radius y (mix a b) = y 4 - x 4 := by
  rw [value, value, show mix a b 4 = 1 from rfl] at he
  linarith only [he]

private theorem secant (x y : Vec) (hx : X x = X y) (hy : Y x = Y y)
    (hs : S x = -S y) (a b : ℝ)
    (he : maxFilter group x (mix a b) = maxFilter group y (mix a b)) :
    (y 4-x 4)^2 * (4*(a^2*X x + b^2*Y x) - (y 4-x 4)^2) = (4*a*b*S x)^2 := by
  let u := radius x (mix a b)
  let v := radius y (mix a b)
  have hu : u^2 = a^2*X x + b^2*Y x + 2*a*b*S x := mix_sq x a b
  have hv : v^2 = a^2*X x + b^2*Y x + 2*a*b*S y := by rw [hx, hy]; exact mix_sq y a b
  have h₁ : u^2 - v^2 = 4*a*b*S x := by
    rw [hu, hv, hs]
    ring
  have h₂ : 2*(u^2+v^2) = 4*(a^2*X x + b^2*Y x) := by
    rw [hu, hv, hs]
    ring
  have h₃ : u-v = y 4-x 4 := shift x y a b he
  rw [← h₃, ← h₁, ← h₂]
  ring

theorem separates (x y : Vec) (he : bank group Z x = bank group Z y) :
    ∃ M ∈ group.carrier, M *ᵥ x = y := by
  have e₀ : maxFilter group x first = maxFilter group y first := congrFun he 0
  have e₁ : maxFilter group x second = maxFilter group y second := congrFun he 1
  have e₂ : maxFilter group x both = maxFilter group y both := congrFun he 2
  have e₃ : maxFilter group x (mix (5/4) (5/3)) = maxFilter group y (mix (5/4) (5/3)) := congrFun he 3
  have e₄ : maxFilter group x (mix (5/3) (5/4)) = maxFilter group y (mix (5/3) (5/4)) := congrFun he 4
  have e₅ : maxFilter group x (mix (13/12) (13/5)) = maxFilter group y (mix (13/12) (13/5)) := congrFun he 5
  have hx : X x = X y := by rw [← first_sq, e₀, first_sq]
  have hy : Y x = Y y := by rw [← second_sq, e₁, second_sq]
  have hr : R x = R y := by
    have hb := both_sq x
    rw [e₂, both_sq, hx, hy] at hb
    linarith only [hb]
  have hs : (S x)^2 = (S y)^2 := by
    have hg := gram x
    rw [hx, hy, hr] at hg
    linarith only [hg, gram y]
  have ht : x 4 = y 4 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · have hradius : radius x (mix (5/4) (5/3)) = radius y (mix (5/4) (5/3)) := by
        have hh := mix_sq x (5/4) (5/3)
        rw [hx, hy, h, ← mix_sq] at hh
        nlinarith only [hh, radius_nonneg x (mix (5/4) (5/3)), radius_nonneg y (mix (5/4) (5/3))]
      linarith only [shift x y _ _ e₃, hradius]
    · have h₃ := secant x y hx hy h _ _ e₃
      have h₄ := secant x y hx hy h _ _ e₄
      have h₅ := secant x y hx hy h _ _ e₅
      have hzero : (y 4-x 4)^4 = 0 := by linarith only [h₃,h₄,h₅]
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)).symm
  have hxy := shift x y _ _ e₃
  rw [ht, sub_self, sub_eq_zero] at hxy
  have hmix := mix_sq x (5/4) (5/3)
  rw [hxy, mix_sq, hx, hy] at hmix
  have hS : S x = S y := by linarith only [hmix]
  exact same_orbit x y hx hy hr hS ht

/-! ## Failure of the lower bound

Take the inputs (t,0,t,0,0) and (t,0,t,1,-1). Their last coordinates alone
force orbit distance at least one. For each template the two filter values
have the form k*t and sqrt((k*t+z₄)^2+c)-z₄ with k ≥ 1 and 0 ≤ c ≤ 6.
Thus the output distance is at most sqrt(216)/t for all t > 0.
-/

def p (t : ℝ) : Vec := ![t,0,t,0,0]
def q (t : ℝ) : Vec := ![t,0,t,1,-1]

theorem apart (t : ℝ) : 1 ≤ orbitDist group (p t) (q t) := by
  apply le_csInf
  · exact ⟨_,1,group.one_mem,rfl⟩
  · rintro _ ⟨_,⟨a,b,_,rfl⟩,rfl⟩
    rw [action,dist2]
    apply Real.le_sqrt_of_sq_le
    rw [Fin.sum_univ_five]
    simp [p,q]
    nlinarith [sq_nonneg (a*t-t), sq_nonneg (b*t), sq_nonneg (b*t-1)]

private theorem flat (t : ℝ) (ht : 0 < t) (z : Vec) (k c : ℝ) (hk : 1 ≤ k)
    (hc : 0 ≤ c) (hu : c ≤ 6) (hz : 0 ≤ z 4)
    (e₁ : (A (p t) z)^2 + (B (p t) z)^2 = (k*t)^2)
    (e₂ : (A (q t) z)^2 + (B (q t) z)^2 = (k*t+z 4)^2 + c) :
    t^2 * (maxFilter group (p t) z - maxFilter group (q t) z)^2 ≤ 36 := by
  have hkt : t ≤ k*t := by linarith only [mul_le_mul_of_nonneg_right hk ht.le]
  have ep : radius (p t) z = k*t := by
    unfold radius
    rw [e₁, Real.sqrt_sq (ht.le.trans hkt)]
  let r := radius (q t) z
  have hr : 0 ≤ r := radius_nonneg _ _
  have er : r^2 = (k*t + z 4)^2 + c := (radius_sq _ _).trans e₂
  have hd : 0 ≤ r - (k*t + z 4) := by
    nlinarith only [hr, er, hc, hz, ht, hkt]
  have hb : t ≤ r + (k*t + z 4) := by linarith only [hkt,hr,hz]
  have hu' : t * (r - (k*t + z 4)) ≤ 6 := by
    linarith only [mul_le_mul_of_nonneg_right hb hd, er, hu]
  have hs := sq_le_sq' (a := t * (r - (k*t + z 4))) (b := (6:ℝ))
    (by linarith only [mul_nonneg ht.le hd]) hu'
  rw [value, value, ep, show p t 4 = 0 from rfl, show q t 4 = -1 from rfl]
  unfold r at hs
  linarith only [hs]

theorem all_flat (t : ℝ) (ht : 0 < t) (i : Fin 6) :
    t^2 * (bank group Z (p t) i - bank group Z (q t) i)^2 ≤ 36 := by
  unfold bank
  fin_cases i
  · apply flat t ht _ 1 0 <;> norm_num [Z,first,A,B,p,q]
  · apply flat t ht _ 1 1 <;> norm_num [Z,second,A,B,p,q]
  · apply flat t ht _ 2 1 <;> norm_num [Z,both,A,B,p,q] <;> ring
  · apply flat t ht _ (25/12) (16/9) <;> norm_num [Z,mix,A,B,p,q] <;> ring
  · apply flat t ht _ (25/12) (9/16) <;> norm_num [Z,mix,A,B,p,q] <;> ring
  · apply flat t ht _ (169/60) (144/25) <;> norm_num [Z,mix,A,B,p,q] <;> ring

theorem collapse (t : ℝ) (ht : 0 < t) :
    (t * dist2 (bank group Z (p t)) (bank group Z (q t)))^2 ≤ 216 := by
  rw [mul_pow, dist2, Real.sq_sqrt (by positivity), Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 6, (36:ℝ) := Finset.sum_le_sum (fun i _ => all_flat t ht i)
    _ = 216 := by norm_num

theorem no_lower (α : ℝ) (hα : 0 < α)
    (h : ∀ x y : Vec, α * orbitDist group x y ≤ dist2 (bank group Z x) (bank group Z y)) : False := by
  let t := 20/α
  have ht : 0 < t := by unfold t; positivity
  have h20 : t*α = 20 := div_mul_cancel₀ _ hα.ne'
  have hl : α ≤ dist2 (bank group Z (p t)) (bank group Z (q t)) := by
    linarith only [mul_le_mul_of_nonneg_left (apart t) hα.le, h (p t) (q t)]
  have hl' := mul_le_mul_of_nonneg_left hl ht.le
  rw [h20] at hl'
  nlinarith only [hl', collapse t ht]

end
end BR.MF

open BR.MF in
theorem BR.solution : ¬ Boundless.Problems.Curated.MaxFilterBilipschitz.Goal := by
  intro h
  obtain ⟨α,_,hα,_,hb⟩ := h 5 6 (by decide) (by decide) group infinite Z separates
  exact no_lower α hα (fun x y => (hb x y).1)

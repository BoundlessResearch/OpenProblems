import Boundless.Problems.Curated.LdpEntropyMinimaxRate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-
Attaining the non-interactive LDP Shannon entropy rate, CS-C-PRIV-0155.
Y. Issartel, arXiv:2611.25063, Corollary 3 and Section 4.5.
For approximation-based entropy estimation see Wu and Yang, arXiv:1407.0381.
Independent users send biased sign vectors. The coordinate pairs have exact
rank-one correlations, allowing a variance bound by orthogonal expansion.
We rescale entropy and remove its linear term using the known total mass.
A pilot selects a dyadic polynomial or a cubic about the pilot. Independent
batches realize powers by products. The proof includes the approximation,
all moment and tail bounds, and an explicit sample allocation.
-/

-- Signs
section
open MeasureTheory Boundless.Problems.Curated.LdpEntropyMinimaxRate
open scoped ENNReal
noncomputable section
namespace Signs
variable {n S : ℕ}
abbrev Out (S : ℕ) := Fin S → Bool
def sig (z : Out S) (x : Fin S) : ℝ := if z x then 1 else -1

def flip (x : Fin S) (z : Out S) : Out S := fun i => if i = x then !(z i) else z i

theorem inv (x : Fin S) : Function.Involutive (flip x) := by
  intro z
  funext i
  by_cases h : i = x <;> simp [flip,h]

theorem cancel (x : Fin S) (f : Out S → ℝ) (h : ∀ z, f (flip x z) = -f z) :
    ∑ z, f z = 0 := by
  have e := Equiv.sum_comp (Function.Involutive.toPerm _ (inv x)) f
  change ∑ z, f (flip x z) = ∑ z, f z at e
  simp_rw [h, Finset.sum_neg_distrib] at e
  linarith

theorem zero (x : Fin S) : ∑ z : Out S, sig z x = 0 := by
  apply cancel x
  intro z
  cases e : z x <;> simp [sig,flip,e]

theorem orth (x y : Fin S) (h : y ≠ x) : ∑ z : Out S, sig z x * sig z y = 0 := by
  apply cancel x
  intro z
  cases e : z x <;> simp [sig,flip,h,e] <;> split <;> simp

def mass (a : ℝ) (x : Fin S) (z : Out S) :=
  (1 + a / 4 * sig z x) * (Fintype.card (Out S) : ℝ)⁻¹

theorem norm (a : ℝ) (x : Fin S) : ∑ z : Out S, mass a x z = 1 := by
  simp only [mass, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, zero]
  simp

variable {a : ℝ}

theorem nn (ha : 0 < a) (ha' : a < 1) (x : Fin S) (z : Out S) : 0 ≤ mass a x z := by
  apply mul_nonneg _ (by positivity)
  unfold sig
  split <;> linarith

theorem priv (ha : 0 < a) (ha' : a < 1) (x y : Fin S) (z : Out S) :
    mass a x z ≤ Real.exp a * mass a y z := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (nn ha ha' y z))
  unfold mass
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold sig
  split <;> split <;> nlinarith

def mech (n S : ℕ) (ha : 0 < a) (ha' : a < 1) : Mechanism n S a where
  Z _ := Out S
  measZ _ := ⊤
  K _ x := @Measure.sum (Out S) (Out S) ⊤
    (fun z => ENNReal.ofReal (mass a x z) • @Measure.dirac _ ⊤ z)
  isProb := by
    intro i x
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => nn ha ha' x z), norm, ENNReal.ofReal_one]
  ldp := by
    intro i x y A h
    rw [Measure.sum_apply _ h, Measure.sum_apply _ h, tsum_fintype, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    simp only [smul_apply, smul_eq_mul, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (priv ha ha' x y z)) _

theorem mean (x y : Fin S) (a : ℝ) :
    ∑ z : Out S, mass a x z * sig z y = if y = x then a/4 else 0 := by
  simp_rw [mass, mul_right_comm _ (Fintype.card (Out S) : ℝ)⁻¹ (sig _ y),
    ← Finset.sum_mul, add_mul, one_mul, mul_assoc (a / 4), Finset.sum_add_distrib,
    zero, zero_add, ← Finset.mul_sum]
  by_cases h : y = x
  · subst y
    have e : ∀ z : Out S, sig z x * sig z x = 1 := by
      intro z
      unfold sig
      split <;> simp
    simp_rw [e]
    simp
  · rw [orth x y h, ite_eq_right h]
    ring

theorem pair (x y w : Fin S) (h : y ≠ w) (a : ℝ) :
    ∑ z : Out S, mass a x z * (sig z y * sig z w) = 0 := by
  by_cases k : x = y
  · subst x
    apply cancel w
    intro z
    have t : sig (flip w z) w = -sig z w := by cases e : z w <;> simp [sig,flip,e]
    have u : sig (flip w z) y = sig z y := by simp [sig,flip,h]
    simp only [mass,t,u]
    ring
  · apply cancel y
    intro z
    have t : sig (flip y z) y = -sig z y := by cases e : z y <;> simp [sig,flip,e]
    have u : sig (flip y z) w = sig z w := by simp [sig,flip,Ne.symm h]
    have v : sig (flip y z) x = sig z x := by simp [sig,flip,k]
    simp only [mass,t,u,v]
    ring

theorem rescale (p : Fin S → ℝ) (hp : ∑ j, p j = 1) {L : ℝ} (hl : 0 < L) :
    entropy p = L * ∑ j, Real.negMulLog (p j / L) - Real.log L := by
  have term (x : ℝ) : L * Real.negMulLog (x / L) = Real.negMulLog x + x * Real.log L := by
    by_cases hx : x = 0
    · simp [hx]
    simp only [Real.negMulLog_eq_neg,Real.log_div hx hl.ne']
    field_simp
    ring
  rw [Finset.mul_sum]
  simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, add_sub_cancel_right]
  rfl

theorem tensor {ι : Type} [Fintype ι] (u v : ι → ℝ) (d : ι → ℕ)
    (hd : ∀ i, 1 ≤ d i) {r b V : ℝ} (hr : |r| ≤ b) (hb : b ≤ 1)
    (hu : ∑ i, (u i)^2 ≤ V) (hv : ∑ i, (v i)^2 ≤ V) :
    ∑ i, u i * v i * r ^ d i ≤ b * V := by
  have h0 := (abs_nonneg r).trans hr
  calc
    _ ≤ ∑ i, b * ((u i ^ 2 + v i ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hpow : |r| ^ d i ≤ b := by
        have hle := pow_le_pow_of_le_one (abs_nonneg r) (hr.trans hb) (hd i)
        exact hle.trans ((pow_one _).le.trans hr)
      apply (le_abs_self _).trans
      rw [abs_mul, abs_pow, mul_comm]
      apply mul_le_mul hpow _ (abs_nonneg _) h0
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u i + v i)],by nlinarith [sq_nonneg (u i - v i)]⟩
    _ ≤ b * V := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem aggregate (p : Fin S → ℝ) (hp : ∑ i, p i = 1) (C : Fin S → Fin S → ℝ)
    {V : ℝ} (hn : 0 ≤ V) (diag : ∀ i, C i i ≤ V)
    (off : ∀ i j, i ≠ j → C i j ≤ p i * p j * V) :
    ∑ i, ∑ j, C i j ≤ ((S : ℝ) + 1) * V := by
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then V else 0) + p i * p j * V) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp only [ite_true]
        exact (diag i).trans (le_add_of_nonneg_right (mul_nonneg (mul_self_nonneg _) hn))
      · simpa [h] using off i j h
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp]
      simp [hp]
      ring
end Signs
end
end

-- Bits
section
noncomputable section
namespace Bits
abbrev Obs (n : ℕ) := (Fin n → Bool) → ℝ

def sub {n : ℕ} (f : Obs (n+1)) (a : Bool) : Obs n := fun w => f (Fin.cons a w)
def avg (p a b : ℝ) := p*a+(1-p)*b
def joint (p q r a b c d : ℝ) :=
  (p*q+r)*a + (p*(1-q)-r)*b + ((1-p)*q-r)*c + ((1-p)*(1-q)+r)*d

def mean (p : ℝ) : (n : ℕ) → Obs n → ℝ
  | 0,f => f Fin.elim0
  | n+1,f => avg p (mean p n (sub f true)) (mean p n (sub f false))

def prod (p q r : ℝ) : (n : ℕ) → Obs n → Obs n → ℝ
  | 0,f,g => f Fin.elim0 * g Fin.elim0
  | n+1,f,g => joint p q r
      (prod p q r n (sub f true) (sub g true))
      (prod p q r n (sub f true) (sub g false))
      (prod p q r n (sub f false) (sub g true))
      (prod p q r n (sub f false) (sub g false))

def variance (p : ℝ) (n : ℕ) (f : Obs n) :=
  mean p n (fun w => (f w)^2) - (mean p n f)^2

theorem total (p : ℝ) (n : ℕ) (f : Obs (n+1)) :
    variance p (n+1) f = avg p (variance p n (sub f true)) (variance p n (sub f false)) +
    p*(1-p)*(mean p n (sub f true) - mean p n (sub f false))^2 := by
  simp only [variance,mean,avg]
  unfold sub
  ring

structure Coupling (p q r b : ℝ) : Prop where
  aa : 0 ≤ p*q+r
  ab : 0 ≤ p*(1-q)-r
  ba : 0 ≤ (1-p)*q-r
  bb : 0 ≤ (1-p)*(1-q)+r
  base : ∀ x y, 2*r*x*y ≤ b*(p*(1-p)*x^2+q*(1-q)*y^2)

variable {p q r b : ℝ}

theorem mix (h : Coupling p q r b) {A B C D a a' c c' x x' y y' : ℝ}
    (ha : 2*(A-a*c) ≤ b*(x+y)) (hb : 2*(B-a*c') ≤ b*(x+y'))
    (hc : 2*(C-a'*c) ≤ b*(x'+y)) (hd : 2*(D-a'*c') ≤ b*(x'+y')) :
    2*(joint p q r A B C D - avg p a a' * avg q c c') ≤
      b*((avg p x x' + p*(1-p)*(a-a')^2) + (avg q y y' + q*(1-q)*(c-c')^2)) := by
  unfold joint avg
  linarith only [mul_le_mul_of_nonneg_left ha h.aa, mul_le_mul_of_nonneg_left hb h.ab,
    mul_le_mul_of_nonneg_left hc h.ba, mul_le_mul_of_nonneg_left hd h.bb,
    h.base (a-a') (c-c')]

theorem tensorize (h : Coupling p q r b) (n : ℕ) (f g : Obs n) :
    2*(prod p q r n f g - mean p n f * mean q n g) ≤
      b*(variance p n f + variance q n g) := by
  induction n with
  | zero => simp [variance,mean,prod]
  | succ n ih =>
    rw [total,total,prod,mean,mean]
    exact mix h (ih _ _) (ih _ _) (ih _ _) (ih _ _)

def rate (h p : ℝ) := (1+h*p)/2
def corr (h p q : ℝ) := -h^2*p*q/4

theorem channel {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : Coupling (rate h p) (rate h q) (corr h p q) (p*q) := by
  have a : 0 ≤ h*p := mul_nonneg hh hp
  have a' : h*p ≤ 1/4 := by nlinarith
  have c : 0 ≤ h*q := mul_nonneg hh hq
  have c' : h*q ≤ 1/4 := by nlinarith
  unfold rate corr
  constructor
  · linarith
  · linarith
  · linarith
  · linarith
  · intro x y
    have i : h^2/4 ≤ (1+h*p)/2*(1-(1+h*p)/2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr a') a]
    have j : h^2/4 ≤ (1+h*q)/2*(1-(1+h*q)/2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr c') c]
    have e : -(h^2/2)*x*y ≤ (1+h*p)/2*(1-(1+h*p)/2)*x^2 +
        (1+h*q)/2*(1-(1+h*q)/2)*y^2 := by
      linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg x),
        mul_le_mul_of_nonneg_right j (sq_nonneg y),sq_nonneg (h*(x+y))]
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg hp hq)]

theorem bound {h V : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (f g : Obs n)
    (hf : variance (rate h p) n f ≤ V) (hg : variance (rate h q) n g ≤ V) :
    prod (rate h p) (rate h q) (corr h p q) n f g -
    mean (rate h p) n f * mean (rate h q) n g ≤ p*q*V := by
  linarith only [tensorize (channel hh hh' hp hp' hq hq') n f g,
    mul_le_mul_of_nonneg_left (add_le_add hf hg) (mul_nonneg hp hq)]

open Signs
variable {S : ℕ}

def row (a : ℝ) (p : Fin S → ℝ) (z : Out S) := ∑ x, p x * mass a x z

theorem unit (a : ℝ) (p : Fin S → ℝ) (hp : ∑ x, p x = 1) :
    ∑ z, row a p z = 1 := by
  unfold row
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Signs.norm, mul_one]
  exact hp

theorem one (a : ℝ) (p : Fin S → ℝ) (i : Fin S) :
    ∑ z, row a p z * sig z i = p i * (a/4) := by
  unfold row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum, Signs.mean]
  simp

theorem two (a : ℝ) (p : Fin S → ℝ) (i j : Fin S) (h : i ≠ j) :
    ∑ z, row a p z * (sig z i * sig z j) = 0 := by
  unfold row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc (p _),← Finset.mul_sum, Signs.pair _ i j h,mul_zero,Finset.sum_const_zero]

theorem pairStep (a : ℝ) (p : Fin S → ℝ) (hp : ∑ x, p x = 1)
    (i j : Fin S) (h : i ≠ j) (F : Bool → Bool → ℝ) :
    ∑ z, row a p z * F (z i) (z j) =
      joint (rate (a/4) (p i)) (rate (a/4) (p j)) (corr (a/4) (p i) (p j))
        (F true true) (F true false) (F false true) (F false false) := by
  let A := F true true
  let B := F true false
  let C := F false true
  let D := F false false
  have e (z : Out S) : row a p z * F (z i) (z j) =
      row a p z * ((A+B+C+D)/4) +
      row a p z * sig z i * ((A+B-C-D)/4) +
      row a p z * sig z j * ((A-B+C-D)/4) +
      row a p z * (sig z i * sig z j) * ((A-B-C+D)/4) := by
    unfold sig A B C D
    cases z i <;> cases z j <;> simp <;> ring
  simp_rw [e, Finset.sum_add_distrib,← Finset.sum_mul]
  rw [unit a p hp, one, one, two _ _ i j h]
  unfold joint rate corr A B C D
  ring

theorem step (a : ℝ) (p : Fin S → ℝ) (hp : ∑ x, p x = 1)
    (i : Fin S) (F : Bool → ℝ) :
    ∑ z, row a p z * F (z i) = avg (rate (a/4) (p i)) (F true) (F false) := by
  have e (z : Out S) : row a p z * F (z i) =
      row a p z * ((F true+F false)/2) +
      row a p z * sig z i * ((F true-F false)/2) := by
    unfold sig
    cases z i <;> simp <;> ring
  simp_rw [e, Finset.sum_add_distrib,← Finset.sum_mul]
  rw [unit a p hp, one]
  unfold avg rate
  ring

abbrev Data (S n : ℕ) := Fin n → Out S
def col {n : ℕ} (z : Data S n) (i : Fin S) := fun t => z t i
def E (a : ℝ) (p : Fin S → ℝ) (n : ℕ) (f : Data S n → ℝ) :=
  ∑ z, (∏ i, row a p (z i)) * f z

theorem splitE (a : ℝ) (p : Fin S → ℝ) (n : ℕ) (f : Data S (n+1) → ℝ) :
    E a p (n+1) f = ∑ z, row a p z * E a p n (fun w => f (Fin.cons z w)) := by
  unfold E
  rw [← (Fin.consEquiv (n:=n) (fun _ => Out S)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv, mul_assoc]

theorem consCol {n : ℕ} (z : Out S) (w : Data S n) (i : Fin S) :
    col (Fin.cons z w : Data S (n+1)) i = Fin.cons (z i) (col w i) := by
  funext t
  cases t using Fin.cases <;> simp [col]

theorem marginal (a : ℝ) (p : Fin S → ℝ) (hp : ∑ x, p x = 1)
    (i : Fin S) (n : ℕ) (f : Obs n) :
    E a p n (fun z => f (col z i)) = mean (rate (a/4) (p i)) n f := by
  induction n with
  | zero =>
    have he (z : Data S 0) : col z i = Fin.elim0 := by funext t; exact Fin.elim0 t
    simp [E,mean,he]
  | succ n ih =>
    rw [splitE,mean]
    simp_rw [consCol]
    refine Eq.trans ?_ (step a p hp i (fun b => mean (rate (a/4) (p i)) n (sub f b)))
    exact Finset.sum_congr rfl fun z _ => congrArg (row a p z * ·) (ih (sub f (z i)))

theorem paired (a : ℝ) (p : Fin S → ℝ) (hp : ∑ x, p x = 1)
    (i j : Fin S) (h : i ≠ j) (n : ℕ) (f g : Obs n) :
    E a p n (fun z => f (col z i) * g (col z j)) =
      prod (rate (a/4) (p i)) (rate (a/4) (p j)) (corr (a/4) (p i) (p j)) n f g := by
  induction n with
  | zero =>
    have he (z : Data S 0) (t : Fin S) : col z t = Fin.elim0 := by funext u; exact Fin.elim0 u
    simp [E,prod,he]
  | succ n ih =>
    rw [splitE,prod]
    simp_rw [consCol]
    refine Eq.trans ?_ (pairStep a p hp i j h (fun b c =>
      prod (rate (a/4) (p i)) (rate (a/4) (p j)) (corr (a/4) (p i) (p j)) n (sub f b) (sub g c)))
    exact Finset.sum_congr rfl fun z _ =>
      congrArg (row a p z * ·) (ih (sub f (z i)) (sub g (z j)))
end Bits
end
end

-- Bridge
section
open MeasureTheory Boundless.Problems.Curated.LdpEntropyMinimaxRate Signs
open scoped ENNReal
noncomputable section
namespace Bits
variable {a : ℝ} {n S : ℕ}

theorem atom (ha : 0 < a) (hb : a < 1) (i : Fin n) (x : Fin S) (z : Out S) :
    (mech n S ha hb).K i x {z} = ENNReal.ofReal (mass a x z) := by
  let : MeasurableSpace (Out S) := ⊤
  change (Measure.sum fun t : Out S => ENNReal.ofReal (mass a x t) • Measure.dirac t) {z} = _
  have hs : MeasurableSet ({z} : Set (Out S)) := MeasurableSpace.measurableSet_top
  rw [Measure.sum_apply _ hs,tsum_fintype]
  simp [smul_apply,Measure.dirac_apply' _ hs,Set.indicator]

theorem rowNN (ha : 0 < a) (hb : a < 1) (p : Fin S → ℝ) (hp : ∀ i, 0 ≤ p i) (z : Out S) :
    0 ≤ row a p z := Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (nn ha hb x z)

theorem single (ha : 0 < a) (hb : a < 1) (p : Fin S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (z : ∀ i, (mech n S ha hb).Z i) :
    (mech n S ha hb).law p {z} = ENNReal.ofReal (∏ i, row a p (z i)) := by
  let M := mech n S ha hb
  let (i : Fin n) (x : Fin S) : IsProbabilityMeasure (M.K i x) := M.isProb i x
  let (i : Fin n) : IsFiniteMeasure (∑ x, ENNReal.ofReal (p x) • M.K i x) := by
    constructor
    rw [sum_apply]
    simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.ofReal_lt_top
  refine (Measure.pi_singleton (fun i => ∑ x, ENNReal.ofReal (p x) • M.K i x) z).trans ?_
  rw [ ENNReal.ofReal_prod_of_nonneg (fun i _ => rowNN ha hb p hp (z i))]
  apply Finset.prod_congr rfl
  intro i _
  unfold row
  rw [sum_apply, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hp x) (nn ha hb x (z i)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul (hp x)]
  exact congrArg (ENNReal.ofReal (p x) * ·) (atom ha hb i x (z i))

theorem exactRisk (ha : 0 < a) (hb : a < 1) (p : Fin S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f : Data S n → ℝ) :
    risk (mech n S ha hb) f p =
      ENNReal.ofReal (E a p n (fun z => (f z - entropy p)^2)) := by
  let (i : Fin n) : MeasurableSingletonClass ((mech n S ha hb).Z i) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let (i : Fin n) : Fintype ((mech n S ha hb).Z i) := inferInstanceAs (Fintype (Out S))
  unfold risk E
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg (fun z _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => rowNN ha hb p hp (z i)) (sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro z _
  rw [single ha hb p hp z, mul_comm, ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => rowNN ha hb p hp (z i))]

theorem normE (a : ℝ) (p : Fin S → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ z : Data S n, (∏ i, row a p (z i)) = 1 := by
  have h : E a p n (fun _ => 1) = 1 := by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      rw [splitE]
      simp only [ih, mul_one, unit a p hp]
  simpa [E] using h

theorem square (a : ℝ) (p : Fin S → ℝ) (hp : ∑ i, p i = 1) (F : Fin S → Data S n → ℝ)
    (t : ℝ) :
    E a p n (fun z => ((∑ i, F i z)-t)^2) =
      (∑ i, ∑ j, (E a p n (fun z => F i z * F j z) - E a p n (F i) * E a p n (F j))) +
      ((∑ i, E a p n (F i))-t)^2 := by
  let W := fun z : Data S n => ∏ k, row a p (z k)
  have add (G : Fin S → Data S n → ℝ) :
      E a p n (fun z => ∑ i, G i z) = ∑ i, E a p n (G i) := by
    unfold E
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have pair : E a p n (fun z => (∑ i, F i z)^2) =
      ∑ i, ∑ j, E a p n (fun z => F i z * F j z) := by
    simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
    rw [add (fun i z => ∑ j, F i z * F j z)]
    exact Finset.sum_congr rfl fun i _ => add (fun j z => F i z * F j z)
  have e (z : Data S n) : W z * ((∑ i, F i z)-t)^2 =
      W z * (∑ i, F i z)^2 - W z * (∑ i, F i z) * (2*t) + W z * t^2 := by ring
  have k := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => e z)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul] at k
  refine k.trans ?_
  change E a p n (fun z => (∑ i, F i z)^2) - E a p n (fun z => ∑ i, F i z)*(2*t) +
    (∑ z : Data S n, (∏ i, row a p (z i))) * t^2 = _
  rw [pair, add F, normE a p hp n]
  simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

def estimator (S : ℕ) (L : ℝ) (f : Obs n) (z : Data S n) := (∑ i, f (col z i)) - Real.log L

theorem reduction (ha : 0 < a) (hb : a < 1) (L : ℝ) (hl : 0 < L) (f : Obs n) (B V : ℝ) (hv : 0 ≤ V)
    (bias : ∀ x, 0 ≤ x → x ≤ 1 →
      |mean (rate (a/4) x) n f - L * Real.negMulLog (x/L)| ≤ B)
    (var : ∀ x, 0 ≤ x → x ≤ 1 → variance (rate (a/4) x) n f ≤ V)
    (p : Fin S → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    risk (mech n S ha hb) (estimator S L f) p ≤
      ENNReal.ofReal (((S : ℝ)+1) * V + ((S : ℝ)*B)^2) := by
  have hu (i : Fin S) : p i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ i)
  rw [exactRisk ha hb p hp]
  apply ENNReal.ofReal_le_ofReal
  unfold estimator
  rw [rescale p hs hl, Finset.mul_sum]
  simp_rw [sub_sub_sub_cancel_right]
  rw [square a p hs (fun i z => f (col z i))]
  apply add_le_add
  · apply Signs.aggregate p hs _ hv
    · intro i
      simp only [← sq]
      rw [marginal a p hs i n (fun w => (f w)^2),marginal a p hs i n f]
      exact var (p i) (hp i) (hu i)
    · intro i j hij
      rw [paired a p hs i j hij n f f,marginal a p hs i n f,marginal a p hs j n f]
      exact bound (by linarith) (by linarith) (hp i) (hu i) (hp j) (hu j) n f f
        (var _ (hp i) (hu i)) (var _ (hp j) (hu j))
  · rw [← Finset.sum_sub_distrib]
    have aux : |∑ i, (E a p n (fun z => f (col z i)) - L * Real.negMulLog (p i/L))| ≤ S*B := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (b:=∑ _i : Fin S, B)
      · exact Finset.sum_le_sum fun i _ => by
          rw [marginal a p hs i n f]
          exact bias _ (hp i) (hu i)
      simp
    exact sq_le_sq.mpr (aux.trans (le_abs_self _))

theorem sufficient (C : ℝ) (S₀ : ℕ) (hc : 0 < C) (hS : 4 ≤ S₀)
    (scalar : ∀ (n S : ℕ) (a : ℝ), 1 ≤ n → S₀ ≤ S → 0 < a → a < 1 →
      (S : ℝ)^2 * Real.log S ≤ n*a^2 →
      ∃ (L B V : ℝ) (f : Obs n), 0 < L ∧ 0 ≤ V ∧
        (∀ x, 0 ≤ x → x ≤ 1 →
          |mean (rate (a/4) x) n f - L * Real.negMulLog (x/L)| ≤ B) ∧
        (∀ x, 0 ≤ x → x ≤ 1 → variance (rate (a/4) x) n f ≤ V) ∧
        ((S : ℝ)+1)*V + ((S : ℝ)*B)^2 ≤ C*cor3Bound n S a) :
    Goal := by
  refine ⟨C,S₀,hc,hS,?_⟩
  intro n S a hn hs ha hb h
  obtain ⟨L,B,V,f,hl,hv,bias,var,rateBound⟩ := scalar n S a hn hs ha hb h
  refine ⟨mech n S ha hb,estimator S L f,?_,?_⟩
  · let inst (i : Fin n) : MeasurableSingletonClass ((mech n S ha hb).Z i) :=
      ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let fin (i : Fin n) : Fintype ((mech n S ha hb).Z i) := inferInstanceAs (Fintype (Out S))
    exact measurable_of_countable _
  intro p hp hsum
  exact (reduction ha hb L hl f B V hv bias var p hp hsum).trans
    (ENNReal.ofReal_le_ofReal rateBound)
end Bits
end
end

-- Approx
section
open Polynomial Real
noncomputable section
namespace Ent

def R : ℕ → ℝ[X]
  | 0 => X
  | n+1 => R n - C (4^n/2 : ℝ)*(R n)^2

theorem degreeR (n : ℕ) : (R n).natDegree ≤ 2^n := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R,pow_succ 2 n]
    apply (natDegree_sub_le _ _).trans
    apply max_le (by omega)
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,mul_comm (2^n) 2]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ ih)

theorem origin (n : ℕ) : eval 0 (R n) = 0 ∧ eval 0 (derivative (R n)) = 1 := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    simp [R,pow_two,derivative_mul,ih.1,ih.2]

theorem linear (n : ℕ) : (R n).coeff 1 = 1 := by
  have h := (origin n).2
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at h
  simpa using h

theorem rangeR (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) :
    0 ≤ eval x (R n) ∧ eval x (R n) ≤ 2/4^n := by
  induction n with
  | zero => simpa [R] using And.intro hx hu
  | succ n ih =>
    rw [R,eval_sub,eval_mul,eval_C,eval_pow,pow_succ (4:ℝ) n]
    have hp : (0:ℝ) < 4^n := by positivity
    have h := (le_div_iff₀ hp).mp ih.2
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right h ih.1]
    · rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)^n*4)]
      nlinarith only [sq_nonneg (eval x (R n)*4^n-1)]

def Q (n : ℕ) : ℝ[X] := ∑ i ∈ Finset.range (2^n+1),
  C ((R n).coeff i / ((i : ℝ)-1)) * X^i

theorem coeffQ (n i : ℕ) : (Q n).coeff i = (R n).coeff i / ((i : ℝ)-1) := by
  unfold Q
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt ((degreeR n).trans_lt (by omega)),zero_div]

theorem equation (n : ℕ) : X * derivative (Q n) - Q n + X = R n := by
  ext i
  rw [coeff_add,coeff_sub]
  cases i with
  | zero =>
    have h := (origin n).1
    rw [← coeff_zero_eq_eval_zero] at h
    simp [coeffQ,h]
  | succ i =>
    rw [coeff_X_mul,coeff_derivative,coeffQ,coeff_X]
    cases i with
    | zero => simp [linear]
    | succ i =>
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
        show ¬1 = i+1+1 by omega,ite_false]
      field_simp
      ring

def P (n : ℕ) : ℝ[X] := Q n - C (log 2 + eval 2 (Q n)/2)*X
theorem ode (n : ℕ) (x : ℝ) :
    x * eval x (derivative (P n)) - eval x (P n) + x = eval x (R n) := by
  have h := congrArg (eval x) (equation n)
  simp only [eval_add,eval_sub,eval_mul,eval_X] at h
  simp [P]
  linarith

def F (n : ℕ) (b x : ℝ) := (eval x (P n)+b)/x+log x

theorem slopeF (n : ℕ) (b x : ℝ) (hx : 0 < x) :
    HasDerivAt (F n b) ((eval x (R n)-b)/x^2) x := by
  have h := ((((P n).hasDerivAt x).add_const b).div (hasDerivAt_id' x) hx.ne').add
    (Real.hasDerivAt_log hx.ne')
  have u : (eval x (derivative (P n))*x - (eval x (P n)+b)*1)/x^2 + x⁻¹ =
      (eval x (R n)-b)/x^2 := by
    rw [← ode]
    field_simp
    ring
  rw [← u]
  exact h

theorem endpoint (n : ℕ) (b : ℝ) : F n b 2 = b/2 := by
  simp [F,P]
  ring

theorem approx (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) :
    |eval x (P n) - Real.negMulLog x| ≤ 2/4^n := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have e := (origin n).1
    rw [← coeff_zero_eq_eval_zero] at e
    have q : eval 0 (Q n) = 0 := by rw [← coeff_zero_eq_eval_zero,coeffQ,e,zero_div]
    simp [P,q]
    positivity
  have mvt (b : ℝ) (hh : x < 2) : ∃ z ∈ Set.Ioo x 2,
      (eval z (R n)-b)/z^2 = (b/2-F n b x)/(2-x) := by
    rw [← endpoint n b]
    exact exists_hasDerivAt_eq_slope (F n b) (fun z => (eval z (R n)-b)/z^2) hh
      (fun y hy => (slopeF n b y (h.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun z hz => slopeF n b z (h.trans hz.1))
  have ev : F n 0 x ≤ 0 ∧ 0 ≤ F n (2/4^n) x := by
    rcases hu.eq_or_lt with he|he
    · subst x
      rw [endpoint,endpoint]
      exact ⟨by norm_num,by positivity⟩
    obtain ⟨z,hz,ez⟩ := mvt 0 he
    obtain ⟨y,hy,ey⟩ := mvt (2/4^n) he
    have l : 0 ≤ (0/2-F n 0 x)/(2-x) := by
      rw [← ez,sub_zero]
      exact div_nonneg (rangeR n (h.trans hz.1).le hz.2.le).1 (sq_nonneg _)
    have r : (2/4^n/2-F n (2/4^n) x)/(2-x) ≤ 0 := by
      rw [← ey]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (rangeR n (h.trans hy.1).le hy.2.le).2) (sq_nonneg _)
    have t := (le_div_iff₀ (sub_pos.mpr he)).mp l
    have u := (div_le_iff₀ (sub_pos.mpr he)).mp r
    have v : (0:ℝ) ≤ 2/4^n := by positivity
    constructor <;> linarith
  unfold F at ev
  have er := (div_le_iff₀ h).mp (le_sub_iff_add_le.mpr ev.1)
  have el := (le_div_iff₀ h).mp (sub_le_iff_le_add.mpr ev.2)
  have hh : (0:ℝ) ≤ 2/4^n := by positivity
  simp only [Real.negMulLog_eq_neg]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Ent
end
end

-- Size
section
open Real Polynomial
noncomputable section
namespace Ent
def M : ℕ → ℝ
  | 0 => 1
  | n+1 => 16^(n+1)*(M n)^2

theorem growth (n : ℕ) : 1 ≤ M n ∧ M n * 16^(n+2) = 256^(2^n) := by
  induction n with
  | zero => norm_num [M]
  | succ n ih =>
    rw [M,pow_succ 2 n,pow_mul,← ih.2]
    constructor
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ ih.1)
    · simp only [pow_succ]
      ring

theorem budget (n : ℕ) : (1:ℝ) + 4^n/2 * ((2:ℝ)^(n+1)+1) ≤ 16^(n+1) := by
  have a : (4:ℝ)^n ≤ 8^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have b : (8:ℝ)^n ≤ 16^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have c : (1:ℝ) ≤ 16^n := one_le_pow₀ (by norm_num)
  have d : (4:ℝ)^n * 2^n = 8^n := by rw [← mul_pow]; norm_num
  rw [pow_succ 2 n,pow_succ 16 n]
  linarith

theorem coeffR (n i : ℕ) : |(R n).coeff i| ≤ M n := by
  induction n generalizing i with
  | zero =>
    simp only [R,M,coeff_X]
    split <;> norm_num
  | succ n ih =>
    have hm := (growth n).1
    by_cases hi : 2^(n+1) < i
    · rw [coeff_eq_zero_of_natDegree_lt ((degreeR _).trans_lt hi),abs_zero]
      exact zero_le_one.trans (growth _).1
    have hsq : |((R n)^2).coeff i| ≤ ((2:ℝ)^(n+1)+1)*(M n)^2 := by
      rw [sq,coeff_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (b:=∑ _j ∈ Finset.antidiagonal i, (M n)^2)
      · apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,sq]
        exact mul_le_mul (ih _) (ih _) (abs_nonneg _) (by linarith)
      rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Nat.add_le_add_right (le_of_not_gt hi) 1
    rw [R,coeff_sub,coeff_C_mul, M]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^n/2)]
    apply (add_le_add (ih _) (mul_le_mul_of_nonneg_left hsq (by positivity))).trans
    nlinarith only [mul_le_mul_of_nonneg_right (budget n) (sq_nonneg (M n)),
      mul_le_mul_of_nonneg_right hm (zero_le_one.trans hm)]

theorem coeffSmall (n i : ℕ) : |(Q n).coeff i| ≤ M n := by
  rw [coeffQ,abs_div]
  by_cases h : i = 1
  · subst i
    simpa using (zero_le_one.trans (growth n).1)
  have d : 1 ≤ |(i : ℝ)-1| := by
    by_cases hi : i = 0
    · simp [hi]
    have ht : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    exact (show 1 ≤ (i : ℝ)-1 by linarith).trans (le_abs_self _)
  exact (div_le_self (abs_nonneg _) d).trans (coeffR n i)

theorem degreeP (n : ℕ) : (P n).natDegree ≤ 2^n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h : 1 < i := lt_of_le_of_lt (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) hi
  rw [P,coeff_sub,coeffQ,coeff_eq_zero_of_natDegree_lt ((degreeR n).trans_lt hi),
    coeff_C_mul,coeff_X,ite_eq_right h.ne]
  ring

theorem auxN (d : ℕ) : (d:ℝ)+1 ≤ 2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) d]

theorem endpointQ (n : ℕ) : |eval 2 (Q n)| ≤ M n * 4^(2^n) := by
  have deg : (Q n).natDegree < 2^n+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffQ,coeff_eq_zero_of_natDegree_lt ((degreeR n).trans_lt hi),zero_div]
  rw [(Q n).as_sum_range_C_mul_X_pow' deg,eval_finsetSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _i ∈ Finset.range (2^n+1), M n * 2^(2^n))
  · apply Finset.sum_le_sum
    intro i hi
    rw [eval_mul,eval_C,eval_pow,eval_X,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)]
    exact mul_le_mul (coeffSmall n i) (pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity) (zero_le_one.trans (growth n).1)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (auxN (2^n))
    (mul_nonneg (zero_le_one.trans (growth n).1) (by positivity : 0 ≤ (2:ℝ)^(2^n)))).trans
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem coeffP (n i : ℕ) : |(P n).coeff i| ≤ 4096^(2^n) := by
  have a := (growth n).1
  have b : M n ≤ 256^(2^n) := by
    rw [← (growth n).2]
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have c : 1 ≤ (4:ℝ)^(2^n) := one_le_pow₀ (by norm_num)
  have d : M n ≤ M n * 4^(2^n) := le_mul_of_one_le_right (by linarith) c
  have h : |log 2 + eval 2 (Q n)/2| ≤ 1 + M n * 4^(2^n)/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),abs_div,abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    linarith [endpointQ n,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [P,coeff_sub,coeff_C_mul,coeff_X]
  apply (abs_sub _ _).trans
  apply le_trans (b:=4*(M n * 4^(2^n)))
  · split <;> simp only [mul_one,mul_zero,abs_zero] <;> linarith [coeffSmall n i]
  have z : (4:ℝ) ≤ 4^(2^n) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (show 1 ≤ 2^n by exact one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  rw [show (4096:ℝ) = 4*(256*4) by norm_num,mul_pow,mul_pow]
  exact mul_le_mul z (mul_le_mul_of_nonneg_right b (by positivity))
    (by linarith) (by positivity)

theorem uniform (n : ℕ) : ∃ p : ℝ[X], p.natDegree ≤ 2^n ∧
    (∀ i, |p.coeff i| ≤ 4096^(2^n)) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |eval x p - Real.negMulLog x| ≤ 2/4^n :=
  ⟨P n, degreeP n, coeffP n, approx n⟩
end Ent
end
end

-- Estimator
section
open Polynomial Real
noncomputable section
namespace Ent
variable {Ω : Type} [Fintype Ω] {d : ℕ}

def W (μ : Ω → ℝ) (s : Fin d → Ω) := ∏ i, μ (s i)
def partProd (U : Ω → ℝ) (k : ℕ) (s : Fin d → Ω) :=
  ∏ i : Fin d, if i.val < k then U (s i) else 1
def estimate (p : ℝ[X]) (U : Ω → ℝ) (s : Fin d → Ω) :=
  ∑ k ∈ Finset.range (d+1), p.coeff k * partProd U k s

theorem count (k : ℕ) (h : k ≤ d) :
    (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ e
    exact Fin.ext e
  · intro i hi
    have t := Finset.mem_range.mp hi
    exact ⟨⟨i,t.trans_le h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,rfl⟩

theorem moment (μ U : Ω → ℝ) (hm : ∑ x, μ x = 1) (k : ℕ) (h : k ≤ d) :
    ∑ s : Fin d → Ω, W μ s * partProd U k s = (∑ x, μ x * U x)^k := by
  let F (i : Fin d) (x : Ω) := μ x * if i.val < k then U x else 1
  have step (i : Fin d) : ∑ x, F i x = if i.val < k then ∑ x, μ x * U x else 1 := by
    by_cases hi : i.val < k <;> simp [F,hi,hm]
  have eq (s : Fin d → Ω) : W μ s * partProd U k s = ∏ i, F i (s i) := by
    simp only [W,partProd,F,Finset.prod_mul_distrib]
  simp_rw [eq]
  rw [← Fintype.prod_sum (κ:=fun _ => Ω) F]
  simp_rw [step]
  rw [Finset.prod_ite,Finset.prod_const,count k h,Finset.prod_const_one,mul_one]

theorem moment2 (μ U : Ω → ℝ) (hm : ∑ x, μ x = 1) (k : ℕ) (h : k ≤ d) :
    ∑ s : Fin d → Ω, W μ s * (partProd U k s)^2 = (∑ x, μ x * (U x)^2)^k := by
  have eq (s : Fin d → Ω) : (partProd U k s)^2 = partProd (fun x => (U x)^2) k s := by
    unfold partProd
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp
  simp_rw [eq]
  exact moment μ _ hm k h

theorem unbiased (p : ℝ[X]) (μ U : Ω → ℝ) (hm : ∑ x, μ x = 1) (hd : p.natDegree ≤ d) :
    ∑ s : Fin d → Ω, W μ s * estimate p U s = eval (∑ x, μ x * U x) p := by
  unfold estimate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [eval_mul,eval_C,eval_pow,eval_X,← moment μ U hm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem control (p : ℝ[X]) (μ U : Ω → ℝ) (hm : ∑ x, μ x = 1) (hn : ∀ x, 0 ≤ μ x)
    (b v : ℝ) (hb : ∀ k, |p.coeff k| ≤ b) (hv : 1 ≤ v)
    (hu : ∑ x, μ x * (U x)^2 ≤ v) (d : ℕ) :
    ∑ s : Fin d → Ω, W μ s * (estimate p U s)^2 ≤ ((d:ℝ)+1)^2*b^2*v^d := by
  let I := Finset.range (d+1)
  have term (s : Fin d → Ω) :
      W μ s * (estimate p U s)^2 ≤ ((d:ℝ)+1) *
        ∑ k ∈ I, (p.coeff k)^2 * (W μ s * (partProd U k s)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ))
      (fun k => p.coeff k * partProd U k s)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,mul_pow] at h
    have c : (I.card:ℝ) = d+1 := by simp [I]
    rw [c] at h
    have hw : 0 ≤ W μ s := Finset.prod_nonneg fun i _ => hn _
    apply (mul_le_mul_of_nonneg_left h hw).trans
    rw [mul_left_comm]
    apply le_of_eq
    rw [Finset.mul_sum]
    exact congrArg (((d:ℝ)+1) * ·) (Finset.sum_congr rfl fun k _ => by ring)
  apply (Finset.sum_le_sum (fun s _ => term s)).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply le_trans (b:=((d:ℝ)+1)*∑ _k ∈ I, b^2*v^d)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun k hk => ?_
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum,moment2 μ U hm k hkd]
    have hn' : 0 ≤ ∑ x, μ x * U x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (sq_nonneg _)
    exact mul_le_mul (sq_le_sq.mpr ((hb k).trans (le_abs_self b)))
      ((pow_le_pow_left₀ hn' hu k).trans (pow_le_pow_right₀ hv hkd)) (pow_nonneg hn' _) (sq_nonneg _)
  simp [I]
  exact le_of_eq (by ring)

theorem small (n : ℕ) (μ U : Ω → ℝ) (hm : ∑ x, μ x = 1) (hn : ∀ x, 0 ≤ μ x)
    (z : ℝ) (hz : 0 ≤ z) (hv : ∑ x, μ x * U x = z)
    (hu : ∑ x, μ x * (U x)^2 ≤ 1+z^2) :
    (z ≤ 2 → |(∑ s : Fin (2^n) → Ω, W μ s * estimate (P n) U s) - negMulLog z| ≤ 2/4^n) ∧
    (∑ s : Fin (2^n) → Ω, W μ s * (estimate (P n) U s)^2) ≤
      ((8192*(1+z))^(2^n))^2 := by
  constructor
  · intro h
    rw [unbiased (P n) μ U hm (degreeP n),hv]
    exact approx n z hz h
  · apply (control (P n) μ U hm hn _ ((1+z)^2) (coeffP n)
      (by nlinarith) (hu.trans (by nlinarith)) (2^n)).trans
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ↑(2^n:ℕ)+1) (auxN (2^n)) 2
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (sq_nonneg _)) (by positivity : 0 ≤ ((1+z)^2)^(2^n))).trans
    rw [show (8192:ℝ) = 2*4096 by norm_num, mul_pow (2*4096:ℝ), mul_pow (2:ℝ) 4096,
      ← pow_mul (1+z),mul_comm 2 (2^n),pow_mul]
    exact le_of_eq (by ring)
end Ent
end
end

-- Cubic
section
open Real
noncomputable section
namespace Ent

def cubic (z t : ℝ) := -(t * log t) + (-log t - 1)*(z-t)
  - (z-t)^2/(2*t) + (z-t)^3/(6*t^2)

theorem slopeC (z t : ℝ) (ht : 0 < t) :
    HasDerivAt (cubic z) ((t-z)^3/(3*t^3)) t := by
  have i := hasDerivAt_id' t
  have l := Real.hasDerivAt_log ht.ne'
  have d := i.const_sub z
  have a := ((i.mul l).neg.add ((l.neg.sub_const 1).mul d))
  have b := (d.pow 2).div (i.const_mul 2) (by positivity)
  have c := (d.pow 3).div ((i.pow 2).const_mul 6) (by change 6*t^2 ≠ 0; positivity)
  convert (a.sub b).add c using 1
  · rfl
  norm_num [Pi.pow_apply,Pi.neg_apply]
  field_simp
  ring

def gap (z b t : ℝ) := cubic z t - b*(t-z)^4

theorem gapDeriv (z b t : ℝ) (ht : 0 < t) :
    HasDerivAt (gap z b) ((1/(3*t^3)-4*b)*(t-z)^3) t := by
  convert (slopeC z t ht).sub ((((hasDerivAt_id' t).sub_const z).pow 4).const_mul b) using 1
  · rfl
  ring

theorem gapSlope (z b x y : ℝ) (hx : 1/4 ≤ x) (h : x < y) :
    ∃ r ∈ Set.Ioo x y, gap z b y - gap z b x =
        ((1/(3*r^3)-4*b)*(r-z)^3)*(y-x) := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope (gap z b)
    (fun r => (1/(3*r^3)-4*b)*(r-z)^3) h
    (fun t ht => (gapDeriv z b t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => gapDeriv z b t (by linarith [ht.1]))
  exact ⟨r,hr,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

theorem gapSign (z b t : ℝ) (hz : 1/4 ≤ z) (ht : 1/4 ≤ t)
    (s : ℝ) (hs : ∀ r : ℝ, 1/4 ≤ r → 0 ≤ s*(1/(3*r^3)-4*b)) :
    0 ≤ s*(cubic z t - b*(t-z)^4 - negMulLog z) := by
  have id : gap z b z = negMulLog z := by simp [gap,cubic,negMulLog_eq_neg]
  rw [← id]
  change 0 ≤ s*(gap z b t-gap z b z)
  rcases lt_trichotomy z t with h|h|h
  · obtain ⟨r,hr,e⟩ := gapSlope z b z t hz h
    rw [e,← mul_assoc,← mul_assoc]
    exact mul_nonneg (mul_nonneg (hs r (hz.trans hr.1.le))
      (pow_nonneg (sub_nonneg.mpr hr.1.le) _)) (sub_nonneg.mpr h.le)
  · rw [h,sub_self,mul_zero]
  · obtain ⟨r,hr,e⟩ := gapSlope z b t z ht h
    rw [← neg_sub (gap z b z),e,show r-z = -(z-r) by ring]
    have he := mul_nonneg (mul_nonneg (hs r (ht.trans hr.1.le))
      (pow_nonneg (sub_nonneg.mpr hr.2.le) 3)) (sub_nonneg.mpr h.le)
    linarith only [he]

theorem cubicBias (z t : ℝ) (hz : 1/4 ≤ z) (ht : 1/4 ≤ t) :
    0 ≤ cubic z t - negMulLog z ∧ cubic z t - negMulLog z ≤ 16/3*(t-z)^4 := by
  have lo := gapSign z 0 t hz ht 1 (by
    intro r hr
    have : 0 < r := by linarith
    simp only [mul_zero,sub_zero,one_mul]
    positivity)
  have hi := gapSign z (16/3) t hz ht (-1) (by
    intro r hr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hr 3
    have h' : 0 < r := by linarith
    rw [neg_one_mul,neg_nonneg,sub_nonpos,div_le_iff₀ (by positivity)]
    linarith)
  constructor <;> linarith
end Ent
end
end

-- Moments
section
open Real
noncomputable section
namespace Ent
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
structure Stats (μ F : Ω → ℝ) (z v : ℝ) : Prop where
  mass : ∑ x, μ x = 1
  avg : ∑ x, μ x * F x = z
  sq : ∑ x, μ x * (F x)^2 = v+z^2

def tensor (μ : Ω → ℝ) (ν : Γ → ℝ) (r : Ω × Γ) := μ r.1*ν r.2
def aff (a : ℝ) (F : Ω → ℝ) (G : Γ → ℝ) (r : Ω × Γ) := a+F r.1*G r.2

theorem mix {μ F : Ω → ℝ} {ν G : Γ → ℝ} {x y v w : ℝ}
    (h : Stats μ F x v) (k : Stats ν G y w) (a : ℝ) :
    Stats (tensor μ ν) (aff a F G) (a+x*y) (v*y^2+(v+x^2)*w) := by
  have one : ∑ r : Ω × Γ, tensor μ ν r = 1 := by
    simp only [Fintype.sum_prod_type,tensor,← Finset.mul_sum,k.mass,mul_one,h.mass]
  have two : ∑ r : Ω × Γ, tensor μ ν r * (F r.1*G r.2) = x*y := by
    simp only [Fintype.sum_prod_type,tensor,mul_mul_mul_comm (μ _) (ν _),
      ← Finset.mul_sum,k.avg,← Finset.sum_mul,h.avg]
  have three : ∑ r : Ω × Γ, tensor μ ν r * (F r.1*G r.2)^2 = (v+x^2)*(w+y^2) := by
    simp only [Fintype.sum_prod_type,tensor,mul_pow,mul_mul_mul_comm (μ _) (ν _),
      ← Finset.mul_sum,k.sq,← Finset.sum_mul,h.sq]
  refine ⟨one,?_,?_⟩
  · simp only [aff,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul,two]
  · have t (r : Ω × Γ) : tensor μ ν r*(aff a F G r)^2 =
        tensor μ ν r*a^2 + (tensor μ ν r*(F r.1*G r.2))*(2*a)
        + tensor μ ν r*(F r.1*G r.2)^2 := by unfold aff; ring
    simp_rw [t,Finset.sum_add_distrib,← Finset.sum_mul,one,two,three]
    ring

theorem shifted {μ F : Ω → ℝ} {x v : ℝ} (h : Stats μ F x v) (t : ℝ) :
    Stats μ (fun i => F i-t) (x-t) v := by
  refine ⟨h.mass,?_,?_⟩
  · simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.avg,h.mass,one_mul]
  · have e (i : Ω) : μ i*(F i-t)^2 = μ i*F i^2 - (μ i*F i)*(2*t) + μ i*t^2 := by ring
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h.sq,h.avg,h.mass]
    ring

def A1 (t : ℝ) := -log t-1
def A2 (t : ℝ) := -1/(2*t)
def A3 (t : ℝ) := 1/(6*t^2)
def threeLaw (μ : Ω → ℝ) := tensor μ (tensor μ μ)
def large (t : ℝ) (U : Ω → ℝ) :=
  let D := fun i => U i - t
  aff (-(t*log t)) D (aff (A1 t) D (fun i => A2 t + D i*A3 t))
def noise (t d v : ℝ) :=
  v*(A1 t + d*(A2 t+d*A3 t))^2 +
  (v+d^2)*(v*(A2 t+d*A3 t)^2 + (v+d^2)*(A3 t^2*v))

theorem largeStats {μ U : Ω → ℝ} {z v : ℝ} (h : Stats μ U z v) (t : ℝ) :
    Stats (threeLaw μ) (large t U) (cubic z t) (noise t (z-t) v) := by
  let D := fun i => U i-t
  have s : Stats μ D (z-t) v := shifted h t
  have l : Stats μ (fun i => A2 t+D i*A3 t) (A2 t+(z-t)*A3 t) (A3 t^2*v) := by
    refine ⟨s.mass,?_,?_⟩
    · simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,s.mass,s.avg,one_mul]
    · have e (i : Ω) : μ i*(A2 t+D i*A3 t)^2 =
          μ i*(A2 t)^2 + (μ i*D i)*(2*A2 t*A3 t) + (μ i*D i^2)*(A3 t)^2 := by ring
      simp_rw [e,Finset.sum_add_distrib,← Finset.sum_mul,s.sq,s.avg,s.mass]
      ring
  have eq : cubic z t = -(t*log t)+(z-t)*(A1 t+(z-t)*(A2 t+(z-t)*A3 t)) := by
    unfold cubic A1 A2 A3
    ring
  rw [eq]
  exact mix s (mix s l (A1 t)) (-(t*log t))

theorem largeRisk {μ U : Ω → ℝ} {z v : ℝ} (h : Stats μ U z v)
    (t : ℝ) (hz : 1/4 ≤ z) (ht : 1/4 ≤ t) :
    |(∑ r, threeLaw μ r * large t U r) - negMulLog z| ≤ 16/3*(t-z)^4 ∧
    ∑ r, threeLaw μ r * (large t U r-negMulLog z)^2 ≤
      noise t (z-t) v + (16/3*(t-z)^4)^2 := by
  have s := largeStats h t
  have b := cubicBias z t hz ht
  constructor
  · rw [s.avg,abs_of_nonneg b.1]
    exact b.2
  · rw [(shifted s (negMulLog z)).sq]
    exact add_le_add_right (pow_le_pow_left₀ b.1 b.2 2) _
end Ent
end
end

-- Batch
section
open Real
noncomputable section
namespace Ent

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def bit (r : ℝ) (b : Bool) := if b then r else -r
def sumBit (r : ℝ) (n : ℕ) : Bits.Obs n := fun s => ∑ i, bit r (s i)
def batch (r : ℝ) (n : ℕ) : Bits.Obs n := fun s => sumBit r n s/n

theorem splitCoin (p : ℝ) (n : ℕ) (f : Bits.Obs (n+1)) :
    ∑ s, W (coin p) s * f s =
      ∑ z, coin p z * ∑ w : Fin n → Bool, W (coin p) w * f (Fin.cons z w) := by
  unfold W
  rw [← (Fin.consEquiv (n:=n) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv,mul_assoc]

theorem fromBits (p : ℝ) (n : ℕ) (f : Bits.Obs n) :
    Bits.mean p n f = ∑ s, W (coin p) s * f s := by
  induction n with
  | zero =>
    rw [Bits.mean,Fintype.sum_unique]
    simp only [W,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Bits.mean,splitCoin,Fintype.sum_bool,Bits.avg,ih,ih]
    rfl

theorem coinLaw (p : ℝ) (n : ℕ) : ∑ s : Fin n → Bool, W (coin p) s = 1 := by
  unfold W
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun _ b => coin p b)]
  simp [coin]

theorem sums (p r z : ℝ) (hz : (2*p-1)*r = z) (n : ℕ) :
    Stats (W (coin p)) (sumBit r n) (n*z) (n*(r^2-z^2)) := by
  induction n with
  | zero => exact ⟨coinLaw p 0,by simp [sumBit],by simp [sumBit]⟩
  | succ n ih =>
    have one (a : ℝ) :
        ∑ w, W (coin p) w * (a+sumBit r n w) = a+n*z := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ih.avg,ih.mass,one_mul]
    have two (a : ℝ) :
        ∑ w, W (coin p) w * (a+sumBit r n w)^2 = n*(r^2-z^2)+(a+n*z)^2 := by
      have h := (shifted ih (-a)).sq
      simpa only [sub_neg_eq_add,add_comm _ a] using h
    have e (b : Bool) (w : Fin n → Bool) :
        sumBit r (n+1) (Fin.cons b w) = bit r b + sumBit r n w := by
      simp [sumBit,Fin.sum_univ_succ]
    refine ⟨coinLaw p _,?_,?_⟩
    · rw [splitCoin]
      simp only [Fintype.sum_bool,e,one,coin,bit,ite_true,Bool.false_eq_true,ite_false,Nat.cast_succ]
      linarith only [hz]
    · rw [splitCoin]
      simp only [Fintype.sum_bool,e,two,coin,bit,ite_true,Bool.false_eq_true,ite_false,Nat.cast_succ]
      linarith only [congrArg (fun a => 2*n*z*a) hz]

theorem batchStats (p r z : ℝ) (hz : (2*p-1)*r = z) (n : ℕ) (hn : 0 < n) :
    Stats (W (coin p)) (batch r n) z ((r^2-z^2)/n) := by
  have h := sums p r z hz n
  refine ⟨h.mass,?_,?_⟩
  · simp only [batch,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,h.avg]
    field_simp
  · simp only [batch,div_eq_mul_inv,mul_pow,← mul_assoc,← Finset.sum_mul,h.sq]
    field_simp

theorem singleExp (p r z t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : (2*p-1)*r = z) :
    (∑ b, coin p b * exp (t*(bit r b-z))) ≤ exp (2*(t*r)^2) := by
  have conv (a b : ℝ) : exp (p*a+(1-p)*b) ≤ p*exp a+(1-p)*exp b := by
    let c := p*a+(1-p)*b
    have aux (d : ℝ) : (d-c+1)*exp c ≤ exp d := by
      apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans
      rw [← exp_add,sub_add_cancel]
    change exp c ≤ _
    have he : p*(a-c+1)+(1-p)*(b-c+1) = 1 := by unfold c; ring
    linarith only [mul_le_mul_of_nonneg_left (aux a) hp,
      mul_le_mul_of_nonneg_left (aux b) (sub_nonneg.mpr hp'),congrArg (· * exp c) he]
  have aux (x : ℝ) : exp (t*(x-z)) ≤ p*exp (t*(x-r))+(1-p)*exp (t*(x+r)) := by
    rw [show t*(x-z) = p*(t*(x-r))+(1-p)*(t*(x+r)) by rw [← hz];ring]
    exact conv _ _
  simp only [Fintype.sum_bool,coin,bit,ite_true,Bool.false_eq_true,ite_false]
  apply (add_le_add (mul_le_mul_of_nonneg_left (aux r) hp)
    (mul_le_mul_of_nonneg_left (aux (-r)) (sub_nonneg.mpr hp'))).trans
  rw [sub_self,neg_add_cancel,mul_zero,exp_zero,show t*(r+r)=2*(t*r) by ring,
    show t*(-r-r) = -(2*(t*r)) by ring]
  have b := Real.cosh_le_exp_half_sq (2*(t*r))
  rw [cosh_eq,show (2*(t*r))^2/2 = 2*(t*r)^2 by ring] at b
  have l : 1 ≤ exp (2*(t*r)^2) := Real.one_le_exp_iff.mpr (by positivity)
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*p*(1-p) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hp')),
    mul_le_mul_of_nonneg_left l (show 0 ≤ p^2+(1-p)^2 by positivity)]
theorem batchExp (p r z t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : (2*p-1)*r = z)
    (n : ℕ) (hn : 0 < n) :
    (∑ s, W (coin p) s * exp (t*(batch r n s-z))) ≤ exp (2*(t*r)^2/n) := by
  let f (b : Bool) := coin p b * exp (t/n*(bit r b-z))
  have eq (s : Fin n → Bool) : W (coin p) s * exp (t*(batch r n s-z)) =
      ∏ i, f (s i) := by
    simp only [W,f,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold batch sumBit
    congr 2
    field_simp
  simp_rw [eq]
  rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun _ b => f b),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have h : 0 ≤ ∑ b, f b := Finset.sum_nonneg fun b _ => mul_nonneg
    (by unfold coin;split;exact hp;exact sub_nonneg.mpr hp') (exp_pos _).le
  apply (pow_le_pow_left₀ h (singleExp p r z (t/n) hp hp' hz) n).trans
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  field_simp

theorem normalized (a L x : ℝ) (ha : 0 < a) (hl : 0 < L) (n : ℕ) (hn : 0 < n) :
    Stats (W (coin (Bits.rate (a/4) x))) (batch (4/(a*L)) n)
      (x/L) (((4/(a*L))^2-(x/L)^2)/n) := by
  apply batchStats _ _ _ _ _ hn
  unfold Bits.rate
  field_simp
  ring
end Ent
end
end

-- Tails
section
open Real
noncomputable section
namespace Ent

theorem expAbs (p r z t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : (2*p-1)*r = z)
    (n : ℕ) (hn : 0 < n) :
    (∑ s, W (coin p) s * exp (t*|batch r n s-z|)) ≤ 2*exp (2*(t*r)^2/n) := by
  have h := add_le_add (batchExp p r z t hp hp' hz n hn) (batchExp p r z (-t) hp hp' hz n hn)
  rw [neg_mul,neg_sq,← two_mul,← Finset.sum_add_distrib] at h
  apply le_trans _ h
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_add]
  have hw : 0 ≤ W (coin p) s := Finset.prod_nonneg fun i _ => by
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hp'
  apply mul_le_mul_of_nonneg_left _ hw
  rcases le_total 0 (batch r n s-z) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

theorem absMoments (p r z t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : (2*p-1)*r = z)
    (n : ℕ) (hn : 0 < n) (ht : 0 < t) (k : ℕ) :
    (∑ s, W (coin p) s * |batch r n s-z|^k) ≤
      (2*exp (2*(t*r)^2/n))*k.factorial/t^k := by
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (expAbs p r z t hp hp' hz n hn) (by positivity))
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_assoc,mul_assoc,mul_comm (|_|^k),← mul_pow]
  have hw : 0 ≤ W (coin p) s := Finset.prod_nonneg fun i _ => by
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hp'
  apply mul_le_mul_of_nonneg_left _ hw
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) k)

theorem tail (p r z t b : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : (2*p-1)*r = z)
    (n : ℕ) (hn : 0 < n) (ht : 0 ≤ t) :
    (∑ s, if b ≤ |batch r n s-z| then W (coin p) s else 0) ≤
      2*exp (2*(t*r)^2/n-t*b) := by
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),Finset.sum_mul]
  apply le_trans _ (expAbs p r z t hp hp' hz n hn)
  refine Finset.sum_le_sum fun s _ => ?_
  have hw : 0 ≤ W (coin p) s := Finset.prod_nonneg fun i _ => by
    unfold coin
    split
    · exact hp
    · exact sub_nonneg.mpr hp'
  split
  · rename_i hb
    exact mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left hb ht)) hw
  · rw [zero_mul]
    exact mul_nonneg hw (exp_pos _).le
end Ent
end
end

-- Blocks
section
noncomputable section
namespace Ent
abbrev Word (n : ℕ) := Fin n → Bool
def law (n : ℕ) (p : ℝ) (s : Word n) := W (coin p) s
structure Block (n : ℕ) (Ω : Type) (μ : ℝ → Ω → ℝ) where
  pull : Word n ≃ Ω
  weight : ∀ p s, law n p s = μ p (pull s)
variable {m n k d : ℕ} {Ω Γ : Type} {μ : ℝ → Ω → ℝ} {ν : ℝ → Γ → ℝ}

def raw (n : ℕ) : Block n (Word n) (law n) := ⟨Equiv.refl _,fun _ _ => rfl⟩

def cut (m n : ℕ) : Word (m+n) ≃ Word m × Word n :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem cutLaw (p : ℝ) (s : Word (m+n)) :
    law (m+n) p s = law m p (cut m n s).1 * law n p (cut m n s).2 := by
  unfold law W
  rw [← (finSumFinEquiv (m:=m) (n:=n)).prod_comp,Fintype.prod_sum_type]
  rfl

def join (a : Block m Ω μ) (b : Block n Γ ν) :
    Block (m+n) (Ω × Γ) (fun p => tensor (μ p) (ν p)) where
  pull := (cut m n).trans (Equiv.prodCongr a.pull b.pull)
  weight p s := by
    rw [cutLaw p s,a.weight,b.weight]
    rfl

def groups (d k : ℕ) : Block (d*k) (Fin d → Word k) (fun p s => W (law k p) s) where
  pull := (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  weight p s := by
    unfold law W
    rw [← (finProdFinEquiv (m:=d) (n:=k)).prod_comp,Fintype.prod_prod_type]
    rfl

theorem blockMean [Fintype Ω] (a : Block m Ω μ) (p : ℝ) (f : Ω → ℝ) :
    Bits.mean p m (fun s => f (a.pull s)) = ∑ x, μ p x * f x := by
  rw [fromBits,← a.pull.sum_comp]
  exact Finset.sum_congr rfl fun s _ => congrArg (· * f (a.pull s)) (a.weight p s)

theorem discard [Fintype Ω] (a : Block m Ω μ) (h : m ≤ n) :
    ∃ g : Word n → Ω, ∀ (p : ℝ) (f : Ω → ℝ),
      Bits.mean p n (fun s => f (g s)) = ∑ x, μ p x * f x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  let b := join a (raw l)
  refine ⟨fun s => (b.pull s).1,fun p f => ?_⟩
  rw [blockMean b p (fun z => f z.1),Fintype.sum_prod_type]
  simp only [tensor,← Finset.sum_mul,← Finset.mul_sum,law,coinLaw,mul_one]

abbrev Sample (m k d : ℕ) := Word m × (Word m × Word m × Word m) × (Fin d → Word k)
def experiment (m k d : ℕ) (p : ℝ) : Sample m k d → ℝ :=
  tensor (law m p) (tensor (threeLaw (law m p)) (fun s => W (law k p) s))

theorem realize (m k d n : ℕ) (h : 4*m+d*k ≤ n) :
    ∃ g : Word n → Sample m k d, ∀ (p : ℝ) (f : Sample m k d → ℝ),
      Bits.mean p n (fun s => f (g s)) = ∑ x, experiment m k d p x * f x := by
  let a := raw m
  exact discard (join a (join (join a (join a a)) (groups d k))) (by omega)

def statistic (r L : ℝ) (j : ℕ) (x : Sample m k (2^j)) :=
  let t := batch r m x.1
  L * if t < 1 then estimate (P j) (batch r k) x.2.2 else large t (batch r m) x.2.1

theorem available (m k j n : ℕ) (h : 4*m+2^j*k ≤ n) (r L : ℝ) :
    ∃ f : Bits.Obs n, ∀ (p : ℝ) (φ : ℝ → ℝ),
      Bits.mean p n (fun s => φ (f s)) =
        ∑ x, experiment m k (2^j) p x * φ (statistic r L j x) := by
  obtain ⟨g,e⟩ := realize m k (2^j) n h
  exact ⟨fun s => statistic r L j (g s),fun p φ => e p (fun x => φ (statistic r L j x))⟩
end Ent
end
end

-- Pilot
section
open Real Polynomial
noncomputable section
namespace Ent

variable {m k j : ℕ}

def condition (p r : ℝ) (m k j : ℕ) (t : ℝ) (φ : ℝ → ℝ) :=
  if t < 1 then
    ∑ s : Fin (2^j) → Word k, W (law k p) s * φ (estimate (P j) (batch r k) s)
  else
    ∑ s, threeLaw (law m p) s * φ (large t (batch r m) s)

theorem conditional (p r L : ℝ) (m k j : ℕ) (φ : ℝ → ℝ) :
    ∑ x, experiment m k (2^j) p x * φ (statistic r L j x) =
      ∑ w, law m p w * condition p r m k j (batch r m w) (fun x => φ (L*x)) := by
  have one : ∑ x, threeLaw (law m p) x = 1 := by
    simp only [threeLaw,tensor,Fintype.sum_prod_type,← Finset.mul_sum,law,coinLaw,mul_one]
  have two : ∑ x : Fin (2^j) → Word k, W (law k p) x = 1 := by
    unfold W
    rw [← Fintype.prod_sum (κ:=fun _ => Word k) (fun _ b => law k p b)]
    simp [law,coinLaw]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases h : batch r m w < 1
  · simp only [statistic,experiment,condition,tensor,h,ite_true,mul_assoc,
      ← Finset.mul_sum,← Finset.sum_mul,one,one_mul]
  · simp only [statistic,experiment,condition,tensor,h,ite_false,mul_assoc,
      ← Finset.sum_mul,two,one_mul,← Finset.mul_sum]

def smallVar (p r z : ℝ) (k j : ℕ) :=
  (∑ s : Fin (2^j) → Word k, W (law k p) s * (estimate (P j) (batch r k) s)^2)
    - (eval z (P j))^2

def center (j : ℕ) (z t : ℝ) := if t < 1 then eval z (P j) else cubic z t
def spread (p r z : ℝ) (m k j : ℕ) (t : ℝ) :=
  if t < 1 then smallVar p r z k j else noise t (z-t) ((r^2-z^2)/m)

theorem condStats (p r z t : ℝ) (hz : (2*p-1)*r = z) (hm : 0 < m) (hk : 0 < k) (j : ℕ) :
    condition p r m k j t id = center j z t ∧
    condition p r m k j t (fun x => x^2) = spread p r z m k j t + (center j z t)^2 := by
  by_cases h : t < 1
  · simp only [condition,center,spread,smallVar,h,ite_true,id_eq,sub_add_cancel,and_true]
    unfold law
    rw [unbiased _ _ _ (coinLaw p k) (degreeP j),(batchStats p r z hz k hk).avg]
  · simp only [condition,center,spread,h,ite_false,id_eq]
    have a := largeStats (batchStats p r z hz m hm) t
    exact ⟨a.avg,a.sq⟩

def pilot (p r L : ℝ) (m k j : ℕ) (φ : ℝ → ℝ) :=
  ∑ w, law m p w * condition p r m k j (batch r m w) (fun x => φ (L*x))

theorem average (p r z L : ℝ) (hz : (2*p-1)*r = z) (hm : 0 < m) (hk : 0 < k) (j : ℕ) :
    pilot p r L m k j id = L*∑ w, law m p w * center j z (batch r m w) := by
  unfold pilot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← (condStats p r z _ hz hm hk j).1,mul_left_comm L]
  unfold condition
  split <;> simp only [id_eq,Finset.mul_sum,mul_left_comm L]

theorem squareAvg (p r z L : ℝ) (hz : (2*p-1)*r = z) (hm : 0 < m) (hk : 0 < k) (j : ℕ) :
    pilot p r L m k j (fun x => x^2) = L^2*∑ w, law m p w *
      (spread p r z m k j (batch r m w) + (center j z (batch r m w))^2) := by
  unfold pilot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← (condStats p r z _ hz hm hk j).2,mul_left_comm (L^2)]
  unfold condition
  split <;> simp only [mul_pow,Finset.mul_sum,mul_left_comm (L^2)]
def err (p r z : ℝ) (m j : ℕ) :=
  ∑ w, law m p w * (center j z (batch r m w)-negMulLog z)
def cost (p r z : ℝ) (m k j : ℕ) :=
  ∑ w, law m p w * (spread p r z m k j (batch r m w) +
    (center j z (batch r m w)-negMulLog z)^2)

theorem column (m k j n : ℕ) (h : 4*m+2^j*k ≤ n) (hm : 0 < m) (hk : 0 < k)
    (r L : ℝ) : ∃ f : Bits.Obs n, ∀ p z, (2*p-1)*r = z →
      Bits.mean p n f - L*negMulLog z = L*err p r z m j ∧
      Bits.variance p n f ≤ L^2*cost p r z m k j := by
  obtain ⟨f,hf⟩ := available m k j n h r L
  have hh (p : ℝ) (φ : ℝ → ℝ) :
      Bits.mean p n (fun s => φ (f s)) = pilot p r L m k j φ :=
    (hf p φ).trans (conditional p r L m k j φ)
  refine ⟨f,fun p z hz => ?_⟩
  have ha : Bits.mean p n f = L*∑ w, law m p w * center j z (batch r m w) :=
    (hh p id).trans (average p r z L hz hm hk j)
  have one : ∑ w, law m p w = 1 := coinLaw p m
  constructor
  · rw [ha,err]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
  · rw [Bits.variance,ha,hh p (fun x => x^2),squareAvg p r z L hz hm hk j]
    let a := fun w => center j z (batch r m w)
    let v := fun w => spread p r z m k j (batch r m w)
    let b := negMulLog z
    have e (w : Word m) : law m p w*(v w+(a w-b)^2) =
        law m p w*(v w+(a w)^2) - (law m p w*a w)*(2*b) + law m p w*b^2 := by ring
    have eq : cost p r z m k j =
        (∑ w, law m p w*(v w+(a w)^2)) - (∑ w, law m p w*a w)*(2*b) + b^2 := by
      change (∑ w, law m p w*(v w+(a w-b)^2)) = _
      simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
    rw [eq]
    change L^2*(∑ w, law m p w*(v w+(a w)^2))-(L*(∑ w, law m p w*a w))^2 ≤ _
    linarith only [sq_nonneg (L*((∑ w, law m p w*a w)-b))]
open Boundless.Problems.Curated.LdpEntropyMinimaxRate

theorem pilotSuffices (C : ℝ) (S₀ : ℕ) (hc : 0 < C) (hS : 4 ≤ S₀)
    (bounds : ∀ (n S : ℕ) (a : ℝ), 1 ≤ n → S₀ ≤ S → 0 < a → a < 1 →
      (S : ℝ)^2 * Real.log S ≤ n*a^2 →
      ∃ (m k j : ℕ) (L B V : ℝ), 4*m+2^j*k ≤ n ∧ 0 < m ∧ 0 < k ∧ 0 < L ∧ 0 ≤ V ∧
        (∀ x, 0 ≤ x → x ≤ 1 →
          |err (Bits.rate (a/4) x) (4/(a*L)) (x/L) m j| ≤ B ∧
          cost (Bits.rate (a/4) x) (4/(a*L)) (x/L) m k j ≤ V) ∧
        ((S : ℝ)+1)*(L^2*V) + ((S : ℝ)*(L*B))^2 ≤ C*cor3Bound n S a) :
    Goal := by
  refine Bits.sufficient C S₀ hc hS ?_
  intro n S a hn hs ha h' h
  obtain ⟨m,k,j,L,B,V,hsize,hm,hk,hl,hv,hb,hr⟩ := bounds n S a hn hs ha h' h
  obtain ⟨f,hf⟩ := column m k j n hsize hm hk (4/(a*L)) L
  have hz (x : ℝ) : (2*Bits.rate (a/4) x-1)*(4/(a*L)) = x/L := by
    unfold Bits.rate
    field_simp
    ring
  refine ⟨L,L*B,L^2*V,f,hl,by positivity,?_,?_,hr⟩
  · intro x hx hu
    rw [(hf _ _ (hz x)).1,abs_mul,abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (hb x hx hu).1 hl.le
  · intro x hx hu
    exact (hf _ _ (hz x)).2.trans (mul_le_mul_of_nonneg_left (hb x hx hu).2 (sq_nonneg L))
end Ent
end
end

-- Uniform
section
open Real
noncomputable section
namespace Ent

theorem allBias (t z : ℝ) (ht : 1 ≤ t) (hz : 0 ≤ z) :
    |cubic z t-negMulLog z| ≤ 8*(t-z)^4 := by
  by_cases h : 1/4 ≤ z
  · obtain ⟨a,b⟩ := cubicBias z t h (by linarith)
    rw [abs_of_nonneg a]
    exact b.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have tp : 0 < t := by linarith
  have hd : 0 ≤ t-z := by linarith
  have a : 0 ≤ z*log t := mul_nonneg hz (log_nonneg ht)
  have b : z*log t ≤ t/4 := by
    have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos tp) hz
    nlinarith
  have c : (t-z)^2/(2*t) ≤ t/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hd (show t-z ≤ t by linarith) 2]
  have d : (t-z)^3/(6*t^2) ≤ t/6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hd (show t-z ≤ t by linarith) 3]
  have g : t ≤ 4*(t-z)^4 := by
    have h1 : 3/4*t ≤ t-z := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 := pow_le_pow_right₀ ht (show 1 ≤ (4:ℕ) by decide)
    linarith
  have eq : cubic z t = -z*log t+(t-z)-(t-z)^2/(2*t)-(t-z)^3/(6*t^2) := by
    unfold cubic
    ring
  rw [eq]
  have aa := negMulLog_le_one_sub_self hz
  have bb := negMulLog_nonneg hz (by linarith)
  have cc : 0 ≤ (t-z)^2/(2*t) := by positivity
  have dd : 0 ≤ (t-z)^3/(6*t^2) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem varianceBound (t d v : ℝ) (ht : 1 ≤ t) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    noise t d v ≤ v*(4*(log t)^2+18+14*d^4) := by
  have tp : 0 < t := by linarith
  have a : A1 t ^ 2 ≤ 2*(log t)^2+2 := by unfold A1; nlinarith [sq_nonneg (log t-1)]
  have b : A2 t ^ 2 ≤ 1 := by
    unfold A2
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith
  have c : A3 t ^ 2 ≤ 1 := by
    unfold A3
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith [show 1 ≤ t^2 by nlinarith,sq_nonneg (t^2-1)]
  let u := A2 t+d*A3 t
  have hu : u^2 ≤ 2+2*d^2 := by
    unfold u
    nlinarith only [b,mul_le_mul_of_nonneg_left c (sq_nonneg d),sq_nonneg (A2 t-d*A3 t)]
  have hf : (A1 t + d*u)^2 ≤ 4*(log t)^2+4+4*d^2*(1+d^2) := by
    nlinarith only [a,mul_le_mul_of_nonneg_left hu (sq_nonneg d),sq_nonneg (A1 t-d*u)]
  have hg : (v+d^2)*(u^2+(v+d^2)*A3 t^2) ≤ (1+d^2)*(2+2*d^2+(1+d^2)*1) := by
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact add_le_add hu (mul_le_mul (by linarith) c (sq_nonneg _) (by positivity))
  have eq : noise t d v = v*((A1 t+d*u)^2+(v+d^2)*(u^2+(v+d^2)*A3 t^2)) := by
    unfold noise u
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ hv
  linarith only [hf,hg,sq_nonneg (d^2-1),sq_nonneg (d^2)]
theorem uniformRisk (t z v : ℝ) (ht : 1 ≤ t) (hz : 0 ≤ z) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    noise t (z-t) v + (cubic z t-negMulLog z)^2 ≤
      v*(8*(log (1+z))^2+22+18*(z-t)^4) + 64*(z-t)^8 := by
  apply add_le_add
  · apply (varianceBound t (z-t) v ht hv hv').trans
    apply mul_le_mul_of_nonneg_left _ hv
    have ht' : 0 < t := by linarith
    have he : log t ≤ log (1+z) + |z-t| := by
      have he' : t ≤ (1+z)*(1+|z-t|) := by
        nlinarith only [neg_le_abs (z-t),mul_nonneg hz (abs_nonneg (z-t))]
      apply (log_le_log ht' he').trans
      rw [log_mul (by positivity) (by positivity)]
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+|z-t|)]
    have h2 := pow_le_pow_left₀ (log_nonneg ht) he 2
    have hh := sq_nonneg (log (1+z)-|z-t|)
    nlinarith only [h2,hh,sq_abs (z-t),sq_nonneg ((z-t)^2-1)]
  · have h := pow_le_pow_left₀ (abs_nonneg _) (allBias t z ht hz) 2
    rw [sq_abs] at h
    linarith only [h]
end Ent
end
end

-- Combine
section
open Real Polynomial
noncomputable section
namespace Ent

def probSmall (m : ℕ) (p r : ℝ) :=
  ∑ w, if batch r m w < 1 then law m p w else 0

def momentAbs (m : ℕ) (p r z : ℝ) (a : ℕ) :=
  ∑ w, law m p w * |batch r m w-z|^a

theorem lawPos (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (m : ℕ) (w : Word m) :
    0 ≤ law m p w := by
  unfold law W
  apply Finset.prod_nonneg
  intro i _
  unfold coin
  split
  · exact hp
  · exact sub_nonneg.mpr hu

theorem firstBound (p r z : ℝ) (m j : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (hz : 0 ≤ z) :
    |err p r z m j| ≤ probSmall m p r * |eval z (P j)-negMulLog z| + 8*momentAbs m p r z 4 := by
  unfold err probSmall momentAbs
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := lawPos p hp hu m w
  rw [abs_mul,abs_of_nonneg h,center]
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i ht
    rw [zero_mul,zero_add,mul_left_comm (8:ℝ),← abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ (batch r m w-z)^4)]
    exact mul_le_mul_of_nonneg_left (allBias _ z (le_of_not_gt ht) hz) h

theorem secondBound (p r z : ℝ) (m k j : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) (hz : 0 ≤ z)
    (v : ℝ) (he : (r^2-z^2)/m = v) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    cost p r z m k j ≤
      probSmall m p r * (smallVar p r z k j + (eval z (P j)-negMulLog z)^2) +
      (v*(8*(log (1+z))^2+22+18*momentAbs m p r z 4)+64*momentAbs m p r z 8) := by
  let f (t : ℝ) := v*(8*(log (1+z))^2+22+18*|t-z|^4)+64*|t-z|^8
  have eq : ∑ w, law m p w * f (batch r m w) =
      v*(8*(log (1+z))^2+22+18*momentAbs m p r z 4)+64*momentAbs m p r z 8 := by
    have unit : ∑ w, law m p w = 1 := coinLaw p m
    unfold f momentAbs
    simp only [mul_add, mul_left_comm (law m p _) v, mul_left_comm (law m p _) (18:ℝ),
      mul_left_comm (law m p _) (64:ℝ), Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      unit,one_mul]
  rw [← eq,cost,probSmall,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hn := lawPos p hp hu m w
  unfold spread center
  split
  · exact le_add_of_nonneg_right (by unfold f; positivity)
  · rename_i ht
    rw [zero_mul,zero_add,he]
    apply mul_le_mul_of_nonneg_left _ hn
    unfold f
    rw [abs_sub_comm,← abs_pow,← abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ (z-batch r m w)^4),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (z-batch r m w)^8)]
    exact uniformRisk _ _ _ (le_of_not_gt ht) hz hv hv'
end Ent
end
end

-- Rare
section
open Real Polynomial
noncomputable section
namespace Ent

theorem probUnit (m : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ probSmall m p r ∧ probSmall m p r ≤ 1 := by
  unfold probSmall
  constructor
  · apply Finset.sum_nonneg
    intro w _
    split
    · exact lawPos p hp hu m w
    · exact le_rfl
  · apply le_trans _ (le_of_eq (show ∑ w, law m p w = 1 from coinLaw p m))
    apply Finset.sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact lawPos p hp hu m w

theorem probFar (m : ℕ) (p r z : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 0 < m)
    (hr : 0 < r) (hz : (2*p-1)*r = z) (h : 2 ≤ z) :
    probSmall m p r ≤ 2*exp (-(m*z^2)/(32*r^2)) := by
  let t := m*z/(8*r^2)
  have hz' : 0 < z := by linarith
  have he : 2*(t*r)^2/m-t*(z/2) = -(m*z^2)/(32*r^2) := by
    unfold t
    field_simp
    ring
  rw [← he]
  apply le_trans _ (tail p r z t (z/2) hp hu hz m hm (by unfold t; positivity))
  unfold probSmall
  refine Finset.sum_le_sum fun w _ => ?_
  split
  · rename_i hb
    rw [ite_eq_left (by linarith [neg_le_abs (batch r m w-z)] : z/2 ≤ |batch r m w-z|)]
    exact le_rfl
  · split
    · exact lawPos p hp hu m w
    · exact le_rfl

theorem polynomialBranch (p r z : ℝ) (k j : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hk : 0 < k) (hz : (2*p-1)*r = z) (hz' : 0 ≤ z) (h : r^2 ≤ k) :
    (eval z (P j)-negMulLog z)^2 ≤ smallVar p r z k j + (eval z (P j)-negMulLog z)^2 ∧
    smallVar p r z k j + (eval z (P j)-negMulLog z)^2 ≤
      2*((8192*(1+z))^(2^j))^2 + 2*(negMulLog z)^2 := by
  let μ := law k p
  let U := batch r k
  let a := eval z (P j)
  let g : (Fin (2^j) → Word k) → ℝ := estimate (P j) U
  have s : Stats μ U z ((r^2-z^2)/k) := batchStats p r z hz k hk
  have v : ∑ i, μ i * U i ^ 2 ≤ 1+z^2 := by
    rw [s.sq]
    have hh : (r^2-z^2)/k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have b := (small j μ U s.mass (lawPos p hp hu k) z hz' s.avg v).2
  have av : ∑ w, W μ w * g w = a := by
    unfold g a
    rw [unbiased _ _ _ s.mass (degreeP j),s.avg]
  have mass : ∑ w : Fin (2^j) → Word k, W μ w = 1 := by
    unfold W
    rw [← Fintype.prod_sum (κ:=fun _ => Word k) (fun _ x => μ x)]
    simp [s.mass]
  have var : 0 ≤ smallVar p r z k j := by
    have u : Stats (fun w => W μ w) g a (smallVar p r z k j) :=
      ⟨mass,av,by unfold smallVar; rw [sub_add_cancel]⟩
    have hq := (shifted u a).sq
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hq
    rw [← hq]
    apply Finset.sum_nonneg
    intro w _
    exact mul_nonneg (Finset.prod_nonneg fun i _ => lawPos p hp hu k _) (sq_nonneg _)
  constructor
  · exact le_add_of_nonneg_left var
  · change smallVar p r z k j + (a-negMulLog z)^2 ≤ _
    have hq : smallVar p r z k j + a^2 ≤ ((8192*(1+z))^(2^j))^2 := by
      unfold smallVar a
      rw [sub_add_cancel]
      exact b
    nlinarith only [sq_nonneg (a+negMulLog z),var,hq]
end Ent
end
end

-- Parameters
section
open Real
noncomputable section
namespace Ent

theorem schedule (n d : ℕ) (hd : 0 < d) (hn : 30*d ≤ n) :
    ∃ m k : ℕ, 4*m + d*k ≤ n ∧ 0 < m ∧ 0 < k ∧ n ≤ 6*m ∧ n ≤ 10*d*k := by
  let m := n/5
  let k := m/d
  have ha : d*k ≤ m := by rw [mul_comm]; exact Nat.div_mul_le_self m d
  have hb : m < d*k + d := by simpa only [mul_add,mul_one] using Nat.lt_mul_div_succ m hd
  have hc : 5*m ≤ n ∧ n < 5*m+5 := by unfold m; omega
  have he : 0 < k := Nat.div_pos (by omega : d ≤ m) hd
  refine ⟨m,k,by omega,by omega,he,by omega,?_⟩
  rw [mul_assoc]
  omega

theorem degree (l : ℝ) (hl : 128 ≤ l) :
    ∃ j : ℕ, l < 256*(2:ℝ)^j ∧ 128*(2:ℝ)^j ≤ l := by
  let d := ⌊l/128⌋₊
  have h : 0 < d := Nat.floor_pos.mpr (by linarith)
  let j := Nat.log 2 d
  have hv : (2:ℝ)^j ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have hu : (d:ℝ)+1 ≤ (2:ℝ)^(j+1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d)
  have h1 : (d:ℝ) ≤ l/128 := Nat.floor_le (by linarith)
  have h2 : l/128 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  rw [pow_succ] at hu
  exact ⟨j,by linarith,by linarith⟩

theorem setup (n : ℕ) (a l : ℝ) (ha : 0 < a) (hl : 128 ≤ l) (hn : l ≤ n) :
    ∃ (m k j : ℕ) (L : ℝ), 4*m+2^j*k ≤ n ∧ 0 < m ∧ 0 < k ∧ 0 < L ∧
      l < 256*(2:ℝ)^j ∧ 128*(2:ℝ)^j ≤ l ∧
      L^2 = 1024^2*l/(n*a^2) ∧ (4/(a*L))^2 ≤ k ∧
      8192*l*(4/(a*L))^2 ≤ m := by
  obtain ⟨j,lo,hi⟩ := degree l hl
  have hp : 30*2^j ≤ n := by
    have h : (30:ℝ)*2^j ≤ n := by linarith
    exact_mod_cast h
  obtain ⟨m,k,tot,hm,hk,h1,h2⟩ := schedule n (2^j) (by positivity) hp
  have hl' : 0 < l := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  let L := 1024*√(l/(n*a^2))
  have hL : 0 < L := by unfold L; positivity
  have eq : L^2 = 1024^2*l/(n*a^2) := by
    unfold L
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have er : (4/(a*L))^2 = n/(65536*l) := by
    rw [div_pow,mul_pow,eq]
    field_simp
    ring
  have hmm : (n:ℝ) ≤ 6*m := by exact_mod_cast h1
  have hkk : (n:ℝ) ≤ 10*2^j*k := by exact_mod_cast h2
  refine ⟨m,k,j,L,tot,hm,hk,hL,lo,hi,eq,?_,?_⟩
  · rw [er,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) k)]
  · rw [er,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hmm hl'.le]
end Ent
end
end

-- Growth
section
open Real Polynomial
noncomputable section
namespace Ent

theorem polyGrowth (z : ℝ) (hz : 0 ≤ z) (j : ℕ) :
    2*((8192*(1+z))^(2^j))^2 + 2*(negMulLog z)^2 ≤
      4*exp (2*(2:ℝ)^j*(13+2*z)) := by
  have h : 8192*(1+z) ≤ exp (13+2*z) := by
    rw [exp_add]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 13
    norm_num at hh
    exact mul_le_mul hh (by linarith [add_one_le_exp (2*z)]) (by positivity) (by positivity)
  have h2 : |negMulLog z| ≤ exp (13+2*z) := by
    apply abs_le.mpr
    constructor
    · rw [negMulLog_eq_neg]
      have he : z ≤ exp z := by linarith [add_one_le_exp z]
      have he2 := pow_le_pow_left₀ hz he 2
      rw [sq (exp z),← exp_add] at he2
      have hl : z*log z ≤ z^2 := by
        rcases hz.eq_or_lt with e|e
        · simp [← e]
        · nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos e) hz]
      linarith [exp_monotone (show z+z ≤ 13+2*z by linarith)]
    · linarith [negMulLog_le_one_sub_self hz]
  have e : exp (13+2*z)^(2^j:ℕ) = exp ((2:ℝ)^j*(13+2*z)) := by
    simpa using (exp_nat_mul (13+2*z) (2^j)).symm
  have a := pow_le_pow_left₀ (by positivity) h (2^j:ℕ)
  have b := h2.trans (le_self_pow₀ (show 1 ≤ exp (13+2*z) by linarith) (by positivity : (2:ℕ)^j ≠ 0))
  rw [e] at a b
  have u := pow_le_pow_left₀ (by positivity) a 2
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at v
  rw [mul_assoc 2, two_mul ((2:ℝ)^j*(13+2*z)), exp_add]
  linarith

theorem fourthExp (l : ℝ) (hl : 0 ≤ l) : l^4 ≤ 384*exp (l/2) := by
  have h := pow_div_factorial_le_exp (l/2) (by positivity) 4
  norm_num [Nat.factorial] at h
  linarith

theorem polyBudget (l z E D q : ℝ) (j : ℕ) (hl : 128 ≤ l) (hz : 0 ≤ z)
    (lo : l < 256*(2:ℝ)^j) (hi : 128*(2:ℝ)^j ≤ l)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (far : 2 ≤ z → q ≤ 2*exp (-256*l*z^2))
    (hd : D^2 ≤ E) (he : E ≤ 4*exp (2*(2:ℝ)^j*(13+2*z)))
    (near : z ≤ 2 → |D| ≤ 2/4^j) :
    q*|D| ≤ 140000/l^2 ∧ q*E ≤ 8*exp (l/2) := by
  have lp : 0 < l := by linarith
  have e0 : 0 ≤ E := (sq_nonneg _).trans hd
  by_cases h : z ≤ 2
  · constructor
    · apply (mul_le_of_le_one_left (abs_nonneg D) hu).trans
      apply (near h).trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := pow_le_pow_left₀ lp.le lo.le 2
      rw [mul_pow,← pow_mul,Nat.mul_comm j, pow_mul,show (2:ℝ)^2=4 by norm_num] at hh
      linarith [show 0 < (4:ℝ)^j by positivity]
    · apply (mul_le_of_le_one_left e0 hu).trans
      apply he.trans
      apply mul_le_mul (by norm_num) (exp_monotone _) (exp_pos _).le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^j)]
  have h' : 2 ≤ z := by linarith
  have v : q*E ≤ 8*exp (-l) := by
    apply (mul_le_mul (far h') he e0 (by positivity)).trans
    rw [mul_mul_mul_comm,← exp_add,show (2:ℝ)*4=8 by norm_num]
    apply mul_le_mul_of_nonneg_left (exp_monotone _) (by norm_num)
    have aux : 13+2*z ≤ 8*z^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ (2:ℝ)^j),
      mul_le_mul_of_nonneg_right hi (sq_nonneg z),
      mul_le_mul_of_nonneg_left (show 1 ≤ z^2 by nlinarith) lp.le,lp]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,mul_pow,sq_abs,← pow_mul]
    have hv : q^2*D^2 ≤ 8*exp (-l) :=
      (mul_le_mul (show q^2 ≤ q by nlinarith) hd (sq_nonneg _) hq).trans v
    apply (mul_le_mul hv (fourthExp l lp.le) (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← exp_add]
    nlinarith [exp_monotone (show -l+l/2 ≤ 0 by linarith),exp_zero]
  · exact v.trans (mul_le_mul_of_nonneg_left (exp_monotone (by linarith)) (by norm_num))
end Ent
end
end

-- Scalar
section
open Real Polynomial
noncomputable section
namespace Ent

theorem scalar (l p r z H : ℝ) (m k j : ℕ) (hl : 128 ≤ l)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 < r) (hz : (2*p-1)*r = z)
    (hz' : 0 ≤ z) (hH : log (1+z) ≤ H) (hm : 0 < m) (hk : 0 < k)
    (hsize : 8192*l*r^2 ≤ m) (h : r^2 ≤ k)
    (lo : l < 256*(2:ℝ)^j) (hi : 128*(2:ℝ)^j ≤ l) :
    |err p r z m j| ≤ 200000/l^2 ∧
    cost p r z m k j ≤ 10^9*exp (l/2)+8*H^2/l := by
  have lp : 0 < l := by linarith
  obtain ⟨v1,v2⟩ := polynomialBranch p r z k j hp hu hk hz hz' h
  obtain ⟨a,b⟩ := probUnit m p r hp hu
  have far (hh : 2 ≤ z) : probSmall m p r ≤ 2*exp (-256*l*z^2) := by
    apply (probFar m p r z hp hu hm hr hz hh).trans
    apply mul_le_mul_of_nonneg_left (exp_monotone _) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg z)]
  obtain ⟨bd,be⟩ := polyBudget l z _ _ _ j hl hz' lo hi a b far v1
    (v2.trans (polyGrowth z hz' j)) (approx j z hz')
  have ex : exp (2*(√l*r)^2/m) ≤ 2 := by
    apply le_trans (b:=exp (1/2))
    · apply exp_monotone
      rw [div_le_iff₀ (by positivity),mul_pow,Real.sq_sqrt lp.le]
      linarith only [hsize,show 0 ≤ l*r^2 by positivity]
    have hh := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num at hh
    exact hh
  have e : (√l)^4 = l^2 := by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt lp.le]
  have m4 : momentAbs m p r z 4 ≤ 96/l^2 := by
    apply (absMoments p r z (√l) hp hu hz m hm (by positivity) 4).trans
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num [Nat.factorial]
    linarith
  constructor
  · apply (firstBound p r z m j hp hu hz').trans
    simp only [div_eq_mul_inv] at bd m4 ⊢
    linarith only [bd,m4,show 0 ≤ (l^2)⁻¹ by positivity]
  have m8 : momentAbs m p r z 8 ≤ 161280 := by
    apply (absMoments p r z (√l) hp hu hz m hm (by positivity) 8).trans
    rw [div_le_iff₀ (by positivity)]
    norm_num [Nat.factorial]
    linarith only [ex,one_le_pow₀ (show 1 ≤ √l by
      rw [Real.le_sqrt (by norm_num) lp.le]; linarith) (n:=8)]
  have rz : z ≤ r := by rw [← hz]; nlinarith
  let v := (r^2-z^2)/m
  have hv : 0 ≤ v := div_nonneg (by nlinarith) (by positivity)
  have hv1 : v ≤ 1/l := by
    unfold v
    rw [div_le_div_iff₀ (by positivity) lp]
    linarith only [hsize,show 0 ≤ l*r^2 by positivity,show 0 ≤ l*z^2 by positivity]
  have hv2 : v ≤ 1 := hv1.trans ((div_le_iff₀ lp).mpr (by linarith))
  have m4' : momentAbs m p r z 4 ≤ 96 :=
    m4.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  apply (secondBound p r z m k j hp hu hz' v rfl hv hv2).trans
  have hs := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 1+z)) hH 2
  have q := mul_le_mul hv1 hs (sq_nonneg _) (by positivity)
  rw [div_eq_mul_inv (8*H^2)]
  rw [div_eq_mul_inv] at q
  linarith only [be,q,m8,hv2,mul_le_mul_of_nonneg_left m4' hv,
    one_le_exp_iff.mpr (show 0 ≤ l/2 by positivity)]
end Ent
end
end

-- Finish
section
open Real Polynomial
noncomputable section
namespace Ent

theorem upperLog (S N l L x : ℝ) (hs : 1 ≤ S) (hl : 128 ≤ l) (hlp : 0 < L)
    (he : L^2 = 1024^2*l/N) (h : S^2*l ≤ N) (hx : 0 ≤ x) (hu : x ≤ 1) :
    log (1+x/L) ≤ log (exp 1*N/S) := by
  have sp : 0 < S := by linarith
  have h2 : S^2 ≤ N := by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg S)]
  have np : 0 < N := by nlinarith
  have hl' : S ≤ L*N := by
    apply (sq_le_sq₀ sp.le (by positivity)).mp
    rw [mul_pow,he,show 1024^2*l/N*N^2 = 1024^2*l*N by field_simp]
    linarith only [h2,np,mul_le_mul_of_nonneg_right hl np.le]
  apply log_le_log (by positivity)
  have h3 : x/L ≤ N/S := by rw [div_le_div_iff₀ hlp sp]; nlinarith
  have h4 : 1 ≤ N/S := by rw [le_div_iff₀ sp]; nlinarith
  rw [mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp 1) (by positivity : 0 ≤ N/S)]

theorem riskBudget (S N l L H : ℝ) (hs : 1 ≤ S) (hn : 0 < N) (hl : 0 < l)
    (he : L^2 = 1024^2*l/N) (el : exp l = S) :
    (S+1)*(L^2*(10^9*exp (l/2)+8*H^2/l)) + (S*(L*(200000/l^2)))^2 ≤
      10^20*(S^2/(N*l^3)+S/N*H^2) := by
  have sp : 0 < S := by linarith
  have hex : exp (l/2)*l^4 ≤ 384*S := by
    have hh := mul_le_mul_of_nonneg_left (fourthExp l hl.le) (exp_pos (l/2)).le
    rw [mul_left_comm,← exp_add,show l/2+l/2=l by ring,el] at hh
    exact hh
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (show S+1 ≤ 2*S by linarith) (by positivity : 0 ≤ L^2*(10^9*exp (l/2)+8*H^2/l))) _)
  rw [mul_pow S,mul_pow L,he]
  field_simp
  linarith only [hex,sp,
    show 0 ≤ H^2*l^3 by positivity]
end Ent

open Boundless.Problems.Curated.LdpEntropyMinimaxRate

theorem BR.solution : Boundless.Problems.Curated.LdpEntropyMinimaxRate.Goal := by
  apply Ent.pilotSuffices (10^20) (⌈exp 128⌉₊+4) (by norm_num) (by omega)
  intro n S a hn hs ha hu h
  have hs1 : (1:ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have sp : 0 < (S:ℝ) := by linarith
  have hl : 128 ≤ log S := by
    rw [Real.le_log_iff_exp_le sp]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈exp 128⌉₊ ≤ S by omega))
  have lp : 0 < log S := by linarith
  have ln : log S ≤ n := by
    have hn' : 0 ≤ (n:ℝ) := by positivity
    nlinarith only [h,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (S:ℝ)^2 by nlinarith) lp.le,
      mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) hn']
  obtain ⟨m,k,j,L,tot,hm,hk,hL,lo,hi,he,hk',hm'⟩ := Ent.setup n a _ ha hl ln
  let H := log (exp 1*(n*a^2)/S)
  refine ⟨m,k,j,L,200000/(log S)^2,10^9*exp (log S/2)+8*H^2/log S,
    tot,hm,hk,hL,by positivity,?_,?_⟩
  · intro x hx h1
    apply Ent.scalar _ _ _ _ _ _ _ _ hl _ _ (by positivity) _ (by positivity)
      (Ent.upperLog _ _ _ _ _ hs1 hl hL he h hx h1) hm hk hm' hk' lo hi
    · unfold Bits.rate
      positivity
    · unfold Bits.rate
      nlinarith
    · unfold Bits.rate
      field_simp
      ring
  · unfold cor3Bound
    rw [mul_assoc (exp 1)]
    exact Ent.riskBudget _ _ _ _ H hs1 (by positivity) lp he (exp_log sp)
end
end

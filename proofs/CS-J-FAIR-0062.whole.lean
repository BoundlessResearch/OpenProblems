/-
CS-J-FAIR-0062 (whole). Counterexample to existence for continuous utilities.
Han Wu (@mimaowang), with OpenAI Codex. The statement is due to Boundless Research.

Three agents share seven divisible items. Distance penalties extend the payoffs on
the designated bundles continuously to the cube. Every point of positive mass in
an efficient lottery is undominated. The lemma shapes confines these allocations
to home and three families with strictly positive parameter. The two-point trades
exclude certain pairs of families. In each remaining case at least one ex ante
envy inequality fails.
-/
import Boundless.Problems.Curated.DivisibleExAnteEnvyFreeParetoLottery
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Boundless.Problems.Curated.DivisibleExAnteEnvyFreeParetoLottery

namespace FairLottery
abbrev V := Fin 7 → ℝ
abbrev X := Fin 3 → V
abbrev U := Fin 3 → V → ℝ
abbrev Lot := Lottery 3 7
end FairLottery

/-! ### Bundles, preferences and feasible allocations -/

namespace FairLottery
noncomputable section

/-- Coordinates 0 through 2 label the bundles. The other four coordinates
tie the quantities in different bundles to the same parameter. -/
def a (t : ℝ) : V := ![1,0,0,t,0,1-t,t]
def b (t : ℝ) : V := ![0,1,0,1-t,1-t,0,0]
def c (t : ℝ) : V := ![0,0,1,0,t,t,1-t]
def d : V := ![2/3,2/3,2/3,0,0,0,0]
def e : V := ![1/3,1/3,1/3,1,1,1,1]

def home : X := ![0,d,e]
def line (t : ℝ) : X := ![a t,b t,c t]
def rev (t : ℝ) : X := ![c t,b t,a t]
def rot (t : ℝ) : X := ![c t,a t,b t]

def E (x y : V) : ℝ := ∑ i, |x i - y i|

theorem gap (x y : V) (i : Fin 7) : |x i - y i| ≤ E x y :=
  Finset.single_le_sum (f := fun k => |x k - y k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem posE (x y : V) : 0 ≤ E x y :=
  le_trans (abs_nonneg _) (gap x y 0)

theorem eqE {x y : V} (h : E x y ≤ 0) : x = y := by
  funext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((gap x y i).trans h))

@[simp] theorem selfE (x : V) : E x x = 0 := by simp [E]

def A (x : V) : ℝ :=
  max 0 (max (1/2 - 30 * E x d)
    (max (4/5 * x 3 - 30 * E x (a (x 3))) (x 4 - 30 * E x (c (x 4)))))

def pb (x : V) : ℝ := 1 - x 3 + 30 * E x (b (1 - x 3))
def pc (x : V) : ℝ := 1 - x 6 + 30 * E x (c (1 - x 6))
def pa (x : V) : ℝ := 1 - x 5 + 30 * E x (a (1 - x 5))
def B (x : V) : ℝ :=
  max (-(30 * E x d)^2) (max (-(pb x)^2) (max (-(pc x)^2) (-(9/10)*(pa x)^2)))

def C (x : V) : ℝ :=
  max (-4) (max (-1 - 30 * |1 - x 0|)
    (max (x 4 - 30 * E x (c (x 4))) (1 - 30 * E x e)))

def util : U := ![A,B,C]

theorem contU (i : Fin 3) : ContinuousOn (util i) (cube 7) := by
  apply Continuous.continuousOn
  have ha : Continuous a := continuous_pi fun j => by fin_cases j <;> simp [a] <;> fun_prop
  have hb : Continuous b := continuous_pi fun j => by fin_cases j <;> simp [b] <;> fun_prop
  have hc : Continuous c := continuous_pi fun j => by fin_cases j <;> simp [c] <;> fun_prop
  fin_cases i <;> simp [util]
  · unfold A E
    fun_prop
  · unfold B pb pc pa E
    fun_prop
  · unfold C E
    fun_prop

def Valid (x : X) := IsAllocation 3 7 x
theorem validHome : Valid home := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [home,d,e]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,home,d,e]

theorem validLine {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Valid (line t) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [line,a,b,c] <;> linarith
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ,line,a,b,c]

theorem validRev {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Valid (rev t) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [rev,a,b,c] <;> linarith
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ,rev,a,b,c]

theorem validRot {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Valid (rot t) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [rot,a,b,c] <;> linarith
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ,rot,a,b,c]

end
end FairLottery

/-! ### Local improvements of a lottery -/

namespace FairLottery
noncomputable section

def wd (p : Lot) (i j : Fin p.K) (δ : ℝ) (k : Fin p.K) : ℝ :=
  p.prob k - (if k = i then δ else 0) - (if k = j then δ else 0)

theorem sumwd (p : Lot) (i j : Fin p.K) (δ : ℝ) (f : Fin p.K → ℝ) :
    ∑ k, wd p i j δ k * f k = (∑ k, p.prob k * f k) - δ * f i - δ * f j := by
  simp [wd, sub_mul, Finset.sum_sub_distrib, ite_mul]

def change (p : Lot) (i j : Fin p.K) (δ : ℝ)
    (hδ : 0 < δ) (hi : δ + δ ≤ p.prob i) (hj : δ + δ ≤ p.prob j)
    (Y : X) (hy : Valid Y) : Lot where
  K := p.K + 1
  prob := Fin.cons (2 * δ) (wd p i j δ)
  alloc := Fin.cons Y p.alloc
  prob_nonneg := by
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp; linarith
    · simp only [Fin.cons_succ,wd]
      have hp := p.prob_nonneg l
      split_ifs <;> grind
  prob_sum := by
    simp [Fin.sum_univ_succ, wd, Finset.sum_sub_distrib, p.prob_sum]
    ring
  alloc_valid := by
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · simpa [Valid] using hy
    · simpa using p.alloc_valid l

theorem step (p : Lot) (i j : Fin p.K) (δ : ℝ)
    (hδ : 0 < δ) (hi : δ + δ ≤ p.prob i) (hj : δ + δ ≤ p.prob j)
    (Y : X) (hy : Valid Y) (l : Fin 3) :
    expected util (change p i j δ hδ hi hj Y hy) l l = expected util p l l +
      δ * (2 * util l (Y l) - (util l (p.alloc i l) + util l (p.alloc j l))) := by
  unfold expected
  change (∑ r : Fin (p.K+1), (Fin.cons (2*δ) (wd p i j δ) : Fin (p.K+1) → ℝ) r *
    util l ((Fin.cons Y p.alloc : Fin (p.K+1) → X) r l)) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [sumwd p i j δ (fun k => util l (p.alloc k l))]
  ring

/-- A simultaneous improvement on two support points, counting repetitions,
would give a Pareto improvement by moving the same small mass off both. -/
theorem two {p : Lot} (he : ParetoEfficient util p) {i j : Fin p.K}
    (hi : 0 < p.prob i) (hj : 0 < p.prob j)
    {Y : X} (hy : Valid Y)
    (ha : A (p.alloc i 0) + A (p.alloc j 0) ≤ 2 * A (Y 0))
    (hb : B (p.alloc i 1) + B (p.alloc j 1) ≤ 2 * B (Y 1))
    (hc : C (p.alloc i 2) + C (p.alloc j 2) ≤ 2 * C (Y 2)) :
    A (p.alloc i 0) + A (p.alloc j 0) = 2 * A (Y 0) ∧
    B (p.alloc i 1) + B (p.alloc j 1) = 2 * B (Y 1) ∧
    C (p.alloc i 2) + C (p.alloc j 2) = 2 * C (Y 2) := by
  let δ := min (p.prob i) (p.prob j) / 2
  have hd : 0 < δ := half_pos (lt_min hi hj)
  have h₁ : δ + δ ≤ p.prob i := (add_halves _).le.trans (min_le_left _ _)
  have h₂ : δ + δ ≤ p.prob j := (add_halves _).le.trans (min_le_right _ _)
  have g : ∀ l, util l (p.alloc i l) + util l (p.alloc j l) ≤ 2 * util l (Y l) := by
    intro l
    fin_cases l
    · exact ha
    · exact hb
    · exact hc
  have q := he (change p i j δ hd h₁ h₂ Y hy) (by
    intro l
    rw [step]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr (g l))))
  have m : ∀ l, util l (p.alloc i l) + util l (p.alloc j l) = 2 * util l (Y l) := by
    intro l
    have h := q l
    rw [step] at h
    refine le_antisymm (g l) (le_of_not_gt ?_)
    intro hlt
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ (mul_pos hd (sub_pos.mpr hlt)))
  exact ⟨m 0,m 1,m 2⟩

def Undom (x : X) : Prop :=
  ∀ y : X, Valid y → A (x 0) ≤ A (y 0) → B (x 1) ≤ B (y 1) → C (x 2) ≤ C (y 2) →
    A (x 0) = A (y 0) ∧ B (x 1) = B (y 1) ∧ C (x 2) = C (y 2)

theorem one {p : Lot} (he : ParetoEfficient util p) {i : Fin p.K}
    (hi : 0 < p.prob i) : Undom (p.alloc i) := by
  intro Y hy ha hb hc
  obtain ⟨f,g,h⟩ := two he hi hi hy (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

end
end FairLottery

/-! ### Utilities on the designated bundles -/

namespace FairLottery
noncomputable section

theorem diffE (x y : V) (i : Fin 7) : x i - y i ≤ E x y :=
  (le_abs_self _).trans (gap x y i)
theorem rdiffE (x y : V) (i : Fin 7) : y i - x i ≤ E x y := by
  linarith [abs_le.mp (gap x y i) |>.1]

theorem Bnon (x : V) : B x ≤ 0 := by
  unfold B
  simp only [max_le_iff]
  exact ⟨neg_nonpos.mpr (sq_nonneg _),neg_nonpos.mpr (sq_nonneg _),
    neg_nonpos.mpr (sq_nonneg _),mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)⟩

@[simp] theorem Ad : A d = 1/2 := by
  have h₁ := diffE d (a (d 3)) 1
  have h₂ := diffE d (c (d 4)) 1
  unfold A
  rw [selfE, show d 3 = 0 from rfl, show d 4 = 0 from rfl]
  norm_num [d,a,c] at h₁ h₂ ⊢
  constructor <;> linarith

@[simp] theorem Aa {t : ℝ} (ht : 0 ≤ t) (_hu : t ≤ 1) : A (a t) = 4/5*t := by
  have h₁ : 1 - 2/3 ≤ E (a t) d := diffE (a t) d 0
  have h₂ : 1 - 0 ≤ E (a t) (c 0) := diffE (a t) (c 0) 0
  unfold A
  rw [show a t 3 = t from rfl, show a t 4 = 0 from rfl, selfE,
    max_eq_left (a := 4/5*t - 30*0) (by linarith), max_eq_right (a := 1/2 - 30*_) (by linarith),
    max_eq_right (by linarith)]
  ring

@[simp] theorem Ac {t : ℝ} (ht : 0 ≤ t) (_hu : t ≤ 1) : A (c t) = t := by
  have h₁ : 1 - 2/3 ≤ E (c t) d := diffE (c t) d 2
  have h₂ : 1 - 0 ≤ E (c t) (a 0) := diffE (c t) (a 0) 2
  unfold A
  rw [show c t 3 = 0 from rfl, show c t 4 = t from rfl, selfE,
    max_eq_right (b := t - 30*0) (by linarith), max_eq_right (a := 1/2 - 30*_) (by linarith),
    max_eq_right (by linarith)]
  ring

@[simp] theorem Bd : B d = 0 := by
  refine le_antisymm (Bnon _) ?_
  exact (show 0 ≤ -(30 * E d d)^2 by simp).trans (le_max_left _ _)

theorem farD {x : V} (h : 1 - 2/3 ≤ E x d) : -(30 * E x d)^2 ≤ -2 := by
  nlinarith

theorem bSlope {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : -1 ≤ -(t^2) := by nlinarith

theorem costFar {r : ℝ} (h : 2 ≤ r) : -r^2 ≤ -2 ∧ -(9/10)*r^2 ≤ -2 := by
  constructor <;> nlinarith

theorem Ba {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : B (a t) = -(9/10)*t^2 := by
  have hd := farD (x := a t) (diffE (a t) d 0)
  have hb : 2 ≤ pb (a t) := by
    have h : 1 - 0 ≤ E (a t) (b (1-a t 3)) := diffE _ _ 0
    unfold pb
    linarith [show a t 3 = t from rfl]
  have hc : 2 ≤ pc (a t) := by
    have h : 1 - 0 ≤ E (a t) (c (1-a t 6)) := diffE _ _ 0
    unfold pc
    linarith [show a t 6 = t from rfl]
  have ha : pa (a t) = t := by
    unfold pa
    rw [show a t 5 = 1-t from rfl, sub_sub_cancel, selfE]; ring
  unfold B
  rw [ha]
  have h := (costFar hc).1
  have g := (costFar hb).1
  have u := bSlope ht hu
  rw [max_eq_right (b := -(9/10)*t^2) (by linarith),
    max_eq_right (b := -(9/10)*t^2) (by linarith), max_eq_right (by linarith)]

theorem Bb {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : B (b t) = -t^2 := by
  have hd := farD (x := b t) (diffE (b t) d 1)
  have hc : 2 ≤ pc (b t) := by
    have h : 1 - 0 ≤ E (b t) (c (1-b t 6)) := diffE _ _ 1
    unfold pc
    linarith [show b t 6 = 0 from rfl]
  have ha : 2 ≤ pa (b t) := by
    have h : 1 - 0 ≤ E (b t) (a (1-b t 5)) := diffE _ _ 1
    unfold pa
    linarith [show b t 5 = 0 from rfl]
  have hb : pb (b t) = t := by
    unfold pb
    rw [show b t 3 = 1-t from rfl, sub_sub_cancel, selfE]; ring
  unfold B
  rw [hb]
  have h := (costFar hc).1
  have g := (costFar ha).2
  have u := bSlope ht hu
  rw [max_eq_left (a := -t^2) (by apply max_le <;> linarith),
    max_eq_right (by linarith)]

theorem Bc {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : B (c t) = -t^2 := by
  have hd := farD (x := c t) (diffE (c t) d 2)
  have hb : 2 ≤ pb (c t) := by
    have h : 1 - 0 ≤ E (c t) (b (1-c t 3)) := diffE _ _ 2
    unfold pb
    linarith [show c t 3 = 0 from rfl]
  have ha : 2 ≤ pa (c t) := by
    have h : 1 - 0 ≤ E (c t) (a (1-c t 5)) := diffE _ _ 2
    unfold pa
    linarith [show c t 5 = t from rfl]
  have hc : pc (c t) = t := by
    unfold pc
    rw [show c t 6 = 1-t from rfl, sub_sub_cancel, selfE]; ring
  unfold B
  rw [hc]
  have h := (costFar hb).1
  have g := (costFar ha).2
  have u := bSlope ht hu
  rw [max_eq_left (a := -t^2) (by linarith),
    max_eq_right (b := -t^2) (by linarith), max_eq_right (by linarith)]

theorem Ctop {x : V} (hx : x 4 ≤ 1) : C x ≤ 1 := by
  unfold C
  simp only [max_le_iff]
  have g := posE x (c (x 4))
  have h := posE x e
  have j := abs_nonneg (1-x 0)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

@[simp] theorem Ce : C e = 1 := by
  apply le_antisymm (Ctop (show e 4 ≤ 1 from le_rfl))
  unfold C
  rw [selfE]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by norm_num)))

theorem Ca (t : ℝ) : C (a t) = -1 := by
  have h₁ : 1 - 1/3 ≤ E (a t) e := diffE (a t) e 0
  have h₂ : 1 - 0 ≤ E (a t) (c 0) := diffE (a t) (c 0) 0
  unfold C
  rw [show a t 4 = 0 from rfl, show a t 0 = 1 from rfl, sub_self, abs_zero,
    max_eq_left (a := -1 - 30 * 0) (by apply max_le <;> linarith), max_eq_right (by norm_num)]
  ring

theorem Cb {t : ℝ} (ht : 0 ≤ t) : C (b t) = -4 := by
  have h₁ : 1 - 1/3 ≤ E (b t) e := diffE (b t) e 1
  have h₂ : 1 - 0 ≤ E (b t) (c (1-t)) := diffE (b t) (c (1-t)) 1
  unfold C
  rw [show b t 4 = 1-t from rfl, show b t 0 = 0 from rfl,sub_zero,abs_one,
    max_eq_left (a := -4) (by simp only [max_le_iff]; refine ⟨?_,?_,?_⟩ <;> linarith)]

theorem Cc {t : ℝ} (ht : 0 ≤ t) : C (c t) = t := by
  have h₁ : 1 - 1/3 ≤ E (c t) e := diffE (c t) e 2
  unfold C
  rw [show c t 4 = t from rfl, show c t 0 = 0 from rfl,sub_zero,abs_one,selfE,
    max_eq_left (a := t - 30*0) (by linarith), max_eq_right (b := t - 30*0) (by linarith),
    max_eq_right (by linarith)]
  ring

@[simp] theorem A0 : A 0 = 0 := by
  have h₁ : 2/3 - 0 ≤ E 0 d := rdiffE 0 d 0
  unfold A
  refine max_eq_left ?_
  simp only [max_le_iff,Pi.zero_apply]
  exact ⟨by linarith,by linarith [posE 0 (a 0)],by linarith [posE 0 (c 0)]⟩

@[simp] theorem Ae : A e = 0 := by
  have h₁ : 2/3 - 1/3 ≤ E e d := rdiffE e d 0
  have h₂ : 1 - 1/3 ≤ E e (a 1) := rdiffE e (a 1) 0
  have h₃ : 1 - 1/3 ≤ E e (c 1) := rdiffE e (c 1) 2
  unfold A
  rw [show e 3 = 1 from rfl,show e 4 = 1 from rfl]
  exact max_eq_left (by simp only [max_le_iff]; refine ⟨?_,?_,?_⟩ <;> linarith)

end
end FairLottery

/-! ### Restrictions from the first three coordinates -/

namespace FairLottery
noncomputable section

def UnitBundle (x : V) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

theorem Apin {x : V} (hx : UnitBundle x) (h : 0 < A x) :
    (1/2 < x 0 ∧ 1/2 < x 1 ∧ 1/2 < x 2) ∨
    (9/10 < x 0 ∧ A x = 4/5*x 3 - 30*E x (a (x 3))) ∨
    (9/10 < x 2 ∧ A x = x 4 - 30*E x (c (x 4))) := by
  have g : A x = 0 ∨ A x = 1/2 - 30*E x d ∨
      A x = 4/5*x 3 - 30*E x (a (x 3)) ∨ A x = x 4 - 30*E x (c (x 4)) := by
    unfold A
    grind
  rcases g with h0|h0|h0|h0
  · linarith
  · left
    have u : ∀ i, d i = 2/3 → 1/2 < x i := by
      intro i hi
      linarith [(abs_le.mp (gap x d i)).1]
    exact ⟨u 0 rfl, u 1 rfl, u 2 rfl⟩
  · right; left
    have f := (abs_le.mp (gap x (a (x 3)) 0)).1
    rw [show a (x 3) 0 = 1 from rfl] at f
    exact ⟨by linarith [(hx 3).2],h0⟩
  · right; right
    have f := (abs_le.mp (gap x (c (x 4)) 2)).1
    rw [show c (x 4) 2 = 1 from rfl] at f
    exact ⟨by linarith [(hx 4).2],h0⟩

theorem Bcases (y : V) :
    B y = -(30*E y d)^2 ∨ B y = -(pb y)^2 ∨ B y = -(pc y)^2 ∨
      B y = -(9/10)*(pa y)^2 := by
  unfold B
  grind

theorem Bpin {y : V} (hy : UnitBundle y) (h : -2 < B y) :
    (1/2 < y 0 ∧ 1/2 < y 1 ∧ 1/2 < y 2) ∨
    (9/10 < y 1 ∧ B y = -(pb y)^2) ∨
    (9/10 < y 2 ∧ B y = -(pc y)^2) ∨
    (9/10 < y 0 ∧ B y = -(9/10)*(pa y)^2) := by
  rcases Bcases y with h0|h0|h0|h0
  · left
    have e₀ : 30 * E y d < 2 := by nlinarith
    have u : ∀ i, d i = 2/3 → 1/2 < y i := by
      intro i hi
      linarith [(abs_le.mp (gap y d i)).1]
    exact ⟨u 0 rfl, u 1 rfl, u 2 rfl⟩
  · right; left
    have p : pb y < 2 := by nlinarith
    have f := (abs_le.mp (gap y (b (1-y 3)) 1)).1
    rw [show b (1-y 3) 1 = 1 from rfl] at f
    unfold pb at p
    exact ⟨by linarith [(hy 3).2],h0⟩
  · right; right; left
    have p : pc y < 2 := by nlinarith
    have f := (abs_le.mp (gap y (c (1-y 6)) 2)).1
    rw [show c (1-y 6) 2 = 1 from rfl] at f
    unfold pc at p
    exact ⟨by linarith [(hy 6).2],h0⟩
  · right; right; right
    have p : pa y < 2 := by nlinarith
    have f := (abs_le.mp (gap y (a (1-y 5)) 0)).1
    rw [show a (1-y 5) 0 = 1 from rfl] at f
    unfold pa at p
    exact ⟨by linarith [(hy 5).2],h0⟩

theorem zeroB {y : V} (hy : UnitBundle y) (h : B y = 0) :
    y = d ∨ y = b 0 ∨ y = c 0 ∨ y = a 0 := by
  rcases Bcases y with h0|h0|h0|h0
  · left; apply eqE; nlinarith
  · right; left
    have p : pb y = 0 := by nlinarith
    unfold pb at p
    have g : 1-y 3 = 0 := by linarith [(hy 3).2,posE y (b (1-y 3))]
    rw [g] at p
    apply eqE; linarith
  · right; right; left
    have p : pc y = 0 := by nlinarith
    unfold pc at p
    have g : 1-y 6 = 0 := by linarith [(hy 6).2,posE y (c (1-y 6))]
    rw [g] at p
    apply eqE; linarith
  · right; right; right
    have p : pa y = 0 := by nlinarith
    unfold pa at p
    have g : 1-y 5 = 0 := by linarith [(hy 5).2,posE y (a (1-y 5))]
    rw [g] at p
    apply eqE; linarith

theorem oneC {z : V} (hz : UnitBundle z) (h : C z = 1) : z = e ∨ z = c 1 := by
  have g : C z = -4 ∨ C z = -1 - 30 * |1-z 0| ∨
      C z = z 4 - 30 * E z (c (z 4)) ∨ C z = 1 - 30 * E z e := by
    unfold C
    grind
  rcases g with h0|h0|h0|h0
  · linarith
  · linarith [abs_nonneg (1-z 0)]
  · right
    have f : z 4 = 1 := by linarith [(hz 4).2,posE z (c (z 4))]
    rw [f] at h0
    apply eqE; linarith
  · left; apply eqE; linarith

theorem Csmall {z : V} (hz : UnitBundle z) (g : z 2 ≤ 1/10) :
    C z ≤ -1 ∧ (z 0 ≤ 1/10 → C z ≤ -4) := by
  have h₁ := (abs_le.mp (gap z (c (z 4)) 2)).1
  have h₂ := (abs_le.mp (gap z e 2)).1
  rw [show c (z 4) 2 = 1 from rfl] at h₁
  rw [show e 2 = 1/3 from rfl] at h₂
  have h₃ := le_abs_self (1-z 0)
  unfold C
  constructor
  · simp only [max_le_iff]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [(hz 4).2, abs_nonneg (1-z 0)]
  · intro h
    simp only [max_le_iff]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [(hz 4).2]

theorem Cpos {z : V} (hz : UnitBundle z) (g : z 0 ≤ 1/10) : C z ≤ z 4 := by
  have h := (abs_le.mp (gap z e 0)).1
  rw [show e 0 = 1/3 from rfl] at h
  unfold C
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [(hz 4).1,posE z (c (z 4)), abs_nonneg (1-z 0)]

end
end FairLottery

/-! ### Undominated allocations when A gets zero -/

namespace FairLottery
noncomputable section

theorem total {w : X} (hw : Valid w) (j : Fin 7) :
    w 0 j + w 1 j + w 2 j = 1 := by
  have h := hw.2 j
  simp [Fin.sum_univ_succ] at h
  linarith

theorem parts {w : X} (hw : Valid w) (i : Fin 3) : UnitBundle (w i) := by
  intro j
  refine ⟨hw.1 i j, ?_⟩
  exact (Finset.single_le_sum (f := fun k => w k j) (fun k _ => hw.1 k j)
    (Finset.mem_univ i)).trans (hw.2 j).le

theorem uniqueThird {w v : X} (hw : Valid w) (hv : Valid v)
    (ha : w 0 = v 0) (hb : w 1 = v 1) : w = v := by
  funext i j
  have h := total hw j
  rw [ha,hb] at h
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · change w 2 j = v 2 j
    linarith [total hv j]

theorem isHome {w : X} (hw : Valid w) (he : Undom w) (h : A (w 0) ≤ 0) :
    w = home := by
  have q := he home validHome (by simpa [home] using h)
    (by simpa [home] using Bnon (w 1)) (by simpa [home] using Ctop ((parts hw 2 4).2))
  have hy : B (w 1) = 0 := q.2.1.trans Bd
  have hz : C (w 2) = 1 := q.2.2.trans Ce
  have u (j : Fin 7) : w 1 j + w 2 j ≤ 1 := by linarith [total hw j,hw.1 0 j]
  obtain ⟨hy',hz'⟩ : w 1 = d ∧ w 2 = e := by
    have f := And.intro (u 2) (And.intro (u 4) (And.intro (u 5) (u 6)))
    rcases zeroB (parts hw 1) hy with h₁|h₁|h₁|h₁ <;>
      rcases oneC (parts hw 2) hz with h₂|h₂ <;>
      norm_num [h₁,h₂,a,b,c,d,e] at f
    exact ⟨h₁,h₂⟩
  funext i j
  have f := total hw j
  rw [hy',hz'] at f
  have u' : d j + e j = 1 := by fin_cases j <;> norm_num [d,e]
  fin_cases i
  · change w 0 j = 0
    linarith
  · exact congrFun hy' j
  · exact congrFun hz' j

theorem upperA {x : V} (hx : UnitBundle x) : A x ≤ 1 := by
  unfold A
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith [(hx 3).2,(hx 4).2,posE x d,posE x (a (x 3)),posE x (c (x 4))]

theorem bNotLow {w : X} (hw : Valid w) (he : Undom w) (_hp : 0 < A (w 0)) :
    -2 < B (w 1) := by
  have hs : A (w 0) ≤ 4/5 ∨ C (w 2) ≤ -1 := by
    by_cases hc : 9/10 < w 0 2
    · right; exact (Csmall (parts hw 2) (by linarith [total hw 2,hw.1 1 2])).1
    left
    have e₀ := (abs_le.mp (gap (w 0) (c (w 0 4)) 2)).1
    rw [show c (w 0 4) 2 = 1 from rfl] at e₀
    unfold A
    simp only [max_le_iff]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [(parts hw 0 3).2,(parts hw 0 4).2,
      posE (w 0) d,posE (w 0) (a (w 0 3))]
  by_contra! g
  rcases hs with hl|hr
  · have vl := validLine (t:=1) zero_le_one le_rfl
    have u₁ : A (line 1 0) = 4/5*1 := Aa zero_le_one le_rfl
    have u₂ : B (line 1 1) = -(1:ℝ)^2 := Bb zero_le_one le_rfl
    have u₃ : C (line 1 2) = 1 := Cc zero_le_one
    have q := he _ vl (by linarith) (by linarith)
      (by linarith [Ctop (parts hw 2 4).2])
    linarith [q.2.1]
  · have vr := validRev (t:=1) zero_le_one le_rfl
    have u₁ : A (rev 1 0) = 1 := Ac zero_le_one le_rfl
    have u₂ : B (rev 1 1) = -(1:ℝ)^2 := Bb zero_le_one le_rfl
    have u₃ : C (rev 1 2) = -1 := Ca _
    have q := he _ vr (by linarith [upperA (parts hw 0)]) (by linarith) (by linarith)
    linarith [q.2.1]

end
end FairLottery

/-! ### Classification when A gets positive utility -/

namespace FairLottery
noncomputable section

theorem sqrtEq {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (he : r^2 = t^2) :
    r = t := by nlinarith

theorem pbBound (y : V) : max (1-y 3) (1-y 4) + 29 * E y (b (1-y 3)) ≤ pb y := by
  have u := (abs_le.mp (gap y (b (1-y 3)) 4)).1
  rw [show b (1-y 3) 4 = 1-(1-y 3) from rfl] at u
  unfold pb
  rcases le_total (1-y 3) (1-y 4) with v|v
  · rw [max_eq_right v]; linarith [posE y (b (1-y 3))]
  · rw [max_eq_left v]; linarith [posE y (b (1-y 3))]

theorem pbStrict {y : V} {t : ℝ} (hr : t ≤ max (1-y 3) (1-y 4)) (he : pb y = t) :
    y = b t := by
  have hy : y = b (1-y 3) := eqE (by linarith [pbBound y])
  have g := show E y (b (1-y 3)) ≤ 0 by linarith [pbBound y]
  unfold pb at he
  have h : 1-y 3 = t := by linarith [posE y (b (1-y 3))]
  rw [h] at hy
  exact hy

theorem regular {w : X} (hw : Valid w) (he : Undom w) (hp : 0 < A (w 0))
    (i : 9/10 < w 0 0) (f : A (w 0) = 4/5*w 0 3 - 30*E (w 0) (a (w 0 3)))
    (g : B (w 1) = -(pb (w 1))^2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ w = line t := by
  let t := max (1-w 1 3) (1-w 1 4)
  have h₁ : w 0 3 ≤ t := le_trans (by linarith [total hw 3,hw.1 2 3]) (le_max_left _ _)
  have h₂ : w 2 4 ≤ t := le_trans (by linarith [total hw 4,hw.1 0 4]) (le_max_right _ _)
  have hl : 0 < t := by linarith [posE (w 0) (a (w 0 3))]
  have hu : t ≤ 1 := max_le (by linarith [hw.1 1 3]) (by linarith [hw.1 1 4])
  have vb := validLine hl.le hu
  have aa : A (line t 0) = 4/5*t := Aa hl.le hu
  have bb : B (line t 1) = -t^2 := Bb hl.le hu
  have cc : C (line t 2) = t := Cc hl.le
  have hy : t ≤ pb (w 1) := by
    dsimp [t]
    linarith [pbBound (w 1),posE (w 1) (b (1-w 1 3))]
  have hz := Cpos (parts hw 2) (by linarith [total hw 0,hw.1 1 0])
  obtain ⟨qa,qb,_⟩ := he _ vb (by linarith [posE (w 0) (a (w 0 3))])
    (by nlinarith) (by linarith)
  have ex : w 0 = a (w 0 3) := eqE (by linarith)
  have tx : w 0 3 = t := by linarith [posE (w 0) (a (w 0 3))]
  rw [tx] at ex
  have ey := pbStrict (y:=w 1) (t:=t) le_rfl (sqrtEq hl.le hy (by linarith))
  exact ⟨t,hl,hu,uniqueThird hw vb ex ey⟩

theorem impossibleAC {w : X} (hw : Valid w) (he : Undom w)
    (f : A (w 0) = 4/5*w 0 3 - 30*E (w 0) (a (w 0 3)))
    (k : 9/10 < w 1 2) (g : B (w 1) = -(pc (w 1))^2) : False := by
  have ht := parts hw 0 6
  have u := (abs_le.mp (gap (w 0) (a (w 0 3)) 6)).1
  rw [show a (w 0 3) 6 = w 0 3 from rfl] at u
  have hy : w 0 6 ≤ pc (w 1) := by
    unfold pc
    linarith [total hw 6,hw.1 2 6,posE (w 1) (c (1 - w 1 6))]
  have hz := (Csmall (parts hw 2) (by linarith [total hw 2,hw.1 0 2])).1
  have q := he _ (validLine ht.1 ht.2)
    (by change A (w 0) ≤ A (a (w 0 6)); rw [Aa ht.1 ht.2]; linarith [posE (w 0) (a (w 0 3))])
    (by change B (w 1) ≤ B (b (w 0 6)); rw [Bb ht.1 ht.2]; nlinarith [ht.1])
    (by change C (w 2) ≤ C (c (w 0 6)); rw [Cc ht.1]; linarith [ht.1])
  have fz := q.2.2.trans (Cc ht.1)
  linarith [ht.1]

theorem reversed {w : X} (hw : Valid w) (he : Undom w) (hp : 0 < A (w 0))
    (i : 9/10 < w 0 2) (f : A (w 0) = w 0 4 - 30*E (w 0) (c (w 0 4)))
    (g : B (w 1) = -(pb (w 1))^2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ w = rev t := by
  let t := w 0 4
  have hx := posE (w 0) (c (w 0 4))
  have hl : 0 < t := by unfold t; linarith
  have hu : t ≤ 1 := (parts hw 0 4).2
  have vb := validRev hl.le hu
  have aa : A (rev t 0) = t := Ac hl.le hu
  have bb : B (rev t 1) = -t^2 := Bb hl.le hu
  have cc : C (rev t 2) = -1 := Ca t
  have hy : t ≤ max (1-w 1 3) (1-w 1 4) :=
    le_trans (by unfold t; linarith [total hw 4,hw.1 2 4]) (le_max_right _ _)
  have hy' : t ≤ pb (w 1) := by
    linarith [pbBound (w 1),posE (w 1) (b (1-w 1 3))]
  have hz := (Csmall (parts hw 2) (by linarith [total hw 2,hw.1 1 2])).1
  change A (w 0) = t - 30*E (w 0) (c t) at f
  change 0 ≤ E (w 0) (c t) at hx
  obtain ⟨qa,qb,_⟩ := he _ vb (by linarith) (by nlinarith) (by linarith)
  have ex : w 0 = c t := eqE (by linarith)
  have ey := pbStrict hy (sqrtEq hl.le hy' (by linarith))
  exact ⟨t,hl,hu,uniqueThird hw vb ex ey⟩

theorem rotated {w : X} (hw : Valid w) (he : Undom w) (hp : 0 < A (w 0))
    (i : 9/10 < w 0 2) (f : A (w 0) = w 0 4 - 30*E (w 0) (c (w 0 4)))
    (k : 9/10 < w 1 0) (g : B (w 1) = -(9/10)*(pa (w 1))^2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ w = rot t := by
  let t := w 0 5
  have hx := posE (w 0) (c (w 0 4))
  have u := (abs_le.mp (gap (w 0) (c (w 0 4)) 5)).1
  rw [show c (w 0 4) 5 = w 0 4 from rfl] at u
  change -(E (w 0) (c (w 0 4))) ≤ t - w 0 4 at u
  have hl : 0 < t := by linarith
  have hu : t ≤ 1 := (parts hw 0 5).2
  have vb := validRot hl.le hu
  have aa : A (rot t 0) = t := Ac hl.le hu
  have bb : B (rot t 1) = -(9/10)*t^2 := Ba hl.le hu
  have cc : C (rot t 2) = -4 := Cb hl.le
  have hv : t ≤ 1-w 1 5 := by unfold t; linarith [total hw 5,hw.1 2 5]
  have hy : t ≤ pa (w 1) := by
    unfold pa; linarith [posE (w 1) (a (1-w 1 5))]
  have hz := (Csmall (parts hw 2) (by linarith [total hw 2,hw.1 1 2])).2
    (by linarith [total hw 0,hw.1 0 0])
  obtain ⟨qa,qb,_⟩ := he _ vb (by linarith) (by nlinarith) (by linarith)
  have ex : w 0 = c (w 0 4) := eqE (by linarith)
  have tx : w 0 4 = t := by linarith
  rw [tx] at ex
  have py := sqrtEq hl.le hy (by linarith)
  unfold pa at py
  have ey : w 1 = a (1-w 1 5) := eqE (by linarith)
  have ty : 1-w 1 5 = t := by linarith [posE (w 1) (a (1-w 1 5))]
  rw [ty] at ey
  exact ⟨t,hl,hu,uniqueThird hw vb ex ey⟩

def On (F : ℝ → X) (w : X) := ∃ t, 0 < t ∧ t ≤ 1 ∧ w = F t

theorem shapes {w : X} (hw : Valid w) (he : Undom w) :
    w = home ∨ On line w ∨ On rev w ∨ On rot w := by
  rcases le_or_gt (A (w 0)) 0 with h|h
  · exact Or.inl (isHome hw he h)
  have hB := Bpin (parts hw 1) (bNotLow hw he h)
  have k (j : Fin 7) : w 0 j + w 1 j ≤ 1 := by linarith [total hw j,hw.1 2 j]
  have k₀ := k 0
  have k₁ := k 1
  have k₂ := k 2
  right
  rcases Apin (parts hw 0) h with ⟨v₀,v₁,v₂⟩|⟨a₀,f⟩|⟨a₂,f⟩
  · rcases hB with ⟨v₀,v₁,v₂⟩|⟨z₀,z₁⟩|⟨z₀,z₁⟩|⟨z₀,z₁⟩ <;> linarith
  · rcases hB with ⟨v₀,v₁,v₂⟩|⟨_,g⟩|⟨b₂,g⟩|⟨z₀,z₁⟩
    · linarith
    · exact Or.inl (regular hw he h a₀ f g)
    · exact (impossibleAC hw he f b₂ g).elim
    · linarith
  · rcases hB with ⟨v₀,v₁,v₂⟩|⟨_,g⟩|⟨z₀,z₁⟩|⟨b₀,g⟩
    · linarith
    · exact Or.inr (Or.inl (reversed hw he h a₂ f g))
    · linarith
    · exact Or.inr (Or.inr (rotated hw he h a₂ f b₀ g))

end
end FairLottery

/-! ### Incompatible support points -/

namespace FairLottery
noncomputable section

/-- The home allocation cannot coexist with either allocation in which A gets c. -/
theorem noCross {p : Lot} (he : ParetoEfficient util p) {i j : Fin p.K}
    (hi : 0 < p.prob i) (hj : 0 < p.prob j) (hh : p.alloc i = home)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (ha : A (p.alloc j 0) = t)
    (hb : B (p.alloc j 1) ≤ -(9/10)*t^2) (hc : C (p.alloc j 2) ≤ -1) : False := by
  let s := 5/8*t
  have hs : 0 ≤ s := by unfold s; linarith
  have hs' : s ≤ 1 := by unfold s; linarith
  have a₀ : A (p.alloc i 0) = 0 := by rw [hh]; exact A0
  have b₀ : B (p.alloc i 1) = 0 := by rw [hh]; exact Bd
  have c₀ : C (p.alloc i 2) = 1 := by rw [hh]; exact Ce
  have aa : A (line s 0) = 4/5*s := Aa hs hs'
  have bb : B (line s 1) = -s^2 := Bb hs hs'
  have cc : C (line s 2) = s := Cc hs
  have b' : B (p.alloc i 1) + B (p.alloc j 1) < 2*B (line s 1) := by
    rw [b₀,bb]
    unfold s
    nlinarith
  exact b'.ne (two he hi hj (validLine hs hs') (by rw [a₀,ha,aa]; unfold s; linarith)
    b'.le (by linarith)).2.1

theorem homeSupport {p : Lot} (he : ParetoEfficient util p) {i j : Fin p.K}
    (hi : 0 < p.prob i) (hj : 0 < p.prob j) (hh : p.alloc i = home) :
    p.alloc j = home ∨ On line (p.alloc j) := by
  rcases shapes (p.alloc_valid j) (one he hj) with h|h|⟨t,ht,hu,h⟩|⟨t,ht,hu,h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    apply noCross he hi hj hh ht hu
    · rw [h]; exact Ac ht.le hu
    · rw [h]; change B (b t) ≤ _; rw [Bb ht.le hu]; nlinarith
    · rw [h]; exact (Ca t).le
  · exfalso
    apply noCross he hi hj hh ht hu
    · rw [h]; exact Ac ht.le hu
    · rw [h]; exact (Ba ht.le hu).le
    · rw [h]; change C (b t) ≤ _; rw [Cb ht.le]; norm_num

/-- Rotated and unpermuted allocations cannot coexist either. -/
theorem noMix {p : Lot} (he : ParetoEfficient util p) {i j : Fin p.K}
    (hi : 0 < p.prob i) (hj : 0 < p.prob j)
    (hl : On line (p.alloc i)) (hr : On rot (p.alloc j)) : False := by
  obtain ⟨s,hs,hs',h⟩ := hl
  obtain ⟨t,ht,ht',g⟩ := hr
  let u := (4/5*s+t)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hu' : u ≤ 1 := by unfold u; linarith
  have hc : C (p.alloc i 2) + C (p.alloc j 2) < 2*C (rev u 2) := by
    rw [h,g]
    change C (c s) + C (b t) < 2*C (a u)
    rw [Cc hs.le,Cb ht.le,Ca]
    linarith
  apply hc.ne
  refine (two he hi hj (validRev hu hu') ?_ ?_ hc.le).2.2
  · rw [h,g]
    change A (a s) + A (c t) ≤ 2*A (c u)
    rw [Aa hs.le hs', Ac ht.le ht',Ac hu hu']
    unfold u; linarith
  · rw [h,g]
    change B (b s) + B (a t) ≤ 2*B (b u)
    rw [Bb hs.le hs',Ba ht.le ht',Bb hu hu']
    unfold u; nlinarith [sq_nonneg (t-s)]

end
end FairLottery

/-! ### The envy inequalities -/

namespace FairLottery
noncomputable section

theorem positive (p : Lot) : ∃ i, 0 < p.prob i := by
  by_contra! h
  have g : ∑ i, p.prob i = 0 :=
    Finset.sum_eq_zero fun i _ => le_antisymm (h i) (p.prob_nonneg i)
  linarith [p.prob_sum]

theorem noGain {p : Lot} (f : X → ℝ)
    (h : ∑ k, p.prob k * f (p.alloc k) ≤ 0)
    (hg : ∀ k, 0 < p.prob k → 0 ≤ f (p.alloc k)) {i : Fin p.K}
    (hi : 0 < p.prob i) : f (p.alloc i) ≤ 0 := by
  have H : p.prob i * f (p.alloc i) ≤ 0 := by
    apply le_trans _ h
    refine Finset.single_le_sum (f:=fun k => p.prob k * f (p.alloc k)) (fun k _ => ?_) (Finset.mem_univ i)
    rcases (p.prob_nonneg k).eq_or_lt with v|v
    · rw [← v, zero_mul]
    · exact mul_nonneg v.le (hg k v)
  exact le_of_not_gt fun q => (mul_pos hi q).not_ge H

theorem excludeHome {p : Lot} (he : ParetoEfficient util p) (hf : EnvyFree util p)
    (i : Fin p.K) (hi : 0 < p.prob i) (hh : p.alloc i = home) : False := by
  have hf₂ := hf 0 2
  have le : (∑ k, p.prob k * (A (p.alloc k 2) - A (p.alloc k 0))) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    exact hf₂
  have weak (j : Fin p.K) (hj : 0 < p.prob j) : 0 ≤ A (p.alloc j 2) - A (p.alloc j 0) := by
    rcases homeSupport he hi hj hh with h|⟨t,ht,hu,h⟩
    · rw [h]; change 0 ≤ A e - A 0; simp
    · rw [h]; change 0 ≤ A (c t) - A (a t); rw [Ac ht.le hu,Aa ht.le hu]; linarith
  have all (j : Fin p.K) (hj : 0 < p.prob j) : p.alloc j = home := by
    rcases homeSupport he hi hj hh with h|⟨t,ht,hu,h⟩
    · exact h
    have v := noGain (p:=p) (fun w => A (w 2) - A (w 0)) le weak hj
    rw [h] at v
    change A (c t) - A (a t) ≤ 0 at v
    rw [Ac ht.le hu,Aa ht.le hu] at v
    linarith
  have le' : (∑ k, p.prob k * (A (p.alloc k 1) - A (p.alloc k 0))) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    exact hf 0 1
  have v := noGain (p:=p) (fun w => A (w 1) - A (w 0)) le' (by
    intro j hj
    rw [all j hj]; change 0 ≤ A d - A 0; rw [Ad,A0]; norm_num) hi
  rw [hh] at v
  change A d - A 0 ≤ 0 at v
  rw [Ad,A0] at v; norm_num at v

theorem excludeRot {p : Lot} (he : ParetoEfficient util p) (hf : EnvyFree util p)
    (i : Fin p.K) (hi : 0 < p.prob i) (hr : On rot (p.alloc i)) : False := by
  have le : (∑ k, p.prob k * (C (p.alloc k 0) - C (p.alloc k 2))) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    exact hf 2 0
  have g (j : Fin p.K) (hj : 0 < p.prob j) : 0 < C (p.alloc j 0) - C (p.alloc j 2) := by
    rcases shapes (p.alloc_valid j) (one he hj) with h|h|⟨t,ht,_,h⟩|⟨t,ht,_,h⟩
    · exact (excludeHome he hf j hj h).elim
    · exact (noMix he hj hi h hr).elim
    · rw [h]; change 0 < C (c t) - C (a t); rw [Cc ht.le,Ca]; linarith
    · rw [h]; change 0 < C (c t) - C (b t); rw [Cc ht.le,Cb ht.le]; linarith
  exact (g i hi).not_ge (noGain (p:=p) (fun w => C (w 0) - C (w 2)) le
    (fun j hj => (g j hj).le) hi)

/-- On the remaining support B strictly prefers an even chance at A's and C's
bundles. Thus B must envy at least one of them ex ante. -/
theorem incompatible (p : Lot) (hf : EnvyFree util p) (he : ParetoEfficient util p) : False := by
  have le : (∑ k, p.prob k * ((B (p.alloc k 0) - B (p.alloc k 1)) +
      (B (p.alloc k 2) - B (p.alloc k 1)))) ≤ 0 := by
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    exact add_nonpos (sub_nonpos.mpr (hf 1 0)) (sub_nonpos.mpr (hf 1 2))
  have g (j : Fin p.K) (hj : 0 < p.prob j) :
      0 < (B (p.alloc j 0) - B (p.alloc j 1)) + (B (p.alloc j 2) - B (p.alloc j 1)) := by
    rcases shapes (p.alloc_valid j) (one he hj) with h|⟨t,ht,hu,h⟩|⟨t,ht,hu,h⟩|h
    · exact (excludeHome he hf j hj h).elim
    · rw [h]
      change 0 < (B (a t) - B (b t)) + (B (c t) - B (b t))
      rw [Ba ht.le hu,Bb ht.le hu,Bc ht.le hu]
      nlinarith
    · rw [h]
      change 0 < (B (c t) - B (b t)) + (B (a t) - B (b t))
      rw [Ba ht.le hu,Bb ht.le hu,Bc ht.le hu]
      nlinarith
    · exact (excludeRot he hf j hj h).elim
  obtain ⟨i,hi⟩ := positive p
  exact (g i hi).not_ge (noGain (p:=p)
    (fun w => (B (w 0) - B (w 1)) + (B (w 2) - B (w 1))) le
    (fun j hj => (g j hj).le) hi)

end
end FairLottery

theorem BR.solution : ¬ Boundless.Problems.Curated.DivisibleExAnteEnvyFreeParetoLottery.Goal := by
  intro h
  obtain ⟨p,hf,he⟩ := h 3 7 (by decide) (by decide) FairLottery.util FairLottery.contU
  exact FairLottery.incompatible p hf he

/-- The catalogue uses this name to route refutations to the negated challenge. -/
theorem BR.disproof : ¬ Boundless.Problems.Curated.DivisibleExAnteEnvyFreeParetoLottery.Goal :=
  BR.solution

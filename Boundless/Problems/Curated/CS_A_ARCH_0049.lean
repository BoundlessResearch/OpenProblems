import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0049.
namespace Boundless.Curated.CS_A_ARCH_0049
namespace Power
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def cost (m v a b c z : K) := (m-z)*a + (v-z)*b + z*c
def choice (m v a b c : K) := if c ≤ a+b then min m v else 0


def certificateGoal : Prop := ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m v a b c z u w : K) (_hm : z ≤ m) (_hv : z ≤ v)
    (_hz : 0 ≤ z) (_ha : u ≤ a) (_hb : w ≤ b) (_hc : u+w ≤ c),
    m*u+v*w ≤ cost m v a b c z

def tightGoal : Prop := ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m v a b c : K),
    ∃ u w, u ≤ a ∧ w ≤ b ∧ u+w ≤ c ∧
      m*u+v*w = cost m v a b c (choice m v a b c)
end Power
namespace Cross
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def time (c b x : K) := max c (b/x)
def fused (x : ℚ) := min (time 5 1 x) (time 2 5 x)
def separate (x : ℚ) := min (time 3 3 x) (time 1 7 x)


def intervalsGoal : Prop := ∀ (x : ℚ) (_hx : 0 < x),
    fused x < separate x ↔ x < 3/5 ∨ (5/3 < x ∧ x < 7/2)
end Cross
namespace Fluid
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
structure Clock (K : Type) [Field K] [LinearOrder K] where
  allowed : K → K → Prop
  freq : K → K → K
  pos : ∀ x y, allowed x y → 0 < freq x y
  convex : ∀ x y u v t, allowed x y → allowed u v → 0 ≤ t → t ≤ 1 →
    allowed (t*x+(1-t)*u) (t*y+(1-t)*v)
  concave : ∀ x y u v t, allowed x y → allowed u v → 0 ≤ t → t ≤ 1 →
    t*freq x y+(1-t)*freq u v ≤ freq (t*x+(1-t)*u) (t*y+(1-t)*v)

inductive Mix (f : Clock K) : K → K → K → Prop
| point {x y} (h : f.allowed x y) : Mix f x y (1/f.freq x y)
| merge {x y u v p q t} (a : Mix f x y p) (b : Mix f u v q)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    Mix f (t*x+(1-t)*u) (t*y+(1-t)*v) (t*p+(1-t)*q)


def deadlineGoal : Prop := ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : Clock K) (m v mem T : K),
    (∃ C p : K, 0 < C ∧ Mix f (m/C) (v/C) p ∧ max mem (C*p) ≤ T) ↔
    ∃ C : K, 0 < C ∧ f.allowed (m/C) (v/C) ∧
      max mem (C*(1/f.freq (m/C) (v/C))) ≤ T

def peakGoal : Prop := ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c d t L : K) (_hb : 0 ≤ b) (_hd : 0 ≤ d)
    (_he : t*(a-b*t) = t*(c-d*t)) (_hl : 0 ≤ a-2*b*t)
    (_hr : c-2*d*t ≤ 0 ∨ t = L) (z : K) (_hz : z ≤ L),
    min (z*(a-b*z)) (z*(c-d*z)) ≤ t*(a-b*t)
end Fluid
namespace Guard
def good (y x : ℚ) : Prop := (y = 0 ∧ x = 0) ∨ 2^52 * |y-x| < |x|


def sharpGoal : Prop := ∀ (y r : ℚ) (_hr : 0 ≤ r),
    (∀ x, |y-x| ≤ r → good y x) ↔ (y = 0 ∧ r = 0) ∨ (2^52+1)*r < |y|

def halfQuantumGoal : Prop := ∀ (k : ℤ), ¬ good (2*(k:ℚ)) 1
end Guard
namespace Bell
open Finset
variable {S A : Type} [Fintype S]
structure Model (S A : Type) where
  legal : S → A → Prop
  price : S → A → ℚ
  prob : S → A → S → ℚ
  nonneg : ∀ s a t, 0 ≤ prob s a t
  rank : S → ℕ
  next : ∀ s a t, 0 < prob s a t → rank t < rank s

def step (m : Model S A) (v : S → ℚ) (s : S) (a : A) :=
  m.price s a + ∑ t, m.prob s a t * v t

end Bell
namespace Panel
structure HW where
  M : ℕ
  N : ℕ
  K : ℕ
  s : ℕ
  L1 : ℕ
  L2 : ℕ
  bound : ℕ
  carry : ℕ
  rateRatio : ℚ
  l1Ratio : ℚ
  soloM : ℚ
  soloV : ℚ
  dual : ℚ
abbrev Tile (h : HW) := Fin h.M × Fin h.N × Fin h.K × Fin h.K
def legal (h : HW) (f : Bool) (t : Tile h) : Prop :=
  let m := t.1.val+1
  let n := t.2.1.val+1
  let k := t.2.2.1.val+1
  let r := t.2.2.2.val+1
  let space := (if f then 4 else 8)*m*n
  m ∣ h.M ∧ n ∣ h.N ∧ k ∣ h.K ∧ r ∣ k ∧
    (m+n)*r+space ≤ h.L1 ∧ (m+n)*k+space ≤ h.L2 ∧
    h.carry+r*h.bound^2 ≤ 2^31-1
instance (h : HW) (f : Bool) (t : Tile h) : Decidable (legal h f t) := by
  unfold legal
  dsimp
  infer_instance

def menu (h : HW) (f : Bool) := Finset.univ.filter (legal h f)
def matrix (h : HW) : ℚ := (h.s:ℚ)*h.M*h.N*h.K
def reductions (h : HW) (t : Tile h) : ℚ := matrix h / ((t.2.2.2.val:ℚ)+1)
def traffic (h : HW) (f : Bool) (t : Tile h) : ℚ :=
  matrix h * (1/((t.1.val:ℚ)+1)+1/((t.2.1.val:ℚ)+1)) +
    4*h.s*h.M*h.N + (if f then 0 else 8*reductions h t)
def vector (h : HW) (t : Tile h) := reductions h t * h.rateRatio
def floorTime (h : HW) (f : Bool) (t : Tile h) : ℚ :=
  let z := if f then Power.choice (matrix h) (vector h t) h.soloM h.soloV h.dual else 0
  max (traffic h f t / h.l1Ratio)
    (Power.cost (matrix h) (vector h t) h.soloM h.soloV h.dual z)
def score (h : HW) (f : Bool) (x : ℚ) (t : Tile h) :=
  Cross.time (floorTime h f t) (traffic h f t) x

def run (h : HW) (f : Bool) (x : ℚ) (t : Tile h) (z : ℚ) :=
  max (max (traffic h f t / h.l1Ratio)
    (Power.cost (matrix h) (vector h t) h.soloM h.soloV h.dual z)) (traffic h f t / x)
def valid (h : HW) (f : Bool) (t : Tile h) (z : ℚ) :=
  0 ≤ z ∧ z ≤ matrix h ∧ z ≤ vector h t ∧ (f = false → z = 0)


def globalGoal : Prop := ∀ (h : HW) (f : Bool) (x : ℚ) (_ok : (menu h f).Nonempty)
    (_hm : 0 ≤ matrix h) (_hv : ∀ t, 0 ≤ vector h t),
    ∃ t z, legal h f t ∧ valid h f t z ∧ run h f x t z = score h f x t ∧
      ∀ u w, legal h f u → valid h f u w → run h f x t z ≤ run h f x u w

def windowGoal : Prop := ∀ (h : HW) (x : ℚ) (_hx : 0 < x) (t u : Tile h)
    (_ft : legal h true t) (_lu : legal h false u)
    (_a : ∀ i, legal h true i → score h true x t ≤ score h true x i)
    (_b : ∀ j, legal h false j → score h false x u ≤ score h false x j),
    score h true x t < score h false x u ↔
    ∃ i, legal h true i ∧ ∀ j, legal h false j →
      (floorTime h true i < floorTime h false j ∨ floorTime h true i*x < traffic h false j) ∧
      (traffic h true i < floorTime h false j*x ∨ traffic h true i < traffic h false j)
end Panel
namespace Bell
open Finset
variable {S A : Type} [Fintype S] [Fintype A]

def attainGoal : Prop := ∀ (S A : Type) [Fintype S] [Fintype A] (m : Model S A) (_live : ∀ s, ∃ a, m.legal s a),
    ∃ v : S → ℚ, (∀ s a, m.legal s a → v s ≤ step m v s a) ∧
      (∀ s, ∃ a, m.legal s a ∧ v s = step m v s a) ∧
      ∀ w, (∀ s, ∃ a, m.legal s a ∧ w s = step m w s a) → ∀ s, v s ≤ w s
end Bell

def OpenProblem : Prop :=
  Power.certificateGoal ∧
  Power.tightGoal ∧
  Cross.intervalsGoal ∧
  Fluid.deadlineGoal ∧
  Fluid.peakGoal ∧
  Guard.sharpGoal ∧
  Guard.halfQuantumGoal ∧
  Panel.globalGoal ∧
  Panel.windowGoal ∧
  Bell.attainGoal
end Boundless.Curated.CS_A_ARCH_0049

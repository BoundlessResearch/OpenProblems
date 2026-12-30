import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unique Games on the Hypercube via SDP with Triangle Inequalities

Formalization of the triangle-inequality SDP conjecture for Unique Games on the `d`-dimensional
hypercube `Q_d` from Agarwal, Kindler, Kolla, and Trevisan (*Unique Games on the Hypercube*,
`arXiv:1405.1374`, 2014/2015).

For general alphabet size `q ≥ 2`, `TriangleUGSDPSol` models standard Unique Games SDP vector
solutions augmented with `ℓ₂²` triangle inequalities on `{0, v₀} ∪ {v_{u, a}}`. For `q = 2`
(Max-2-LIN over `ℤ₂`), the paper separately states the equivalent Goemans–Williamson plus triangle
inequalities (`GW+`) formulation in Definition 5.1 and Conjecture 5.4.
-/

namespace DriveCurated.Batch205.TC1079

/-- Vertices of the `d`-dimensional Boolean hypercube `Q_d = {0, 1}^d`. -/
abbrev HypercubeVertex (d : ℕ) := Fin d → Bool

/-- Neighbor of `u` obtained by flipping coordinate `i : Fin d`. -/
def flipBit {d : ℕ} (u : HypercubeVertex d) (i : Fin d) : HypercubeVertex d :=
  Function.update u i (!u i)

/-- Canonical set of undirected edges `(u, i)` of `Q_d`, oriented from `u i = false` to
`flipBit u i`. -/
def hypercubeEdges (d : ℕ) : Finset (HypercubeVertex d × Fin d) :=
  Finset.univ.filter (fun p => p.1 p.2 = false)

/-- Unique Games instance on the `d`-dimensional hypercube with alphabet `Fin q`. -/
structure HypercubeUG (d q : ℕ) where
  perm : HypercubeVertex d → Fin d → Equiv.Perm (Fin q)

/-- Number of edges of `Q_d` satisfied by labeling `f : HypercubeVertex d → Fin q`. -/
def ugSatEdges {d q : ℕ} (U : HypercubeUG d q) (f : HypercubeVertex d → Fin q) : ℕ :=
  ((hypercubeEdges d).filter (fun e => U.perm e.1 e.2 (f e.1) = f (flipBit e.1 e.2))).card

/-- Fraction of hypercube edges satisfied by labeling `f`. -/
noncomputable def ugSatFrac {d q : ℕ} (U : HypercubeUG d q)
    (f : HypercubeVertex d → Fin q) : ℝ :=
  (ugSatEdges U f : ℝ) / ((hypercubeEdges d).card : ℝ)

/-- Euclidean inner product on `Fin m → ℝ`. -/
noncomputable def dotR {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i * y i

/-- Squared Euclidean norm on `Fin m → ℝ`. -/
noncomputable def sqNormR {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  dotR x x

/-- Squared Euclidean distance on `Fin m → ℝ`. -/
noncomputable def sqDistR {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i - y i) ^ 2

/-- Membership in the finite set of SDP vector points `{0, v₀} ∪ {vec u a}`. -/
def IsSDPPoint {d q m : ℕ} (v0 : Fin m → ℝ)
    (vec : HypercubeVertex d → Fin q → Fin m → ℝ) (w : Fin m → ℝ) : Prop :=
  w = 0 ∨ w = v0 ∨ ∃ u a, w = vec u a

/-- SDP solution in dimension `m` for Unique Games instance `U` augmented with `ℓ₂²` triangle
inequalities across all triples in `{0, v₀} ∪ {vec u a}`. -/
structure TriangleUGSDPSol {d q : ℕ} (U : HypercubeUG d q) (m : ℕ) where
  v0 : Fin m → ℝ
  vec : HypercubeVertex d → Fin q → Fin m → ℝ
  unit_v0 : sqNormR v0 = 1
  sum_eq_v0 : ∀ u : HypercubeVertex d, (∑ a : Fin q, vec u a) = v0
  orth : ∀ (u : HypercubeVertex d) (a b : Fin q), a ≠ b → dotR (vec u a) (vec u b) = 0
  l2_triangle : ∀ x y z : Fin m → ℝ,
    IsSDPPoint v0 vec x → IsSDPPoint v0 vec y → IsSDPPoint v0 vec z →
      sqDistR x z ≤ sqDistR x y + sqDistR y z

/-- SDP objective value (satisfied-edge fraction) of `TriangleUGSDPSol` solution `X`. -/
noncomputable def ugsdpSatFrac {d q m : ℕ} (U : HypercubeUG d q)
    (X : TriangleUGSDPSol U m) : ℝ :=
  (∑ e ∈ hypercubeEdges d, ∑ a : Fin q,
    dotR (X.vec e.1 a) (X.vec (flipBit e.1 e.2) (U.perm e.1 e.2 a))) /
    ((hypercubeEdges d).card : ℝ)

/-- Agarwal–Kindler–Kolla–Trevisan (2014/2015) conjecture: the standard Unique Games SDP
augmented with `ℓ₂²` triangle inequalities refutes Unique Games instances on the unweighted
hypercube `Q_d` near satisfiability `1 - ε`. -/
def HypercubeUniqueGamesTriangleSDPConjecture : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ (d q m : ℕ), 1 ≤ d → 2 ≤ q →
        ∀ (U : HypercubeUG d q) (X : TriangleUGSDPSol U m),
          1 - ε ≤ ugsdpSatFrac U X →
            ∃ f : HypercubeVertex d → Fin q, 1 - η ≤ ugSatFrac U f

theorem triangleSDP_nonneg_dot {d q m : ℕ} {U : HypercubeUG d q}
    (X : TriangleUGSDPSol U m) (x z : Fin m → ℝ)
    (hx : IsSDPPoint X.v0 X.vec x) (hz : IsSDPPoint X.v0 X.vec z) :
    0 ≤ dotR x z := by
  have htri := X.l2_triangle x 0 z hx (Or.inl rfl) hz
  have hid : sqDistR x 0 + sqDistR 0 z - sqDistR x z = 2 * dotR x z := by
    rw [sqDistR, sqDistR, sqDistR, dotR, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (x i - (0 : ℝ)) ^ 2 + ((0 : ℝ) - z i) ^ 2 - (x i - z i) ^ 2 = 2 * (x i * z i)
    ring
  linarith

/-- One-dimensional unit vector for embedding an integral labeling into `TriangleUGSDPSol U 1`. -/
def integralV0 : Fin 1 → ℝ := fun _ => 1

/-- Indicator vectors in `Fin 1 → ℝ` corresponding to an integral labeling `f`. -/
def integralVec {d q : ℕ} (f : HypercubeVertex d → Fin q) :
    HypercubeVertex d → Fin q → Fin 1 → ℝ :=
  fun u a _ => if f u = a then 1 else 0

theorem integral_isTriangleUGSDPSol {d q : ℕ} (f : HypercubeVertex d → Fin q) :
    sqNormR integralV0 = 1 ∧
    (∀ u : HypercubeVertex d, (∑ a : Fin q, integralVec f u a) = integralV0) ∧
    (∀ (u : HypercubeVertex d) (a b : Fin q), a ≠ b →
      dotR (integralVec f u a) (integralVec f u b) = 0) ∧
    (∀ x y z : Fin 1 → ℝ,
      IsSDPPoint integralV0 (integralVec f) x →
      IsSDPPoint integralV0 (integralVec f) y →
      IsSDPPoint integralV0 (integralVec f) z →
        sqDistR x z ≤ sqDistR x y + sqDistR y z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sqNormR, dotR, Fin.sum_univ_one]
    simp [integralV0]
  · intro u
    ext i
    rw [Finset.sum_apply]
    dsimp [integralVec, integralV0]
    exact Fintype.sum_ite_eq (f u) (fun _ => (1 : ℝ))
  · intro u a b hab
    rw [dotR, Fin.sum_univ_one]
    change (if f u = a then (1 : ℝ) else 0) * (if f u = b then (1 : ℝ) else 0) = 0
    by_cases ha : f u = a
    · simp [ha, hab]
    · simp [ha]
  · have h01 : ∀ w : Fin 1 → ℝ,
        IsSDPPoint integralV0 (integralVec f) w → w 0 = 0 ∨ w 0 = 1 := by
      intro w hw
      rcases hw with rfl | rfl | ⟨u, a, rfl⟩
      · left; rfl
      · right; rfl
      · by_cases h : f u = a <;> simp [integralVec, h]
    intro x y z hx hy hz
    rcases h01 x hx with hx0 | hx0 <;>
      rcases h01 y hy with hy0 | hy0 <;>
      rcases h01 z hz with hz0 | hz0 <;>
      simp only [sqDistR, Fin.sum_univ_one, hx0, hy0, hz0] <;>
      norm_num

/-- Packaging an integral labeling `f` as a `TriangleUGSDPSol U 1`. -/
noncomputable def integralTriangleUGSDPSol {d q : ℕ} (U : HypercubeUG d q)
    (f : HypercubeVertex d → Fin q) : TriangleUGSDPSol U 1 where
  v0 := integralV0
  vec := integralVec f
  unit_v0 := (integral_isTriangleUGSDPSol f).1
  sum_eq_v0 := (integral_isTriangleUGSDPSol f).2.1
  orth := (integral_isTriangleUGSDPSol f).2.2.1
  l2_triangle := (integral_isTriangleUGSDPSol f).2.2.2

theorem integral_ugsdpSatFrac_eq {d q : ℕ} (U : HypercubeUG d q)
    (f : HypercubeVertex d → Fin q) :
    ugsdpSatFrac U (integralTriangleUGSDPSol U f) = ugSatFrac U f := by
  rw [ugsdpSatFrac, ugSatFrac]
  congr 1
  calc
    ∑ e ∈ hypercubeEdges d, ∑ a : Fin q,
        dotR ((integralTriangleUGSDPSol U f).vec e.1 a)
          ((integralTriangleUGSDPSol U f).vec (flipBit e.1 e.2) (U.perm e.1 e.2 a))
      = ∑ e ∈ hypercubeEdges d,
          if U.perm e.1 e.2 (f e.1) = f (flipBit e.1 e.2) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        have hdot : ∀ a : Fin q,
            dotR ((integralTriangleUGSDPSol U f).vec e.1 a)
              ((integralTriangleUGSDPSol U f).vec (flipBit e.1 e.2) (U.perm e.1 e.2 a)) =
            if f e.1 = a then
              (if U.perm e.1 e.2 a = f (flipBit e.1 e.2) then (1 : ℝ) else 0)
            else 0 := by
          intro a
          rw [dotR, Fin.sum_univ_one]
          change (if f e.1 = a then (1 : ℝ) else 0) *
              (if f (flipBit e.1 e.2) = U.perm e.1 e.2 a then (1 : ℝ) else 0) =
            if f e.1 = a then
              (if U.perm e.1 e.2 a = f (flipBit e.1 e.2) then (1 : ℝ) else 0)
            else 0
          by_cases ha : f e.1 = a
          · by_cases hb : U.perm e.1 e.2 a = f (flipBit e.1 e.2)
            · simp [ha, hb]
            · have hb' : ¬ f (flipBit e.1 e.2) = U.perm e.1 e.2 a := fun h => hb h.symm
              simp [ha, hb, hb']
          · simp [ha]
        rw [Finset.sum_congr rfl (fun a _ => hdot a)]
        exact Fintype.sum_ite_eq (f e.1)
          (fun a => if U.perm e.1 e.2 a = f (flipBit e.1 e.2) then (1 : ℝ) else 0)
    _ = (ugSatEdges U f : ℝ) := by
        rw [ugSatEdges, Finset.sum_boole]

end DriveCurated.Batch205.TC1079

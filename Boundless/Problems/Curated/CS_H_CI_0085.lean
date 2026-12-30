import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
namespace Boundless.Curated.CS_H_CI_0085
namespace Clip
open Real
noncomputable section
def coin (p : ℝ) (i : Bool) := if i then p else 1-p
def iid (n : ℕ) (p : ℝ) (x : Fin n → Bool) := ∏ i, coin p (x i)
end
end Clip
namespace Marginal
noncomputable def cut (x t : ℝ) : ℝ := if x ≤ t then 1 else 0
end Marginal
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Robust
noncomputable section
open Marginal
variable {n : ℕ}
def hits (x : Fin n → ℝ) (t : ℝ) := ∑ i, cut (x i) t
variable (τ : Set.Ioo (0:ℝ) 1)
def crosses (x : Fin n → ℝ) := Finset.univ.filter (fun i => (n:ℝ)*τ.val ≤ hits x (x i))
def med (_hn : 0 < n) (x : Fin n → ℝ) := if h : (crosses τ x).Nonempty then (crosses τ x).inf' h x else 0
def margin (F : ℝ → ℝ) (m h b : ℝ) :=
  F (m-h) ≤ τ.val-b ∧ τ.val+b ≤ F (m+h)
end
end Robust
namespace Robust
open MeasureTheory Marginal
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
structure Arm (μ : Measure Ω) (n : ℕ) where
  X : Ω → Fin n → ℝ
  F : ℝ → ℝ
  meas : ∀ i, Measurable (fun ω => X ω i)
  prob : ∀ i t, μ.real {ω | X ω i ≤ t} = F t
  pair : ∀ i j, i ≠ j → ∀ t, μ.real {ω | X ω i ≤ t ∧ X ω j ≤ t} = (F t)^2
end
end Robust
namespace Robust
open MeasureTheory Real
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def eps (n : ℕ) := 4/√n
variable (τ : Set.Ioo (0:ℝ) 1)
def edge := min τ.val (1-τ.val)
def regular (F : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  ∀ h : ℝ, 0 < h → h^k/4 ≤ edge τ → margin τ F x h (h^k/4)
def radius (n : ℕ) (flat : Bool) := if flat then √(4*eps n) else 4*eps n
end
end Robust
namespace Robust
open Clip Real
noncomputable section
variable {n : ℕ}
def fail (p : ℝ) (g : (Fin n → Bool) → ℝ) (x h : ℝ) :=
  ∑ z, if h < |g z-x| then iid n p z else 0
end
end Robust
namespace Robust
open Clip Real Marginal
noncomputable section
def outcome (d : ℝ) (i : Bool) : ℝ := if i then 0 else d
def dist (d p t : ℝ) := ∑ i, coin p i * cut (outcome d i) t
variable (τ : Set.Ioo (0:ℝ) 1)
def quantileAt (F : ℝ → ℝ) (x : ℝ) :=
  τ.val ≤ F x ∧ ∀ t < x, F t < τ.val
def tilt (n : ℕ) : ℝ := 1/(4*√n)
def sep (n : ℕ) (flat : Bool) := if flat then √(4*(edge τ*tilt n)) else 4*(edge τ*tilt n)
end
end Robust
namespace Robust
open Clip Real
noncomputable section
variable {n : ℕ}
def feed (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (d : ℝ) (z : Fin n → Bool) :=
  g (outcome d ∘ z) (fun _ => 0)
variable (τ : Set.Ioo (0:ℝ) 1)
def hard (n : ℕ) (d : ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :=
  let u := edge τ*tilt n
  (∀ i, |outcome d i| ≤ 1) ∧ quantileAt τ (dist 0 1) 0 ∧
  quantileAt τ (dist d (τ.val+u)) 0 ∧ quantileAt τ (dist d (τ.val-u)) d ∧
  1/8 ≤ max (fail (τ.val+u) (feed g d) 0 (d/4)) (fail (τ.val-u) (feed g d) d (d/4))
end
end Robust
namespace Robust
open Clip Marginal
noncomputable section
variable {n : ℕ}
def observed (d : ℝ) (z : Fin n → Bool) (i : Fin n) : Bool × ℝ × ℝ :=
  (z i,if z i then d else 0,0)
def conditionalRisk (p d target : ℝ) (g : (Fin n → Bool × ℝ × ℝ) → ℝ) :=
  ∑ z, if 1/4 < |g (observed d z)-target| then iid n p z else 0
end
end Robust
open Robust MeasureTheory Marginal
def OpenProblem : Prop :=
  (∀ {n : ℕ} (τ : Set.Ioo (0:ℝ) 1) (hn : 0 < n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    med τ hn (x ∘ σ) = med τ hn x) ∧
  (∀ {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (A B : Arm μ n) (_hn : 0 < n) (t : ℝ),
    μ.real {ω | 2*eps n < |hits (A.X ω) t/n-hits (B.X ω) t/n-(A.F t-B.F t)|} ≤ 1/32) ∧
  (∀ {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Set.Ioo (0:ℝ) 1) (A B : Arm μ n) (hn : 0 < n) (_small : eps n ≤ edge τ) (x y : ℝ) (flat : Bool)
    (_ha : regular τ A.F x (if flat then 2 else 1)) (_hb : regular τ B.F y (if flat then 2 else 1)),
    μ.real {ω | 2*radius n flat < |med τ hn (A.X ω)-med τ hn (B.X ω)-(x-y)|}
      ≤ 1/16) ∧
  (∀ {n : ℕ} (τ : Set.Ioo (0:ℝ) 1) (_hn : 0 < n) (flat : Bool)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    let d := sep τ n flat
    let k := if flat then 2 else 1
    hard τ n d g ∧ regular τ (dist d (τ.val+edge τ*tilt n)) 0 k ∧
    regular τ (dist d (τ.val-edge τ*tilt n)) d k ∧ regular τ (dist 0 1) 0 k) ∧
  (∀ {n : ℕ} (τ : Set.Ioo (0:ℝ) 1) (_hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    hard τ n 1 g) ∧
  (∀ {n : ℕ} (τ : Set.Ioo (0:ℝ) 1) (_hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    let u := edge τ*tilt n
    1/8 ≤ max (fail (τ.val+u) (feed g 1) (dist 1 (τ.val+u) 0 - dist 0 1 0) (u/2))
      (fail (τ.val-u) (feed g 1) (dist 1 (τ.val-u) 0 - dist 0 1 0) (u/2))) ∧
  (∀ {n : ℕ} (τ : Set.Ioo (0:ℝ) 1) (p : ℝ) (_hp : 0 < p) (_small : n*p ≤ 1/4) (_up : p ≤ 1)
    (g : (Fin n → Bool × ℝ × ℝ) → ℝ),
    (∀ d : ℝ, quantileAt τ (cut d) d ∧ ∀ k, regular τ (cut d) d k) ∧
    3/4 ≤ max (conditionalRisk p 0 (0-0) g) (conditionalRisk p 1 (1-0) g) ∧
    3/4 ≤ max (conditionalRisk p 0 (cut 0 0-cut 0 0) g)
      (conditionalRisk p 1 (cut 1 0-cut 0 0) g))
end Boundless.Curated.CS_H_CI_0085

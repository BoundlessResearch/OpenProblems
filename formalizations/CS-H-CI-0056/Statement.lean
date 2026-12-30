import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0056
noncomputable section
variable {I : Type} [Fintype I]
def target (p y : I → ℝ) := ∑ i, p i*y i
def drift (p q : I → ℝ) := ∑ i, |q i-p i|
def variance (v q : I → ℝ) := ∑ i, v i*(q i)^2
def clamp (p v : I → ℝ) (a b : ℝ) (i : I) :=
  max (a/v i) (min (p i) (b/v i))

open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω]
structure Noise (I Ω : Type) [Fintype Ω] where
  μ : Ω → ℝ
  pos : ∀ o, 0 ≤ μ o
  one : ∑ o, μ o = 1
  z : Ω → I → ℝ
  center : ∀ i, ∑ o, μ o * z o i = 0
  v : I → ℝ
  diag : ∀ i, ∑ o, μ o * (z o i)^2 = v i
  off : ∀ i j, i ≠ j → ∑ o, μ o * (z o i * z o j) = 0

def miss (N : Noise I Ω) (p q y : I → ℝ) (r : ℝ) :=
  ∑ o, if r < |target q y + target q (N.z o) - target p y| then N.μ o else 0


/-- A13. Fixed weights, bounded stratum effects and a finite sampling law. -/
def OpenProblem : Prop :=
  (∀ {I : Type} [Fintype I] (p q : I → ℝ),
    IsGreatest {r | ∃ y : I → ℝ, (∀ i, |y i| ≤ 1) ∧ r = |target q y-target p y|}
      (drift p q)) ∧
  (∀ {I : Type} [Fintype I] (p : I → ℝ) (_hp : ∀ i, 0 ≤ p i) (_one : ∑ i, p i = 1)
    (k : I → ℝ) (_hk : ∀ i, k i = 0 ∨ k i = 1)
    (m : ℝ) (_hm : m = ∑ i, p i*k i) (_pos : 0 < m),
    drift p (fun i => p i*k i/m) = 2*(1-m)) ∧
  (∀ {I : Type} [Fintype I] (p v : I → ℝ) (_hp : ∀ i, 0 ≤ p i) (_one : ∑ i, p i = 1)
    (_hv : ∀ i, 0 < v i) (L : ℝ) (_hl : 0 ≤ L),
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, 0 ≤ clamp p v a (a+L) i) ∧
      ∑ i, clamp p v a (a+L) i = 1) ∧
  (∀ {I : Type} [Fintype I] (p v : I → ℝ) (_hv : ∀ i, 0 < v i) (a b : ℝ) (_hab : a ≤ b)
    (_h : ∑ i, clamp p v a b i = 1) (r : I → ℝ) (_hr : ∑ i, r i = 1),
    let q := clamp p v a b
    variance v q + (b-a)*(drift p q-drift p r) + variance v (r-q) ≤ variance v r) ∧
  (∀ {I : Type} [Fintype I] (p v : I → ℝ) (_hv : ∀ i, 0 < v i) (a b : ℝ) (_hab : a ≤ b)
    (_h : ∑ i, clamp p v a b i = 1) (r : I → ℝ) (_hr : ∑ i, r i = 1)
    (_hd : drift p r ≤ drift p (clamp p v a b)) (_ne : r ≠ clamp p v a b),
    variance v (clamp p v a b) < variance v r) ∧
  (∀ {I : Type} [Fintype I] (p e v : I → ℝ) (_hv : ∀ i, 0 < v i)
    (scale : ℝ) (_h : ∀ i, v i * (p i * e i * (1-e i)) = scale)
    (m : ℝ) (_hm : m = ∑ i, p i * e i * (1-e i)) (_pos : 0 < m)
    (r : I → ℝ) (_hr : ∑ i, r i = 1),
    let q := fun i => p i * e i * (1-e i) / m
    variance v r = scale / m + variance v (r-q)) ∧
  (∀ {I Ω : Type} [Fintype I] [Fintype Ω] (N : Noise I Ω) (p q y : I → ℝ),
    ∑ o, N.μ o * (target q y + target q (N.z o) - target p y)^2 =
      variance N.v q + (target q y-target p y)^2) ∧
  (∀ {I Ω : Type} [Fintype I] [Fintype Ω] (N : Noise I Ω) (p q : I → ℝ) (r : ℝ) (_hr : 0 < r),
    (∀ y, (∀ i, |y i| ≤ 1) → miss N p q y (drift p q+r) ≤ variance N.v q / r^2) ∧
    ∃ y, (∀ i, |y i| ≤ 1) ∧
      ∀ s, s+r ≤ drift p q → 1 - variance N.v q / r^2 ≤ miss N p q y s)
end
end Boundless.Curated.CS_H_CI_0056

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0061
noncomputable section
def cap (t p : ℝ) := min p t / t
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
def coin (p : ℝ) (i : Bool) := if i then p else 1-p
def iid (n : ℕ) (p : ℝ) (x : Fin n → Bool) := ∏ i, coin p (x i)
def rate (n : ℕ) (t : ℝ) := min 1 (1/((n:ℝ)*t))
variable {Ω J : Type} [Fintype Ω] [Fintype J] {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
def freq (B : Ω → ℝ) (x : Fin n → Ω) := (∑ i, B (x i)) / n
def series (d : J → ℝ) (t c : ℝ) (v : J → ℝ) := c + ∑ j, d j * cap t (v j)
def plug (B : J → Ω → ℝ) (d : J → ℝ) (t c : ℝ) (x : Fin n → Ω) :=
  series d t c (fun j => freq (B j) x)
variable {I : Type} [Fintype I]
def feasible (p : I → ℝ) (t : ℝ) : Set (I → ℝ) :=
  {w | w ∈ Set.Icc 0 p ∧ ∑ i, w i = t}
noncomputable def cost (x w : I → ℝ) (t : ℝ) := (∑ i, w i * x i) / t
noncomputable def risk (p : I → ℝ) (t : ℝ) (x : I → ℝ) :=
  sInf ((fun w => cost x w t) '' feasible p t)
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1

structure Support (I : Type) where
  S : I → Set ℝ
  l : I → ℝ
  u : I → ℝ
  low : ∀ i, IsLeast (S i) (l i)
  high : ∀ i, IsGreatest (S i) (u i)

def grid (x : I → ℝ) (B : J → I → ℝ) (d : J → ℝ) (c : ℝ) :=
  (∀ i, x i = c - ∑ j, d j * B j i) ∧
  ∀ j, d j ≠ 0 → ∀ i k, B j i = 1 → B j k = 0 → x i < x k

def lowPair (D : ℝ) (i : Bool) := if i then -D else 0


/-- Compatible lower-tail values for the effect support in each stratum. -/
def values (P : Law I) (t : ℝ) (A : Support I) :=
  {v | ∃ x, (∀ i, x i ∈ A.S i) ∧ v = risk P.p t x}

/-- B8. Identification, sampling error and a matching two-stratum obstruction. -/
def OpenProblem : Prop :=
  (∀ {I : Type} [Fintype I] (P : Law I) (t : ℝ), 0 < t → t ≤ 1 →
    ∀ A : Support I, IsLeast (values P t A) (risk P.p t A.l) ∧
      IsGreatest (values P t A) (risk P.p t A.u)) ∧
  (∀ {I J : Type} [Fintype I] [Fintype J] (P : Law I) (A : Support I)
    (B : J → I → ℝ) (a b : J → ℝ) (c d t : ℝ), 0 < t → t ≤ 1 →
    (∀ j i, B j i = 0 ∨ B j i = 1) → grid A.l B a c → grid A.u B b d →
    ∀ n : ℕ, 0 < n →
    err (draws n P.p) (plug B (a-b) t (d-c)) (risk P.p t A.u - risk P.p t A.l)
      ≤ (∑ j, |a j-b j|)^2 * rate n t) ∧
  (∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ D : ℝ, 0 ≤ D →
    ∀ g : (Fin n → Bool) → ℝ, ∃ p ∈ Set.Icc (0:ℝ) 1,
      D^2 * rate n t / 128 ≤ err (iid n p) g
        (risk (coin p) t 0 - risk (coin p) t (lowPair D)))
end
end Boundless.Curated.CS_H_CI_0061

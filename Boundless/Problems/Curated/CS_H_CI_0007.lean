import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393, assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0007
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
def coin (p : ℝ) (i : Bool) := if i then p else 1-p
end
end Clip
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
variable {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Marginal
noncomputable section
def cut (x t : ℝ) : ℝ := if x ≤ t then 1 else 0
abbrev Pair (n : ℕ) (Ω : Type) := (Fin n → Ω) × (Fin n → Ω)
end
end Marginal
namespace Marginal
open Clip
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω]
def cdf (y p : Ω → ℝ) (t : ℝ) := ∑ i, p i * cut (y i) t
def count (y : Ω → ℝ) (x : Fin n → Ω) (t : ℝ) := ∑ i, cut (y (x i)) t
end
end Marginal
namespace Marginal
open Clip
noncomputable section
variable {n : ℕ} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
def law (p : Ω → ℝ) (q : Λ → ℝ) (z : (Fin n → Ω) × (Fin n → Λ)) :=
  draws n p z.1 * draws n q z.2
def estimate (y : Ω → ℝ) (w : Λ → ℝ) (z : (Fin n → Ω) × (Fin n → Λ)) (t : ℝ) :=
  (count y z.1 t-count w z.2 t)/n
def dte (y p : Ω → ℝ) (w q : Λ → ℝ) (t : ℝ) := cdf y p t-cdf w q t
abbrev Sample (n : ℕ) := (Fin n → Bool) × (Fin n → Unit)
def binary (i : Bool) : ℝ := if i then 0 else 1
def fixed (_ : Unit) : ℝ := 1
def ctrl (_ : Unit) : ℝ := 1
def quantile {Ω : Type} [Fintype Ω] (y p : Ω → ℝ) (a t : ℝ) :=
  a ≤ cdf y p t ∧ ∀ s < t, cdf y p s < a
end
end Marginal
open Clip Marginal
/-- A16. Independent marginal samples, with arbitrary atoms. -/
def OpenProblem : Prop :=
  (∀ {n : ℕ} {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (_hn : 0 < n) (y p : Ω → ℝ) (w q : Λ → ℝ)
    (_hp : ∀ i, 0 ≤ p i) (_sp : ∑ i, p i = 1)
    (_hq : ∀ i, 0 ≤ q i) (_sq : ∑ i, q i = 1)
    (T : (Fin n → Ω) × (Fin n → Λ) → ℝ),
    ∑ z, law p q z * (estimate y w z (T z)-dte y p w q (T z))^2 ≤ 32/n) ∧
  (∀ (n : ℕ) (_hn : 0 < n) (g : Sample n → ℝ → ℝ),
    ∃ p ∈ Set.Icc (0:ℝ) 1, 1/(128*n:ℝ) ≤
    err (law (coin p) ctrl) (fun z => g z 0) (dte binary (coin p) fixed ctrl 0)) ∧
  (∀ (n : ℕ) (a : ℝ) (_ha : 0 < a) (_hu : a < 1)
    (g : Pair n Bool → ℝ) (r : ℝ)
    (_bound : ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ x y, quantile binary (coin p) a x →
      quantile binary (coin q) a y → err (law (coin p) (coin q)) g (x-y) ≤ r),
    1 ≤ r) ∧
  (∀ {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (n : ℕ) (y p : Ω → ℝ) (w q : Λ → ℝ)
    (a x z : ℝ), 0 < a → a < 1 → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∑ i, p i = 1) → (∑ i, q i = 1) →
    (∀ i, y i ∈ Set.Icc (0:ℝ) 1) → (∀ i, w i ∈ Set.Icc (0:ℝ) 1) →
    quantile y p a x → quantile w q a z →
    err (law (n:=n) p q) (fun _ => 0) (x-z) ≤ 1)
end Boundless.Curated.CS_H_CI_0007

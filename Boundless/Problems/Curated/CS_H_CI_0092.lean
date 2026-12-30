import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0092
namespace Bundle
noncomputable section
variable {d : ℕ}
abbrev Group (d : ℕ) := Finset (Fin d)
def predSet (π : Equiv.Perm (Fin d)) (i : Fin d) :=
  Finset.univ.filter fun j => π j < π i
def shap (v : Group d → ℝ) (i : Fin d) :=
  (∑ π : Equiv.Perm (Fin d), (v (insert i (predSet π i))-v (predSet π i))) /
    Fintype.card (Equiv.Perm (Fin d))
def coeff (a : Fin d → ℝ) (S : Group d) :=
  ∑ i, a i * shap (fun T => if S = T then 1 else 0) i
variable {I : Type} [Fintype I]
def budget (c s : I → ℝ) := ∑ i, |c i| *s i
def alloc (c s : I → ℝ) (i : I) := |c i| *s i / budget c s
def dir (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1
end
end Bundle
namespace Bundle
open Real
noncomputable section
def trim (t x : ℝ) := if |x| ≤ t then x else 0
def threshold (n : ℕ) (p : ℝ) := (n:ℝ)^(1/p)
end
end Bundle
namespace Bundle
open Real MeasureTheory
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}
def clipped (X : Fin n → Ω → ℝ) (t : ℝ) (i : Fin n) (ω : Ω) := trim t (X i ω)
def estimate (X : Fin n → Ω → ℝ) (t : ℝ) (w : Ω) := (∑ i, clipped X t i w)/n
end
end Bundle
namespace Bundle
open Real
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ}
def spike (c s : I → ℝ) (t : ℝ) (i : I) := dir (c i)*s i*t
def chance (n : ℕ) : ℝ := 1/(2*n)
def mass (n : ℕ) (z : Fin n → Bool) := ∏ j, if z j then chance n else 1-chance n
def table (c s : I → ℝ) (t : ℝ) (z : Fin n → Bool) (j : Fin n) (i : I) :=
  if z j then spike c s t i else 0
end
end Bundle
namespace Bundle
open MeasureTheory
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] {n : ℕ} [MeasurableSpace Ω]
def score (c s : I → ℝ) (J : Fin n → Ω → I) (Y : Fin n → Ω → ℝ) (i : Fin n) (w : Ω) :=
  dir (c (J i w)) * Y i w / s (J i w)
def cell (J : Fin n → Ω → I) (i : Fin n) (j : I) (f : Ω → ℝ) (w : Ω) :=
  if J i w = j then f w else 0
structure Design (μ : Measure Ω) (J : Fin n → Ω → I) (Y : Fin n → Ω → ℝ)
    (c s v : I → ℝ) (p : ℝ) : Prop where
  freq : ∀ i j, μ.real {w | J i w = j} = alloc c s j
  meas : ∀ i, Measurable (score c s J Y i)
  first : ∀ i j, Integrable (cell J i j (score c s J Y i)) μ
  mean : ∀ i j, (∫ w, cell J i j (Y i) w ∂μ) = alloc c s j * v j
  finite : ∀ i j, Integrable (cell J i j (fun w => |score c s J Y i w| ^ p)) μ
  moment : ∀ i j, (∫ w, cell J i j (fun w => |Y i w| ^ p) w ∂μ) ≤ alloc c s j * (s j)^p
  pair : ∀ i k, i ≠ k → ∀ t : ℝ,
    (∫ w, clipped (score c s J Y) t i w * clipped (score c s J Y) t k w ∂μ) =
    (∫ w, clipped (score c s J Y) t i w ∂μ)*(∫ w, clipped (score c s J Y) t k w ∂μ)
end
end Bundle
namespace Bundle
open MeasureTheory
noncomputable section
variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def contrast (a : Fin d → ℝ) (v : Group d → ℝ) := ∑ i, a i * shap v i
def report (a : Fin d → ℝ) (s : Group d → ℝ) (p : ℝ)
    (J : Fin n → Ω → Group d) (Y : Fin n → Ω → ℝ) (w : Ω) :=
  budget (coeff a) s * estimate (score (coeff a) s J Y) (threshold n p) w
def trial (a : Fin d → ℝ) (s : Group d → ℝ) (t : ℝ) (g : (Fin n → Group d → ℝ) → ℝ) :=
  ∑ z, mass n z * (g (table (coeff a) s t z) -
    contrast a (fun j => chance n * spike (coeff a) s t j))^2
end
end Bundle
open Bundle MeasureTheory
def OpenProblem : Prop :=
  (∀ {d : ℕ} (a : Fin d → ℝ) (v : Group d → ℝ),
    ∑ S, coeff a S * v S = ∑ i, a i * shap v i) ∧
  (∀ {I : Type} [Fintype I] (c s : I → ℝ) (_hs : ∀ i, 0 < s i) (_b : 0 < budget c s),
    (∀ i, 0 ≤ alloc c s i) ∧ (∑ i, alloc c s i) = 1 ∧
    (∀ i, alloc c s i * (budget c s * dir (c i) / s i) = c i) ∧
    (∀ q : I → ℝ, (∑ i, q i) = 1 → ∀ t : ℝ, (∀ i, |c i| *s i ≤ t*q i) →
      budget c s ≤ t)) ∧
  (∀ {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (_hn : 0 < n) (p : ℝ) (_l : 1 < p) (_r : p ≤ 2)
    (a : Fin d → ℝ) (s v : Group d → ℝ) (_hs : ∀ j, 0 < s j) (_b : 0 < budget (coeff a) s)
    (J : Fin n → Ω → Group d) (Y : Fin n → Ω → ℝ) (_D : Design μ J Y (coeff a) s v p),
    (∫ w, (report a s p J Y w - contrast a v)^2 ∂μ) ≤
      2*(budget (coeff a) s * (n:ℝ)^(-((p-1)/p)))^2) ∧
  (∀ {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (_hn : 0 < n) (p : ℝ) (_l : 1 < p) (a : Fin d → ℝ) (s : Group d → ℝ)
    (_hs : ∀ j, 0 < s j) (g : Ω → (Fin n → Group d → ℝ) → ℝ)
    (_u : Integrable (fun w => trial a s (threshold n p) (g w)) μ)
    (_v : Integrable (fun w => trial a s (-threshold n p) (g w)) μ),
    (∀ z, 0 ≤ mass n z) ∧ (∑ z, mass n z) = 1 ∧
    (∀ j, ∀ t : ℝ, |t| = threshold n p →
      chance n * |spike (coeff a) s t j|^p ≤ (s j)^p) ∧
    (budget (coeff a) s * (n:ℝ)^(-((p-1)/p)))^2/8 ≤
      max (∫ w, trial a s (threshold n p) (g w) ∂μ)
          (∫ w, trial a s (-threshold n p) (g w) ∂μ))
end Boundless.Curated.CS_H_CI_0092

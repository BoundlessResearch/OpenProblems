/-
Boundless.Framework.LDP — local differential privacy for n users, general measurable alphabets.

`IsLDP ε Q` is the event-wise definition (Duchi–Jordan–Wainwright), equivalent to DPForge's
`DPForge.IsLDP` on finite alphabets. A non-interactive protocol applies a channel to each user's
datum independently and decodes the n reports; its risk is computed against the product law.
-/
import Boundless.Framework.Minimax

namespace Boundless.LDP

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Z Y A : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace A]

/-- Pure `ε`-LDP: every measurable report event is at most `e^ε` times as likely under any datum
as under any other. -/
def IsLDP (ε : ℝ) (Q : Kernel Z Y) : Prop :=
  ∀ z z' (s : Set Y), MeasurableSet s → Q z s ≤ ENNReal.ofReal (Real.exp ε) * Q z' s

/-- Approximate `(ε, δ)`-LDP. -/
def IsApproxLDP (ε δ : ℝ) (Q : Kernel Z Y) : Prop :=
  ∀ z z' (s : Set Y), MeasurableSet s → Q z s ≤ ENNReal.ofReal (Real.exp ε) * Q z' s + ENNReal.ofReal δ

/-- `n` i.i.d. draws from `P`. -/
noncomputable def iid (n : ℕ) (P : Measure Z) : Measure (Fin n → Z) :=
  Measure.pi fun _ => P

/-- A non-interactive `n`-user protocol: user `i` reports `Y ~ chan i (Z_i)`, the analyst decodes
all reports with `dec`. Public randomness can be folded into `dec`. -/
structure NIProtocol (n : ℕ) (Z Y A : Type*) [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace A] where
  chan : Fin n → Kernel Z Y
  chanMarkov : ∀ i, IsMarkovKernel (chan i)
  dec : Kernel (Fin n → Y) A
  decMarkov : IsMarkovKernel dec

/-- Every user's channel is `ε`-LDP. -/
def NIProtocol.Private {n : ℕ} (ε : ℝ) (p : NIProtocol n Z Y A) : Prop :=
  ∀ i, IsLDP ε (p.chan i)

/-- Risk of a protocol when the users' data are i.i.d. from `law θ`. -/
noncomputable def NIProtocol.risk {Θ : Type*} {n : ℕ} (p : NIProtocol n Z Y A) (law : Θ → Measure Z)
    (ℓ : Θ → A → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ∫⁻ a, ℓ θ a ∂(p.dec y) ∂(Measure.pi fun i => p.chan i (x i)) ∂(iid n (law θ))

/-- Hardness at `(n, ε)`: every non-interactive `ε`-LDP protocol, with any report alphabet in
`Type`, has worst-case risk at least `v` over the class `S`. -/
def NIHard {Θ : Type*} (law : Θ → Measure Z) (ℓ : Θ → A → ℝ≥0∞) (S : Set Θ) (n : ℕ) (ε : ℝ) (v : ℝ≥0∞) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (p : NIProtocol n Z Y A), p.Private ε → v ≤ ⨆ θ ∈ S, p.risk law ℓ θ

/-- Achievability at `(n, ε)`: some non-interactive `ε`-LDP protocol has worst-case risk at most `v`. -/
def NIAchieve {Θ : Type*} (law : Θ → Measure Z) (ℓ : Θ → A → ℝ≥0∞) (S : Set Θ) (n : ℕ) (ε : ℝ) (v : ℝ≥0∞) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (p : NIProtocol n Z Y A), p.Private ε ∧ (⨆ θ ∈ S, p.risk law ℓ θ) ≤ v

end Boundless.LDP

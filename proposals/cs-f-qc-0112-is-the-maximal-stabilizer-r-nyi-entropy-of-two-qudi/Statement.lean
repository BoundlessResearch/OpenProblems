/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B122fm-ID441): is the maximal
stabilizer Rényi entropy `M₂` of a pure two-qudit state of prime dimension `d` equal to
`ln(d⁴ / (2d² − 1))`?

Source: M. Knipfer, A. Roman, K. Matcheva and K. T. Matchev, "Analytical Landscape of Maximal Magic
for Two-Qutrit States and Beyond", arXiv:2607.07197v1 (July 2026), abstract and Section V: "we
conjecture that the maximal magic for a bipartite system of two qudits with prime dimension d is
given by ln[d⁴/(2d²−1)]". The value matches d = 2 (ln(16/7), Liu–Low–Yin, arXiv:2502.17550, strong
numerical evidence), d = 3 (ln(81/17), analytic expressions at numerically located maxima) and
d = 5 (ln(625/49), numerical only). None of these cases is a complete proof, so the statement is
made for all primes.

Definitions (source Section II, Eqs. 16–20, written there for d = 3). Single-qudit Weyl–Heisenberg
operators `P_{a,b} = X^a Z^b`, `a, b ∈ ℤ/d`, with `X|j⟩ = |j+1⟩`, `Z|j⟩ = ω^j |j⟩`,
`ω = e^{2πi/d}`; two-qudit Pauli strings `P_{a₁,b₁} ⊗ P_{a₂,b₂}` (all `d⁴`, identity included).
Stabilizer purity `Π₂(ψ) = d⁻² Σ |⟨ψ|P|ψ⟩|⁴` and `M₂(ψ) = −ln Π₂(ψ)` for pure states `ψ`.

What `Goal` states. For every prime `d`: every unit vector `ψ ∈ ℂ^d ⊗ ℂ^d` has
`M₂(ψ) ≤ ln(d⁴ / (2d² − 1))`, and some unit vector attains equality (so the maximum, not just a
supremum, equals the value; no `sSup`).

Modelling choices.
* `ℂ^d ⊗ ℂ^d` is modelled as functions `ZMod d × ZMod d → ℂ` (basis `|j₁ j₂⟩`); pure states are
  vectors with `Σ |ψ(j)|² = 1` (global phase is irrelevant to `M₂`).
* `(X^a Z^b ψ)(j) = ω^{b(j−a)} ψ(j−a)`; phase conventions of the Paulis (e.g. `Y = iXZ` for
  qubits) do not affect `|⟨ψ|P|ψ⟩|`.
* The normalization is `d⁻²` (`d^{-n}` for `n = 2` qudits), so stabilizer states have `M₂ = 0`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Boundless.Problems.Curated.TwoQuditMaximalMagic

open Complex

/-- `ω^k` with `ω = e^{2πi/d}`, for `k ∈ ℤ/d`. -/
noncomputable def omegaPow (d : ℕ) [NeZero d] (k : ZMod d) : ℂ :=
  Complex.exp (2 * Real.pi * I * (k.val : ℂ) / d)

/-- The two-qudit Pauli string `X^{a₁}Z^{b₁} ⊗ X^{a₂}Z^{b₂}` applied to `ψ`, evaluated at the basis
index `j = (j₁, j₂)`; on one qudit `(X^a Z^b φ)(j) = ω^{b(j−a)} φ(j−a)`. -/
noncomputable def pauliApply (d : ℕ) [NeZero d] (a₁ b₁ a₂ b₂ : ZMod d)
    (ψ : ZMod d × ZMod d → ℂ) (j : ZMod d × ZMod d) : ℂ :=
  omegaPow d (b₁ * (j.1 - a₁)) * omegaPow d (b₂ * (j.2 - a₂)) * ψ (j.1 - a₁, j.2 - a₂)

/-- Expectation value `⟨ψ|X^{a₁}Z^{b₁} ⊗ X^{a₂}Z^{b₂}|ψ⟩`. -/
noncomputable def pauliExpect (d : ℕ) [NeZero d] (a₁ b₁ a₂ b₂ : ZMod d)
    (ψ : ZMod d × ZMod d → ℂ) : ℂ :=
  ∑ j : ZMod d × ZMod d, star (ψ j) * pauliApply d a₁ b₁ a₂ b₂ ψ j

/-- `ψ` is a pure state: a unit vector of `ℂ^d ⊗ ℂ^d`. -/
def IsPureState (d : ℕ) [NeZero d] (ψ : ZMod d × ZMod d → ℂ) : Prop :=
  ∑ j : ZMod d × ZMod d, ‖ψ j‖ ^ 2 = 1

/-- Stabilizer purity `Π₂(ψ) = d⁻² Σ_P |⟨ψ|P|ψ⟩|⁴` over all `d⁴` two-qudit Pauli strings. -/
noncomputable def stabilizerPurity (d : ℕ) [NeZero d] (ψ : ZMod d × ZMod d → ℂ) : ℝ :=
  ((d : ℝ) ^ 2)⁻¹ * ∑ a₁ : ZMod d, ∑ b₁ : ZMod d, ∑ a₂ : ZMod d, ∑ b₂ : ZMod d,
    ‖pauliExpect d a₁ b₁ a₂ b₂ ψ‖ ^ 4

/-- Second stabilizer Rényi entropy `M₂(ψ) = −ln Π₂(ψ)`. -/
noncomputable def magicM2 (d : ℕ) [NeZero d] (ψ : ZMod d × ZMod d → ℂ) : ℝ :=
  -Real.log (stabilizerPurity d ψ)

/-- The conjectured maximal value `ln(d⁴ / (2d² − 1))`. -/
noncomputable def conjecturedMax (d : ℕ) : ℝ :=
  Real.log ((d : ℝ) ^ 4 / (2 * (d : ℝ) ^ 2 - 1))

/-- Knipfer–Roman–Matcheva–Matchev conjecture: for every prime `d`, the maximum of `M₂` over pure
two-qudit states is `ln(d⁴ / (2d² − 1))`, attained by some state. -/
def Goal : Prop :=
  ∀ d : ℕ, ∀ hd : d.Prime,
    haveI : NeZero d := ⟨hd.ne_zero⟩
    (∀ ψ : ZMod d × ZMod d → ℂ, IsPureState d ψ → magicM2 d ψ ≤ conjecturedMax d) ∧
    ∃ ψ : ZMod d × ZMod d → ℂ, IsPureState d ψ ∧ magicM2 d ψ = conjecturedMax d

end Boundless.Problems.Curated.TwoQuditMaximalMagic

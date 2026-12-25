/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B169ai-AS1412): the positive
defect problem for the unforced three-dimensional Navier–Stokes equations on the torus.

Source: J. Petrillo and J. Glimm, "The Positive Defect Problem: Target and Admissibility Criteria
for a Programmatic Search for Unforced Navier–Stokes Blowup", arXiv:2609.23868v1 (September 2026),
§2: "The positive defect problem. There exist $C^\infty$ divergence free data $u^0$ on
$\mathbb T^3$ and times $0 \le w_0 < w$ such that a Leray–Hopf solution of the Navier–Stokes
equation from $u^0$ satisfies $\mathcal A(w_0,w) = E(w_0) - E(w) - \nu\int_{w_0}^{w}\|\nabla u\|^2\,dt
> 0$." Status: open. Setting: no external force, fixed viscosity `ν > 0`, `E = ½⟨u, u⟩`, and the
phase space ℋ of divergence-free mean-zero vector fields on `𝕋³`.

Leray–Hopf solutions (the paper's §2): `u ∈ L^∞(0,T; ℋ) ∩ L²(0,T; 𝒱)` with `𝒱 = ℋ ∩ H¹`, weakly
continuous into ℋ, `∂ₜu ∈ L^{4/3}(0,T; 𝒱')`, satisfying the energy inequality
`E(t) + ν ∫ₛᵗ ‖∇u‖² ≤ E(s)` for all `t ≥ s` from almost every initial time `s`, and from `s = 0`.

What `Goal` states: for every viscosity `ν > 0` there are smooth data `u⁰ ∈ ℋ`, a Leray–Hopf
solution `u` from `u⁰` and times `0 ≤ w₀ < w` with `E(w) + ν ∫_{w₀}^{w} ‖∇u‖² < E(w₀)`.

Modelling choices:
* Fields on `𝕋³ = (ℝ/2πℤ)³` are given by Fourier coefficients `û : ℤ³ → ℂ³`,
  `u(x) = Σ_k û(k) e^{i k·x}`: mean zero `û(0) = 0`, divergence free `k · û(k) = 0`, real
  `û(-k) = conj û(k)`, and in `L²` (`Σ_k |û(k)|²` summable). Smooth data means rapid decay of the
  coefficients, which is equivalent to `C^∞` on the torus. Leaving out the common factor `(2π)³`
  of `‖u‖²_{L²}` and `‖∇u‖²_{L²}` does not change the sign of the defect.
* The energy `E = ½ Σ |û(k)|²` and the enstrophy `‖∇u‖² = Σ |k|² |û(k)|²` take values in
  `[0, ∞]` (`ENNReal`), so a divergent enstrophy is `∞`, never a junk value. `L²(0,T; H¹)` is the
  finiteness of the lower Lebesgue integral of the enstrophy over `[0, T]` for every `T`. The
  defect inequality is written without subtraction; with finite integrals it is `𝒜(w₀,w) > 0`.
* Weak continuity into ℋ: for a field bounded in `L²` it is equivalent to the continuity of every
  Fourier coefficient. The `L^∞(L²)` bound is imposed for all `t ≥ 0` (for a weakly continuous
  field this is the same as the essential bound).
* The equation is imposed in its Fourier (Galerkin) weak form: for every mode `k` and `t ≥ 0`,
  `û_t(k) − û⁰(k) = ∫₀ᵗ (−ν|k|² û_s(k) − P_k[(u·∇)u]^(k)) ds`, with the integrand required to be
  interval integrable. Here `[(u·∇)u]^(k) = i Σ_m (k · û(m)) û(k−m)` (this form uses
  `m · û(m) = 0`; the series converges absolutely for `û ∈ ℓ²`) and `P_k` is the Leray projection
  `v ↦ v − (k·v / |k|²) k` (`0` at `k = 0`), which removes the pressure. Testing the usual weak
  formulation with the trigonometric fields `e^{ik·x} v` gives exactly these mode equations, and
  conversely they give it for trigonometric polynomials, which are dense in `𝒱`. In three
  dimensions `∂ₜu ∈ L^{4/3}(0,T; 𝒱')` follows from the other conditions.
* The energy inequality is imposed from almost every `s ≥ 0` and from `s = 0`, for all `t ≥ s`.
* The paper fixes `ν > 0`. By the scaling `u_ν(x,t) = ν u_1(x, νt)`, which maps smooth data to
  smooth data and multiplies the defect by `ν²`, the answer does not depend on `ν`, so "for every
  `ν > 0`" is the same as "for some `ν > 0`".
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.Basic

namespace Boundless.Problems.Curated.NavierStokesPositiveEnergyDefect

open MeasureTheory Set

/-- Wave vectors `k ∈ ℤ³`. -/
abbrev Mode := Fin 3 → ℤ

/-- Fourier coefficients of a velocity field on `𝕋³`. -/
abbrev Field := Mode → (Fin 3 → ℂ)

/-- `|k|²`. -/
def kNormSq (k : Mode) : ℝ := ∑ i : Fin 3, ((k i : ℝ)) ^ 2

/-- `|v|²` for `v ∈ ℂ³`. -/
noncomputable def vNormSq (v : Fin 3 → ℂ) : ℝ := ∑ i : Fin 3, ‖v i‖ ^ 2

/-- `k · v` (no conjugation). -/
def kDot (k : Mode) (v : Fin 3 → ℂ) : ℂ := ∑ j : Fin 3, (k j : ℂ) * v j

/-- `û` belongs to ℋ: mean zero, divergence free, real, square summable. -/
def InH (û : Field) : Prop :=
  û 0 = 0 ∧ (∀ k, kDot k (û k) = 0) ∧ (∀ k i, û (-k) i = star (û k i)) ∧
    Summable fun k => vNormSq (û k)

/-- Smooth (`C^∞`) data in ℋ: rapidly decaying Fourier coefficients. -/
def SmoothData (û : Field) : Prop :=
  InH û ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ k, (1 + kNormSq k) ^ m * vNormSq (û k) ≤ C

/-- Energy `E = ½ Σ |û(k)|²` in `[0, ∞]`. -/
noncomputable def energy (û : Field) : ENNReal :=
  (1 / 2 : ENNReal) * ∑' k, ENNReal.ofReal (vNormSq (û k))

/-- Enstrophy `‖∇u‖² = Σ |k|² |û(k)|²` in `[0, ∞]`. -/
noncomputable def enstrophy (û : Field) : ENNReal :=
  ∑' k, ENNReal.ofReal (kNormSq k * vNormSq (û k))

/-- Leray projection at mode `k` (zero at `k = 0`). -/
noncomputable def leray (k : Mode) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if k = 0 then 0 else fun i => v i - kDot k v / (kNormSq k : ℂ) * (k i : ℂ)

/-- `[(u·∇)u]^(k) = i Σ_m (k · û(m)) û(k − m)` for divergence-free `u`. -/
noncomputable def advection (û : Field) (k : Mode) : Fin 3 → ℂ :=
  fun i => Complex.I * ∑' m : Mode, kDot k (û m) * û (k - m) i

/-- Right-hand side of the mode equation: `−ν|k|² û(k) − P_k[(u·∇)u]^(k)`. -/
noncomputable def rhs (ν : ℝ) (û : Field) (k : Mode) (i : Fin 3) : ℂ :=
  -(((ν * kNormSq k : ℝ) : ℂ) * û k i) - leray k (advection û k) i

/-- The energy inequality from the initial time `s`. -/
def EnergyIneqFrom (ν : ℝ) (u : ℝ → Field) (s : ℝ) : Prop :=
  ∀ t, s ≤ t →
    energy (u t) + ENNReal.ofReal ν * ∫⁻ τ in Icc s t, enstrophy (u τ) ≤ energy (u s)

/-- Leray–Hopf weak solution of the unforced Navier–Stokes equations on `𝕋³` from `u0`. -/
def IsLerayHopf (ν : ℝ) (u0 : Field) (u : ℝ → Field) : Prop :=
  u 0 = u0 ∧
  (∀ t, 0 ≤ t → InH (u t)) ∧
  (∃ M : ℝ, ∀ t, 0 ≤ t → ∑' k, vNormSq (u t k) ≤ M) ∧
  (∀ k i, ContinuousOn (fun t => u t k i) (Ici 0)) ∧
  (∀ T, 0 ≤ T → ∫⁻ τ in Icc 0 T, enstrophy (u τ) < ⊤) ∧
  (∀ k i t, 0 ≤ t →
    IntervalIntegrable (fun s => rhs ν (u s) k i) volume 0 t ∧
    u t k i - u0 k i = ∫ s in (0 : ℝ)..t, rhs ν (u s) k i) ∧
  EnergyIneqFrom ν u 0 ∧
  (∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), EnergyIneqFrom ν u s)

/-- The positive defect problem (Petrillo–Glimm): smooth data, a Leray–Hopf solution and a window
`0 ≤ w₀ < w` with `E(w₀) − E(w) − ν ∫_{w₀}^{w} ‖∇u‖² > 0`. -/
def Goal : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ (u0 : Field) (u : ℝ → Field) (w₀ w : ℝ),
      SmoothData u0 ∧ IsLerayHopf ν u0 u ∧ 0 ≤ w₀ ∧ w₀ < w ∧
      energy (u w) + ENNReal.ofReal ν * ∫⁻ τ in Icc w₀ w, enstrophy (u τ) < energy (u w₀)

end Boundless.Problems.Curated.NavierStokesPositiveEnergyDefect

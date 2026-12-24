/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B155ai-AS1278): is there an
explicit Runge–Kutta method that is conditionally energy stable for all non-autonomous linear
semibounded problems `u'(t) = L(t) u(t)`?

Source: H. Ranocha and D. I. Ketcheson, "Energy Stability of Explicit Runge-Kutta Methods for
Non-autonomous or Nonlinear Problems" (arXiv:1909.13215v2; SIAM J. Numer. Anal. 58 (2020)),
Section 6: "The existence of explicit energy stable methods for non-autonomous problems (even in
the linear setting) is still an open question." Definition 2.3 there: a one-step scheme is
conditionally energy stable with respect to a class `𝓕` of semibounded problems if for each
`f ∈ 𝓕` there exists `Δt_max > 0` such that `‖u₊‖² ≤ ‖u₀‖²` for all `0 < Δt ≤ Δt_max`, where
"`Δt_max` may depend on `f`, `u₀`, and the method itself."

What `Goal` states: there are `s ≥ 1` and an explicit `s`-stage Runge–Kutta tableau `(A, b, c)`
(`A` strictly lower triangular, `c_i = ∑_j a_ij`, `∑_i b_i = 1`) such that for every real Hilbert
space `H`, every `L : ℝ → (H →L[ℝ] H)` with `⟨u, L(t) u⟩ ≤ 0` for all `t, u` that is bounded and
Lipschitz in `t`, and every `u₀ ∈ H`, there is `Δt_max > 0` with `‖u₊‖² ≤ ‖u₀‖²` for every step
size `0 < h ≤ Δt_max`, where `u₊` is one step of the method from `u₀` at time `0`:
`u_i = u₀ + h ∑_j a_ij L(c_j h) u_j`, `u₊ = u₀ + h ∑_i b_i L(c_i h) u_i`.

Modelling choices:
* Quantifiers follow Definition 2.3: `Δt_max` is chosen after `L` and `u₀`. (The supplied
  statement asked for one bound depending only on bounds `M ≥ ‖L(t)‖` and `K ≥ Lip(L)`, uniformly in
  `L` and `u₀`; that is the stronger notion of Theorems 3.2 and 3.10 of the source, under which
  methods with a distinct quadrature node are already ruled out, so it was not the open question.)
* The class `𝓕` of non-autonomous linear problems is taken to be: `L` semibounded, bounded and
  Lipschitz continuous in `t` (the regularity used in Section 3 of the source); the constants are
  arbitrary. `L` is given on all of `ℝ` (any such `L` on `[0, T]` extends by constants). Starting
  the step at time `0` loses nothing, since the class is invariant under time shifts.
* The classical condition `c_i = ∑_j a_ij` is imposed. Without it the question degenerates: with all
  `c_i = 0` the method only sees `L(0)` and reduces to the autonomous linear case, where explicit
  conditionally energy stable methods are known. Consistency `∑ b_i = 1` excludes the trivial
  method `u₊ = u₀`.
* Explicit stages are computed by iterating the stage equations `s` times, which is exact because
  `A` is strictly lower triangular. Real Hilbert spaces as in the source (`H : Type`).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace Boundless.Problems.Curated.ExplicitRKEnergyStableNonautonomous

/-- An explicit `s`-stage Runge–Kutta tableau with `c_i = ∑_j a_ij` and `∑_i b_i = 1`. -/
structure ExplicitRKTableau (s : ℕ) where
  A : Fin s → Fin s → ℝ
  b : Fin s → ℝ
  c : Fin s → ℝ
  strictly_lower : ∀ i j : Fin s, i.val ≤ j.val → A i j = 0
  row_sum : ∀ i : Fin s, c i = ∑ j : Fin s, A i j
  consistent : ∑ i : Fin s, b i = 1

/-- Iterates of the stage equations `u_i = u₀ + h ∑_{j<i} a_ij L(c_j h) u_j`; after `s` iterations
these are the exact stage values. -/
def rkStagesAux {s : ℕ} {H : Type} [AddCommGroup H] [Module ℝ H]
    (rk : ExplicitRKTableau s) (L : ℝ → H →ₗ[ℝ] H) (h : ℝ) (u0 : H) : ℕ → Fin s → H
  | 0, _ => u0
  | k + 1, i =>
      u0 + h • ∑ j : Fin s,
        if j.val < i.val then rk.A i j • L (rk.c j * h) (rkStagesAux rk L h u0 k j) else 0

/-- One step `u₀ ↦ u₊` of the method with step size `h` for `u' = L(t) u`, starting at `t = 0`. -/
def rkStep {s : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (rk : ExplicitRKTableau s) (L : ℝ → H →L[ℝ] H) (h : ℝ) (u0 : H) : H :=
  let stages := rkStagesAux rk (fun t => (L t).toLinearMap) h u0 s
  u0 + h • ∑ i : Fin s, rk.b i • L (rk.c i * h) (stages i)

/-- Semiboundedness: `⟨u, L(t) u⟩ ≤ 0` for all `t` and `u`. -/
def IsSemibounded {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → H →L[ℝ] H) : Prop :=
  ∀ t : ℝ, ∀ u : H, inner ℝ u (L t u) ≤ 0

/-- `t ↦ L(t)` is bounded and Lipschitz in operator norm. -/
def IsBoundedLipschitz {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → H →L[ℝ] H) : Prop :=
  ∃ M K : ℝ, (∀ t : ℝ, ‖L t‖ ≤ M) ∧ ∀ t₁ t₂ : ℝ, ‖L t₁ - L t₂‖ ≤ K * |t₁ - t₂|

/-- Existence of an explicit Runge–Kutta method that is conditionally energy stable (Definition 2.3
of Ranocha–Ketcheson) for all non-autonomous linear semibounded problems. -/
def Goal : Prop :=
  ∃ (s : ℕ), 1 ≤ s ∧ ∃ rk : ExplicitRKTableau s,
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    ∀ L : ℝ → H →L[ℝ] H, IsSemibounded L → IsBoundedLipschitz L →
    ∀ u0 : H, ∃ dtMax : ℝ, 0 < dtMax ∧
      ∀ h : ℝ, 0 < h → h ≤ dtMax → ‖rkStep rk L h u0‖ ^ 2 ≤ ‖u0‖ ^ 2

end Boundless.Problems.Curated.ExplicitRKEnergyStableNonautonomous

import Mathlib.Data.Real.Sqrt

namespace Boundless.Problems.Causal.GammaSelectionTheory

noncomputable def nReq (σ v zA zB c0 ρ Δe : ℝ) : ℝ :=
  σ ^ 2 * v * (zA + zB) ^ 2 / (c0 ^ 2 * ρ ^ 2 * Δe)

noncomputable def kappa0 (σ v c0 ρ Δe : ℝ) : ℝ :=
  c0 * ρ * Real.sqrt Δe / (σ * Real.sqrt v)

def Goal : Prop :=
  (∀ σ v zA zB c0 ρ Δe : ℝ,
    0 < σ → 0 < v → 0 < c0 → 0 < ρ → 0 < Δe →
    nReq σ v zA zB c0 ρ Δe = (zA + zB) ^ 2 / (kappa0 σ v c0 ρ Δe) ^ 2) ∧
  (∀ n σ v zA zB c0 ρ Δe : ℝ,
    0 < n → 0 < σ → 0 < v → 0 < zA + zB → 0 < c0 → 0 < ρ → 0 < Δe →
    (nReq σ v zA zB c0 ρ Δe ≤ n ↔ zA + zB ≤ Real.sqrt n * kappa0 σ v c0 ρ Δe)) ∧
  (∀ σ v zA zB c0 ρ Δe : ℝ,
    0 < c0 → 0 < ρ → 0 < Δe →
    nReq σ v zA zB (c0 / 2) ρ Δe = 4 * nReq σ v zA zB c0 ρ Δe) ∧
  (∀ σ v zA zB c0 ρ Δe1 Δe2 : ℝ,
    0 < σ → 0 < v → 0 < zA + zB → 0 < c0 → 0 < ρ → 0 < Δe1 → Δe1 < Δe2 →
    nReq σ v zA zB c0 ρ Δe2 < nReq σ v zA zB c0 ρ Δe1)

end Boundless.Problems.Causal.GammaSelectionTheory

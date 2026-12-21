import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Mechanism.BreakingRatioTwo

open scoped BigOperators

noncomputable def harmonicVal {m : ℕ} (i : Fin m) : ℝ :=
  1 / ((i.1 : ℝ) + 1)

noncomputable def harmonicOPT (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1)

noncomputable def harmonicAP (m : ℕ) (p : ℝ) : ℝ :=
  p * ((Finset.univ.filter (fun i : Fin m => p ≤ harmonicVal i)).card : ℝ)

noncomputable def detFrontier (eps : ℝ) : ℝ := 1 / eps

def Goal : Prop :=
  (∀ (v : ℝ) (n k : ℕ), 0 < v → 1 ≤ n → 1 ≤ k →
    0 < v * ((min n k : ℕ) : ℝ) ∧
    (v * ((min n k : ℕ) : ℝ)) / (v * ((min n k : ℕ) : ℝ)) = 1) ∧
  (∀ (m : ℕ) (p : ℝ), 0 < p → harmonicAP m p ≤ 1) ∧
  (harmonicOPT 3 = 11 / 6 ∧ (1 : ℝ) < harmonicOPT 3 ∧
    harmonicOPT 4 = 25 / 12 ∧ (2 : ℝ) < harmonicOPT 4) ∧
  (∀ eps1 eps2 : ℝ, 0 < eps1 → eps1 < eps2 →
    eps1 * detFrontier eps1 = 1 ∧
    detFrontier eps2 < detFrontier eps1 ∧
    (2 : ℝ) < 2390497 / 1000000 ∧
    (2390497 : ℝ) / 1000000 < detFrontier (4151 / 10000))

end Boundless.Problems.Mechanism.BreakingRatioTwo

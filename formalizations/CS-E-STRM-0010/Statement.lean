import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Streaming.DetVsRandTurnstile

def boolVal (b : Bool) : ℝ := if b then 1 else 0

noncomputable def randCounters (n : ℕ) (eps delta : ℝ) : ℝ :=
  Real.log ((n : ℝ) / delta) / eps ^ 2

noncomputable def transferredSep (sep loss : ℝ) : ℝ := sep / loss

def Goal : Prop :=
  (∀ {n M : ℕ} (alg : (Fin n → Bool) → Fin M) (query : Fin M → Fin n → ℝ),
    (∀ (f : Fin n → Bool) (x : Fin n), |query (alg f) x - boolVal (f x)| < 1 / 2) →
    2 ^ n ≤ M) ∧
  (∀ (n : ℕ) (eps1 eps2 delta1 delta2 : ℝ),
    1 ≤ n → 0 < eps1 → eps1 < eps2 → 0 < delta1 → delta1 < delta2 → delta2 < 1 →
    0 < randCounters n eps1 delta1 ∧
    randCounters n eps2 delta1 < randCounters n eps1 delta1 ∧
    randCounters n eps1 delta2 < randCounters n eps1 delta1) ∧
  (∀ sep loss : ℝ, 0 < sep → 1 ≤ loss →
    0 < transferredSep sep loss ∧
    transferredSep sep loss ≤ sep ∧
    (loss < sep → 1 < transferredSep sep loss))

end Boundless.Problems.Streaming.DetVsRandTurnstile

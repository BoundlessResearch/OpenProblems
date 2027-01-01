import Mathlib.Analysis.Complex.Exponential

/-! CS-H-AI-0027. One-layer pure attention, joint embeddings.
Rajaraman, Sundaram and Tesfaye, arXiv:2609.04046, Definition 1 and §2.3. -/
namespace Boundless.Curated.CS_H_AI_0027

abbrev Input (n : ℕ) := Fin n → Bool

-- The fixed query contributes its own positive mass and scalar value.
structure Head (n : ℕ) where
  queryMass : ℝ
  queryValue : ℝ
  mass : Fin n → Bool → ℝ
  value : Fin n → Bool → ℝ
  queryPos : 0 < queryMass
  tokenPos : ∀ i b, 0 < mass i b

noncomputable def gap {n : ℕ} (h : Head n) (x : Input n) : ℝ :=
  (h.queryMass * h.queryValue +
    ∑ i, h.mass i (x i) * h.value i (x i)) /
  (h.queryMass + ∑ i, h.mass i (x i))

def Universal (n k : ℕ) : Prop :=
  ∀ f : Input n → Bool, ∃ heads : Fin k → Head n,
    ∀ x, f x = true ↔ (∑ j, gap (heads j) x) < 0

-- Candidate tight scale for the worst-case minimum head count.
def Upper : Prop :=
  ∃ (C n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧ ∀ n ≥ n₀,
    ∃ k, Universal n k ∧ n*k ≤ C*2^n

def Lower : Prop :=
  ∃ (C n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧ ∀ n ≥ n₀,
    ∀ k, Universal n k → 2^n ≤ C*n*k

def OpenProblem : Prop := Upper ∧ Lower

end Boundless.Curated.CS_H_AI_0027

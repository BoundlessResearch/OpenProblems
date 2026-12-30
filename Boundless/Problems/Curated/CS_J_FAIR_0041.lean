import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! CS-J-FAIR-0041, Fair OP-B3. Individual fairness, group disparity and
distortion for empirical score post-processing. Bin Huang (@benny108),
assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0041

-- One row is an affine residual. Several squared costs may share rows.
structure Data (V R I : Type) where
  lin : R → (V → ℝ) →ₗ[ℝ] ℝ
  ref : R → ℝ
  coeff : I → R → ℝ

namespace Data
variable {V R I : Type} [Fintype V] [Fintype R] [Fintype I] (A : Data V R I)

def res (x : V → ℝ) (r : R) := A.lin r x - A.ref r
def costs (x : V → ℝ) (i : I) := ∑ r, A.coeff i r * (A.res x r)^2

def slope (z : I → ℝ) (s : R → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ r, (z i * A.coeff i r * (2*s r)) • A.lin r

def lower [DecidableEq V] (z : I → ℝ) (s : R → ℝ) :=
  (∑ i, z i * ∑ r, A.coeff i r * (-2*s r*A.ref r - (s r)^2)) +
    ∑ v, min 0 (A.slope z s (Pi.single v 1))

def passes [DecidableEq V] (b : I → ℝ) : Prop :=
  ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → ∀ s : R → ℝ, A.lower z s ≤ ∑ i, z i * b i

end Data

abbrev Site (n d : ℕ) := Fin n × Fin d
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Row (n d : ℕ) := Site n d ⊕ (Edge n × Fin d)
abbrev Index (n : ℕ) := Bool ⊕ Edge n
abbrev Flow (n g : ℕ) := (Fin g × Fin g) → Edge n → ℝ

structure Population (n d g : ℕ) where
  raw : Site n d → ℝ
  bounded : ∀ v, raw v ∈ Set.Icc (0 : ℝ) 1
  prior : Fin g → ℝ
  positive : ∀ j, 0 < prior j
  total : ∑ j, prior j = 1
  law : Fin g → Fin n → ℝ
  nonneg : ∀ j x, 0 ≤ law j x
  prob : ∀ j, ∑ x, law j x = 1

variable {n d g : ℕ} (P : Population n d g)

def coupling (C : Flow n g) : Prop :=
  (∀ j e, 0 ≤ C j e) ∧
  (∀ j x, ∑ y, C j (x,y) = P.law j.1 x) ∧ (∀ j y, ∑ x, C j (x,y) = P.law j.2 y)

def coord (v : Site n d) : (Site n d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v

def rows (C : Flow n g) : Data (Site n d) (Row n d) (Index n) where
  lin
    | .inl v => coord v
    | .inr (e,k) => coord (e.1,k) - coord (e.2,k)
  ref
    | .inl v => P.raw v
    | .inr _ => 0
  coeff
    | .inl false, .inl v => ∑ j, P.prior j * P.law j v.1
    | .inl true, .inr (e,_) => ∑ j : Fin g × Fin g, P.prior j.1 * P.prior j.2 * C j e
    | .inr a, .inr (e,_) => if a = e then 1 else 0
    | _, _ => 0

-- Squared budgets for loss, average pairwise W₂ disparity and every
-- individual comparison. Zero distance may force equal outputs.
def caps (scale : Edge n → ℝ) (b : Fin 3 → ℝ) : Index n → ℝ
  | .inl false => b 0
  | .inl true => b 1
  | .inr e => b 2 * scale e

def compatible (B : Index n → ℝ) : Prop :=
  ∃ (x : Site n d → ℝ) (C : Flow n g), x ∈ Set.Icc 0 1 ∧ coupling P C ∧
    (rows P C).costs x ≤ B

-- The marginals and a zero pattern uniquely specify a candidate.
def rigid (C : Flow n g) : Prop :=
  coupling P C ∧ ∀ D, coupling P D → (∀ j e, C j e = 0 → D j e = 0) → D = C

def criterion (B : Index n → ℝ) : Prop :=
  ∃ C, rigid P C ∧ (rows P C).passes B

def frontier (scale : Edge n → ℝ) (b : Fin 3 → ℝ) : Prop :=
  0 ≤ b ∧ compatible P (caps scale b) ∧
    ∀ a : Fin 3 → ℝ, 0 ≤ a → a ≤ b → compatible P (caps scale a) → b ≤ a

def boundary (scale : Edge n → ℝ) (b : Fin 3 → ℝ) : Prop :=
  0 ≤ b ∧ criterion P (caps scale b) ∧
    ∀ i t, 0 ≤ t → t < b i → ∀ C, rigid P C →
      ∃ z : Index n → ℝ, (∀ j, 0 ≤ z j) ∧ ∃ s : Row n d → ℝ,
        (∑ j, z j * caps scale (Function.update b i t) j) < (rows P C).lower z s

def OpenProblem : Prop :=
  ∀ (n d g : ℕ), 0 < n → 0 < d → 2 ≤ g → ∀ P : Population n d g,
    {C | rigid P C}.Finite ∧
    (∀ B, compatible P B ↔ criterion P B) ∧
    ∀ scale : Edge n → ℝ, 0 ≤ scale → ∀ b, frontier P scale b ↔ boundary P scale b

end Boundless.Curated.CS_J_FAIR_0041

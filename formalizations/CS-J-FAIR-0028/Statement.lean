import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! CS-J-FAIR-0028, Fair OP-D3. Exact simultaneous power of anytime audits
for a directional gap between paired group scores.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0028
open MeasureTheory
abbrev UnitScore := Set.Icc (0 : ℝ) 1
abbrev PairScore := UnitScore × UnitScore
abbrev Profile := ℕ → UnitScore
abbrev Hist (A : Type) (n : ℕ) := Fin n → A
abbrev Rule (A : Type) := (n : ℕ) → Hist A n → ℝ

-- Newest observation first. A rule gives the cumulative rejection probability.
def push {A : Type} {n : ℕ} (a : A) (x : Hist A n) : Hist A (n+1) := Fin.cons a x
def past {A : Type} {n : ℕ} (x : Hist A (n+1)) : Hist A n := fun i => x i.succ
def valid {A : Type} (r : Rule A) : Prop :=
  (∀ n x, r n x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ n x a, r n x ≤ r (n+1) (push a x)

def z (x : PairScore) : ℝ := (1 + x.1.val - x.2.val) / 2
def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

-- The two directions encode null upper and alternative lower bounds.
def cmp (upper : Bool) (a b : ℝ) : Prop := if upper then a ≤ b else b ≤ a
def payoff {n : ℕ} (f : Hist PairScore n → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

-- Conditional mean bounds in integral form. Equal payoffs impose the
-- history marginal. Zero lower payoff tests the mean against past events.
def law (upper : Bool) (p : Profile) :
    (n : ℕ) → Measure (Hist PairScore n) → Prop
  | 0, μ => IsProbabilityMeasure μ
  | n+1, μ => IsProbabilityMeasure μ ∧ ∃ ν, law upper p n ν ∧
      ∀ f g : Hist PairScore n → ℝ, payoff f → payoff g → f ≤ g →
        cmp upper (∫ x, mix (z (x 0)) (f (past x)) (g (past x)) ∂μ)
          (mix (p n).val (∫ y, f y ∂ν) (∫ y, g y ∂ν))

-- The target may specify different power requirements at every deadline
-- and every alternative profile, all for the same audit.
def attainable (p : Profile) (α : ℝ) (target : ℕ → Profile → ℝ) : Prop :=
  ∃ r : Rule PairScore, valid r ∧ (∀ n, Measurable (r n)) ∧
    (∀ n μ, law true p n μ → (∫ x, r n x ∂μ) ≤ α) ∧
    ∀ n q, p ≤ q → ∀ μ, law false q n μ → target n q ≤ ∫ x, r n x ∂μ

-- Binary reference experiment with independent, possibly unequal rates.
def coin (p : Profile) : (n : ℕ) → (Hist Bool n → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => mix (p n).val
      (coin p n fun x => f (push false x)) (coin p n fun x => f (push true x))

def binary (p : Profile) (α : ℝ) (target : ℕ → Profile → ℝ) : Prop :=
  ∃ r : Rule Bool, valid r ∧ (∀ n, coin p n (r n) ≤ α) ∧
    ∀ n q, p ≤ q → target n q ≤ coin q n (r n)

-- For a specified power β, the least feasible n is the sample requirement.
def deadline (p q : Profile) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ r : Rule PairScore, valid r ∧ (∀ i, Measurable (r i)) ∧
    (∀ i μ, law true p i μ → (∫ x, r i x ∂μ) ≤ α) ∧
    ∀ μ, law false q n μ → β ≤ ∫ x, r n x ∂μ

def finiteTest (p q : Profile) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ f : Hist Bool n → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    coin p n f ≤ α ∧ β ≤ coin q n f

def OpenProblem : Prop :=
  ∀ p : Profile, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    (∀ target : ℕ → Profile → ℝ, attainable p α target ↔ binary p α target) ∧
    (∀ q : Profile, p ≤ q → ∀ β : ℝ, ∀ n : ℕ,
      deadline p q α β n ↔ finiteTest p q α β n)

end Boundless.Curated.CS_J_FAIR_0028

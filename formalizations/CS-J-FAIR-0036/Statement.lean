import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Fair OP-C7, CS-J-FAIR-0036. The population KL-regularized reward objective
underlying DPO, with reward parity and an optional utility requirement.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0036

abbrev Table (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Index (g : ℕ) := Option (Fin g × Fin g)
variable {n m g : ℕ}

def policy (p : Table n m) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ ∀ x, ∑ y, p x y = 1

structure Model (n m g : ℕ) where
  prompt : Fin n → ℝ
  promptPos : ∀ x, 0 < prompt x
  promptSum : ∑ x, prompt x = 1
  ref : Table n m
  refPos : ∀ x y, 0 < ref x y
  refSum : ∀ x, ∑ y, ref x y = 1
  weight : Fin g → ℝ
  weightPos : ∀ i, 0 < weight i
  weightSum : ∑ i, weight i = 1
  reward : Fin g → Table n m

variable (M : Model n m g)

def utility : Table n m := fun x y => ∑ i, M.weight i * M.reward i x y

def expect (p f : Table n m) : ℝ :=
  ∑ x, M.prompt x * ∑ y, p x y * f x y

-- The second distribution is strictly positive wherever KL is used.
def kl (p q : Table n m) : ℝ :=
  ∑ x, M.prompt x * ∑ y, (p x y * Real.log (p x y) - p x y * Real.log (q x y))

def objective (η : ℝ) (p : Table n m) : ℝ :=
  η * expect M p (utility M) - kl M p M.ref

-- Every ordered pair gives a lower bound on a reward difference.
-- The extra coordinate is zero when there is no utility floor.
def feature (τ : Option ℝ) : Index g → Table n m
  | some (i,j) => fun x y => M.reward i x y - M.reward j x y
  | none => if τ.isSome then utility M else 0

def offset (ε : ℝ) (τ : Option ℝ) : Index g → ℝ
  | some _ => ε
  | none => -τ.getD 0

def slack (ε : ℝ) (τ : Option ℝ) (p : Table n m) (i : Index g) : ℝ :=
  offset ε τ i + expect M p (feature M τ i)

def feasible (ε : ℝ) (τ : Option ℝ) (p : Table n m) : Prop :=
  policy p ∧ ∀ i, 0 ≤ slack M ε τ p i

def adjusted (η : ℝ) (τ : Option ℝ) (z : Index g → ℝ) : Table n m :=
  fun x y => η * utility M x y + ∑ i, z i * feature M τ i x y

def partition (f : Table n m) (x : Fin n) : ℝ :=
  ∑ y, M.ref x y * Real.exp (f x y)

def gibbs (f : Table n m) : Table n m :=
  fun x y => M.ref x y * Real.exp (f x y) / partition M f x

def dual (η ε : ℝ) (τ : Option ℝ) (z : Index g → ℝ) : ℝ :=
  (∑ i, z i * offset ε τ i) +
    ∑ x, M.prompt x * Real.log (partition M (adjusted M η τ z) x)

def residual (η ε : ℝ) (τ : Option ℝ) (p : Table n m) (z : Index g → ℝ) : ℝ :=
  kl M p (gibbs M (adjusted M η τ z)) + ∑ i, z i * slack M ε τ p i

def optimal (η ε : ℝ) (τ : Option ℝ) (p : Table n m) : Prop :=
  feasible M ε τ p ∧ ∀ q, feasible M ε τ q → objective M η q ≤ objective M η p

-- Positive inverse temperatures cover the regularized best response.
-- Setting η = 0 and τ = some u gives minus the minimum KL at utility u or above.
-- The threshold equivalence also covers infeasibility and nonattained dual infima.
def OpenProblem : Prop :=
  ∀ (n m g : ℕ), 0 < n → 0 < m → 2 ≤ g → ∀ M : Model n m g,
    ∀ η ε : ℝ, 0 ≤ η → 0 ≤ ε → ∀ τ : Option ℝ,
      (∀ r : ℝ, (∃ p, feasible M ε τ p ∧ r ≤ objective M η p) ↔
        ∀ z : Index g → ℝ, (∀ i, 0 ≤ z i) → r ≤ dual M η ε τ z) ∧
      ((∃ p, feasible M ε τ p) → ∃! p, optimal M η ε τ p) ∧
      (∀ p, feasible M ε τ p →
        (optimal M η ε τ p ↔ ∀ t : ℝ, 0 < t → ∃ z : Index g → ℝ,
          (∀ i, 0 ≤ z i) ∧ residual M η ε τ p z < t))

end Boundless.Curated.CS_J_FAIR_0036

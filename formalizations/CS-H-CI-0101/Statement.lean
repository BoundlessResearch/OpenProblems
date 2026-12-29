import Mathlib.Analysis.LocallyConvex.Separation

/-! CS-H-CI-0101 (TST-3). Strict-subset tests with interval identification.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0101
open Set
variable {W Q Y : Type}

-- A world specifies the latent effect and the observable response experiment.
-- History is in reverse chronological order. One query costs one observation.
abbrev History (Q Y : Type) := List (Q × Y)
structure Model (W Q Y : Type) [Fintype Y] where
  param : W → ℝ
  prob : W → History Q Y → Q → Y → ℝ
  nonneg : ∀ w h q y, 0 ≤ prob w h q y
  total : ∀ w h q, ∑ y, prob w h q y = 1

def Tree (Q Y : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => Q × (Y → Tree Q Y n)

variable [Fintype Q] [Fintype Y]
instance treeFinite (n : ℕ) : Fintype (Tree Q Y n) := by
  classical
  induction n with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ n ih =>
    rw [Tree]
    infer_instance

-- Likelihood of each finite transcript for fixed queries. Conditional
-- answers at histories of zero probability need not agree.
def path (M : Model W Q Y) (w : W) : History Q Y → ℝ
  | [] => 1
  | (q,y)::h => path M w h * M.prob w h q y

def identified (M : Model W Q Y) (w : W) : Set ℝ :=
  {a | ∃ v, path M v = path M w ∧ M.param v = a}

-- The subset may depend on the observable law, but must be the same on
-- observationally equivalent worlds.
def sameTarget (M : Model W Q Y) (S : W → Set ℝ) : Prop :=
  ∀ u v, path M u = path M v → S u = S v

def inside (M : Model W Q Y) (S : W → Set ℝ) (w : W) : Bool := by
  classical
  exact decide (M.param w ∈ S w)

-- The decision true asserts membership. Loss is the indicator of a
-- wrong decision minus the permitted error for the true class.
def excess (α β : ℝ) (label decision : Bool) : ℝ :=
  (if decision = label then 0 else 1) - (if label then β else α)

def loss (M : Model W Q Y) (L : W → Bool) (α β : ℝ) (w : W) :
    (n : ℕ) → History Q Y → Tree Q Y n → ℝ
  | 0, _, d => excess α β (L w) d
  | n+1, h, t => ∑ y, M.prob w h t.1 y *
      loss M L α β w n ((t.1,y)::h) (t.2 y)

def feasible (M : Model W Q Y) (L : W → Bool) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ π : Tree Q Y n → ℝ, (∀ t, 0 ≤ π t) ∧ (∑ t, π t) = 1 ∧
    ∀ w, (∑ t, π t * loss M L α β w n [] t) ≤ 0

variable [Nonempty Q]
-- Finite-prior recursion. The weights after an answer are unnormalized.
def bayes (M : Model W Q Y) (L : W → Bool) (α β : ℝ)
    {I : Type} [Fintype I] (v : I → W) :
    (n : ℕ) → History Q Y → (I → ℝ) → ℝ
  | 0, _, a => min (∑ i, a i * excess α β (L (v i)) false)
                    (∑ i, a i * excess α β (L (v i)) true)
  | n+1, h, a => Finset.univ.inf' Finset.univ_nonempty (fun q : Q =>
      ∑ y, bayes M L α β v n ((q,y)::h) (fun i => a i * M.prob (v i) h q y))

def obstruction (M : Model W Q Y) (L : W → Bool) (α β : ℝ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → W) (a : I → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ 0 < bayes M L α β v n [] a

-- For a general observable law obs, even an oracle told that law must
-- use the same probability of asserting membership throughout a fiber.
def oracleTest {D : Type} (obs : W → D) (θ : W → ℝ) (S : D → Set ℝ) (α β : ℝ) : Prop :=
  ∃ r : D → ℝ, (∀ d, r d ∈ Icc (0 : ℝ) 1) ∧
    ∀ w, (θ w ∈ S (obs w) → 1 - r (obs w) ≤ β) ∧ (θ w ∉ S (obs w) → r (obs w) ≤ α)

-- Exact certificate for every budget and every binary target, including
-- width thresholds. A nonempty strict subset of an identified interval
-- has the sharp impossibility boundary at every sample size.
def OpenProblem : Prop :=
  (∀ (W D : Type) (obs : W → D) (θ : W → ℝ) (S : D → Set ℝ),
    ∀ α β : ℝ, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
      (oracleTest obs θ S α β ↔ 1 ≤ α + β ∨
        ∀ u v, obs u = obs v → θ u ∈ S (obs u) → θ v ∈ S (obs v))) ∧
  ∀ (W Q Y : Type) [Fintype Q] [Fintype Y] [Nonempty Q] [Nonempty Y],
    ∀ M : Model W Q Y, ∀ α β : ℝ, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 →
    ∀ n : ℕ, (∀ L : W → Bool, (¬ feasible M L α β n) ↔ obstruction M L α β n) ∧
      ∀ S : W → Set ℝ, sameTarget M S → ∀ w : W, ∀ l u : ℝ,
        identified M w = Icc l u → (S w).Nonempty → S w ⊂ Icc l u →
        (feasible M (inside M S) α β n ↔ 1 ≤ α + β)

end Boundless.Curated.CS_H_CI_0101

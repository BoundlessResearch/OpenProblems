/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148ai-AS1228): does annealed
Glauber dynamics sample the spiked-Wigner posterior in polynomial time beyond `β = λ`?

Source: A. Rajaraman, D. X. Wu, "Markov Chains Approximate Message Passing", arXiv:2512.02384v3,
Section 3, Conjecture 3.5: "There is some threshold β_λ > λ such that for all β < β_λ, annealed
Glauber dynamics samples from the scaled posterior μ_{βM} in poly(N), or even O(N log N) time."
The paper then defines β_λ through the fixed points of its recursion (4) and the AT line.
Model (paper, eq. (1)): `x ~ Unif({±1}^N)`, `M = W + (λ/N) x xᵀ`, `W ~ GOE(N)` with off-diagonal
variance `1/N` and diagonal variance `2/N`; `μ_{βM}(σ) ∝ exp((β/2) σᵀ M σ)`.

What `Goal` states: for every `λ > 1` there is `β_λ > λ` such that for every `β ∈ (0, β_λ)` and all
`ε, δ > 0` there are constants `C, k, N₀` and, for each `N`, a list of inverse temperatures in
`[0, β]` of length at most `C N^k` such that for all `N ≥ N₀`, with probability at least `1 - δ`
over `(x, W)`, heat-bath Glauber dynamics started from the uniform distribution and run with one
step per listed temperature ends at total-variation distance at most `ε` from `μ_{βM}`.

Modelling choices and caveats:
* `β_λ` is existential: `Goal` only asks for SOME threshold above `λ`, while the paper names a
  specific threshold (the AT-line quantity). So `Goal` is weaker than the paper's precise form.
* `λ > 1` is assumed, matching the paper's regime (Theorem 1.7 treats `λ ≥ β > 1`).
* The annealing schedule is any polynomial-length list of temperatures `≤ β` (not necessarily
  monotone); its length bound, and the polynomial degree, may depend on `(ε, δ)`. Only the
  `poly(N)` form is stated, not the stronger `O(N log N)` form.
* Even the range `β ≤ λ` is not known unconditionally: the paper's Glauber guarantees go through
  a transfer from its RGD chain that is conditional on fast-mixing conjectures for the SK model.
* Glauber dynamics: pick a uniform site and resample it from its exact conditional law.
* Related site entry: MATH-AN-PR-0047 (annealed Glauber dynamics in Ising tensor PCA).
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Boundless.Problems.Curated.AnnealedGlauberSpikedWigner

open MeasureTheory

noncomputable section

/-- Spin configurations `σ ∈ {±1}^N`, coded by booleans. -/
abbrev Spins (N : ℕ) := Fin N → Bool

/-- The spin value `±1` of a boolean. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Gibbs weight `exp((β/2) σᵀ M σ)`. -/
def gibbsWeight {N : ℕ} (β : ℝ) (M : Fin N → Fin N → ℝ) (σ : Spins N) : ℝ :=
  Real.exp (β * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, M i j * spinVal (σ i) * spinVal (σ j)))

/-- The Gibbs measure `μ_{βM}` as a probability vector on `{±1}^N`. -/
def gibbs {N : ℕ} (β : ℝ) (M : Fin N → Fin N → ℝ) (σ : Spins N) : ℝ :=
  gibbsWeight β M σ / ∑ τ : Spins N, gibbsWeight β M τ

/-- Conditional probability (under `μ_{βM}`) that site `i` takes value `b` given the rest of `σ`. -/
def condProb {N : ℕ} (β : ℝ) (M : Fin N → Fin N → ℝ) (σ : Spins N) (i : Fin N) (b : Bool) : ℝ :=
  gibbsWeight β M (Function.update σ i b) /
    (gibbsWeight β M (Function.update σ i true) + gibbsWeight β M (Function.update σ i false))

/-- Heat-bath Glauber transition probability `P_{βM}(σ, σ')`: a uniform site is resampled. -/
def glauber {N : ℕ} (β : ℝ) (M : Fin N → Fin N → ℝ) (σ σ' : Spins N) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    ((if σ' = Function.update σ i true then condProb β M σ i true else 0) +
     (if σ' = Function.update σ i false then condProb β M σ i false else 0))

/-- One step of a Markov chain applied to a distribution `ν`. -/
def step {N : ℕ} (P : Spins N → Spins N → ℝ) (ν : Spins N → ℝ) (σ' : Spins N) : ℝ :=
  ∑ σ : Spins N, ν σ * P σ σ'

/-- Law after running Glauber dynamics from the uniform distribution, one step at each listed
inverse temperature, in order. -/
def annealedLaw {N : ℕ} (M : Fin N → Fin N → ℝ) (schedule : List ℝ) : Spins N → ℝ :=
  schedule.foldl (fun ν βt => step (glauber βt M) ν) (fun _ => (1 / 2 : ℝ) ^ N)

/-- Total-variation distance between probability vectors. -/
def tv {N : ℕ} (ν μ : Spins N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Spins N, |ν σ - μ σ|

/-- Index set `{(i, j) : i ≤ j}` of the independent entries of a symmetric matrix. -/
abbrev UpperIdx (N : ℕ) := { p : Fin N × Fin N // p.1 ≤ p.2 }

/-- The symmetric matrix with upper-triangular entries `w`. -/
def symOfUpper {N : ℕ} (w : UpperIdx N → ℝ) (i j : Fin N) : ℝ :=
  if h : i ≤ j then w ⟨(i, j), h⟩ else w ⟨(j, i), le_of_not_ge h⟩

/-- The observation `M = W + (λ/N) x xᵀ`. -/
def spiked {N : ℕ} (lam : ℝ) (x : Spins N) (w : UpperIdx N → ℝ) (i j : Fin N) : ℝ :=
  symOfUpper w i j + (lam / (N : ℝ)) * spinVal (x i) * spinVal (x j)

/-- GOE entry variances: `2/N` on the diagonal, `1/N` off it. -/
def goeVar (N : ℕ) (p : UpperIdx N) : ℝ :=
  if p.1.1 = p.1.2 then 2 / (N : ℝ) else 1 / (N : ℝ)

/-- Density of `GOE(N)` in the independent coordinates. -/
def goeDensity (N : ℕ) (w : UpperIdx N → ℝ) : ℝ :=
  ∏ p : UpperIdx N,
    (1 / Real.sqrt (2 * Real.pi * goeVar N p)) * Real.exp (-(w p) ^ 2 / (2 * goeVar N p))

/-- Probability over `x ~ Unif({±1}^N)` and `W ~ GOE(N)` that the annealed chain ends within
total-variation distance `ε` of `μ_{βM}`. -/
def successProb (N : ℕ) (lam β ε : ℝ) (schedule : List ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ N * ∑ x : Spins N,
    ∫ w : UpperIdx N → ℝ,
      if tv (annealedLaw (spiked lam x w) schedule) (gibbs β (spiked lam x w)) ≤ ε
      then goeDensity N w else 0

/-- Rajaraman–Wu Conjecture 3.5 (polynomial-time form, existential threshold; see header). -/
def Goal : Prop :=
  ∀ lam : ℝ, 1 < lam →
    ∃ βlam : ℝ, lam < βlam ∧
      ∀ β : ℝ, 0 < β → β < βlam →
        ∀ ε δ : ℝ, 0 < ε → 0 < δ →
          ∃ (C k N₀ : ℕ) (sched : ℕ → List ℝ),
            (∀ N, (sched N).length ≤ C * N ^ k) ∧
            (∀ N, ∀ βt ∈ sched N, 0 ≤ βt ∧ βt ≤ β) ∧
            ∀ N, N₀ ≤ N → 1 - δ ≤ successProb N lam β ε (sched N)

end

end Boundless.Problems.Curated.AnnealedGlauberSpikedWigner

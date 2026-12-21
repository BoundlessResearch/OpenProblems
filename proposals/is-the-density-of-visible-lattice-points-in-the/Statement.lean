/-
Boundless Curated (Drive B132fm-FM460): the almost-sure density of visible lattice points
visited by the twisted Pólya walk on ℤ^k is 1/ζ(k).

Source: Meijie Lu, Xianchang Meng, "Visible lattice points in Pólya's walk",
arXiv:2307.16583 (July 2023). Conjecture 1.5: for the twisted Pólya walk of Definition 1.4,
for any integer k ≥ 2 and any initial point q₀ ∈ ℤ^k_{>0}, the density of visible lattice
points visited by the walk is almost surely 1/ζ(k). The paper proves the analogous statement
for the perturbed walk (Theorem 1.2) and notes the standard walk is a special case; the
twisted case is supported only by numerical experiments.

Model of the source.
* Twisted Pólya walk (Definition 1.4): fix vectors γ_r = (γ_{r,1},…,γ_{r,k}) with
  0 ≤ γ_{r,j} ≤ 1, each γ_r ≠ 0, and ∑_r γ_r = (1,…,1) (so ∑_r γ_{r,j} = 1 for each j).
  From the current position q (positive coordinates) the walk steps to q + e_r with
  probability (γ_r · q)/s(q), where s(q) = ∑_j q_j and γ_r · q = ∑_j γ_{r,j} q_j; these
  probabilities are nonnegative and sum to 1. With γ_r = e_r this is the standard walk.
* Visible lattice point (Lemma 2.2, Rearick): n = (n₁,…,n_k) is visible from the origin iff
  gcd(n₁,…,n_k) = 1.
* Density (as for the perturbed walk, Theorem 1.2): with Vₙ = 1 if the n-th visited point is
  visible and 0 otherwise, the density is lim_{N→∞} (1/N) ∑_{n<N} Vₙ.

Formalisation choices.
* The randomness is an i.i.d. sequence U : ℕ → ℝ of Uniform[0,1] variables (the product
  measure `infinitePi (fun _ => unif)`), and the walk is the pathwise inverse-CDF coupling:
  at each step the value u ∈ [0,1] selects the index r whose cumulative probability interval
  [loCut q r, loCut q r + prob q r) contains u. This coupling realises exactly the transition
  probabilities (γ_r · q)/s(q), so the law of `path q₀ U` is the twisted Pólya walk. On the
  probability-zero event that u lies outside every interval the walk stays put; this never
  happens along the actual walk (positive start, probabilities summing to 1).
* ζ(k) is written as the real series ∑_{m≥1} m^{-k} = ∑' m, 1/(m+1)^k, which for k ≥ 2 equals
  the Riemann zeta value ζ(k) ∈ (1,2].
* `Goal` quantifies over all admissible twist parameters γ and all positive integer starts q₀
  with k ≥ 2, and asserts that for almost every U the Cesàro density of visible visited points
  converges to 1/ζ(k). No field carries the answer: visibility is `gcd = 1`, the limit value is
  the literal zeta series, and the walk is built from the transition probabilities.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.GCDMonoid.Finset

open MeasureTheory

namespace Boundless.Problems.Curated.TwistedPolyaVisibleDensity

/-- The `r`-th standard basis vector of `ℤ^k`. -/
def basis {k : ℕ} (r : Fin k) : Fin k → ℤ := Pi.single r 1

/-- Transition probability of a step in direction `r` from position `q`:
`(γ_r · q)/s(q)` with `s(q) = ∑_j q_j`. -/
noncomputable def prob {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℤ) (r : Fin k) : ℝ :=
  (∑ j, γ r j * (q j : ℝ)) / (∑ j, (q j : ℝ))

/-- Lower cut of the cumulative distribution for index `r`: the total probability of the
indices strictly below `r`. -/
noncomputable def loCut {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℤ) (r : Fin k) : ℝ :=
  ∑ r' : Fin k, if (r' : ℕ) < (r : ℕ) then prob γ q r' else 0

/-- One step of the twisted Pólya walk from `q`, driven by a uniform value `u ∈ [0,1]`:
move to `q + e_r` for the index `r` whose cumulative interval `[loCut q r, loCut q r + prob q r)`
contains `u` (and stay at `q` on the measure-zero event that no interval contains `u`). -/
noncomputable def stepPos {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℤ) (u : ℝ) : Fin k → ℤ :=
  haveI : Decidable (∃ r : Fin k, loCut γ q r ≤ u ∧ u < loCut γ q r + prob γ q r) :=
    Classical.dec _
  if h : ∃ r : Fin k, loCut γ q r ≤ u ∧ u < loCut γ q r + prob γ q r then
    q + basis h.choose
  else q

/-- The walk's visited position at time `n`, started at `q₀` and driven by `U`. -/
noncomputable def path {k : ℕ} (γ : Fin k → Fin k → ℝ) (q₀ : Fin k → ℤ) (U : ℕ → ℝ) :
    ℕ → Fin k → ℤ
  | 0 => q₀
  | (n + 1) => stepPos γ (path γ q₀ U n) (U n)

/-- `1` if the `n`-th visited point is visible (its coordinates have `gcd = 1`), else `0`. -/
noncomputable def visIndicator {k : ℕ} (γ : Fin k → Fin k → ℝ) (q₀ : Fin k → ℤ)
    (U : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Finset.gcd (Finset.univ : Finset (Fin k)) (fun j => ((path γ q₀ U n) j).natAbs) = 1
  then 1 else 0

/-- Uniform probability measure on `[0,1]`. -/
noncomputable def unif : Measure ℝ := Measure.restrict volume (Set.Icc 0 1)

instance : IsProbabilityMeasure unif :=
  ⟨by simp [unif, Real.volume_Icc]⟩

/-- Lu–Meng, Conjecture 1.5 (twisted Pólya walk). For every dimension `k ≥ 2`, every admissible
twist `γ` (entries in `[0,1]`, each `γ_r` nonzero, column sums `1`) and every positive integer
start `q₀`, the Cesàro density of visible visited points converges almost surely (under the
i.i.d. Uniform[0,1] randomness driving the walk) to `1/ζ(k)`. -/
def Goal : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (γ : Fin k → Fin k → ℝ),
      (∀ r j, 0 ≤ γ r j) → (∀ r j, γ r j ≤ 1) →
      (∀ j, ∑ r, γ r j = 1) → (∀ r, γ r ≠ 0) →
      ∀ (q₀ : Fin k → ℤ), (∀ j, 0 < q₀ j) →
        ∀ᵐ U ∂(Measure.infinitePi (fun _ : ℕ => unif)),
          Filter.Tendsto
            (fun N : ℕ => (∑ n ∈ Finset.range N, visIndicator γ q₀ U n) / (N : ℝ))
            Filter.atTop
            (nhds (1 / ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ k))

end Boundless.Problems.Curated.TwistedPolyaVisibleDensity

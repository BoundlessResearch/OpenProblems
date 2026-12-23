/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146db-DB730): does Lloyd's
`k`-means method have polynomial smoothed complexity under every Mahalanobis divergence, with a
bound independent of the matrix?

Source: J. Blömer, C. Lammersen, M. Schmidt and C. Sohler, Theoretical Analysis of the k-Means
Algorithm – A Survey (arXiv:1602.08254v1), section "k-means with Bregman divergences / Smoothed
analysis": "It is still an open problem whether the polynomial bound of Arthur et al. [12] on the
smoothed complexity of the k-means algorithm can be generalized to Bregman divergences.
Surprisingly, even for general Mahalanobis divergences this is not known. As Manthey and Röglin
mention, at this point polynomial bounds on the smoothed complexity of the k-means algorithm can
only be achieved for Mahalanobis divergences d_A and input sets P, where the largest eigenvalue of
A is bounded by a polynomial in |P|." Arthur, Manthey and Röglin (arXiv:0904.1113) prove the
polynomial bound for the squared Euclidean distance.

What `Goal` states: there are constants `C, a, b, c` such that for all `1 ≤ k ≤ n`, `d ≥ 1`, every
symmetric positive definite `d × d` matrix `A`, every `n` points `x'_1, …, x'_n ∈ [0,1]^d` and every
`0 < σ ≤ 1`, if each coordinate is perturbed by an independent `N(0, σ²)` variable, the expected
worst-case (over initial partitions) number of iterations of Lloyd's method under
`d_A(x, y) = (x − y)ᵀ A (x − y)` is at most `C n^a d^b (1 + 1/σ)^c`.

Scale invariance and what is open: Lloyd's method under `d_A` and under `d_{tA}` (`t > 0`) behave
identically, so the norm of `A` is irrelevant; writing `A = BᵀB`, the method under `d_A` is the
Euclidean method on the points `Bx`, whose perturbation is Gaussian with covariance `σ²A`. Applying
the Euclidean bound after rescaling gives a bound polynomial in `n`, `d`, `1/σ` and the condition
number `λ_max(A)/λ_min(A)`. The open content of `Goal` is a bound uniform in `A`, i.e. independent
of its condition number.

Modelling choices:
* Lloyd's method: centroids are cluster means (the minimisers for every Bregman divergence, in
  particular `d_A`); each point moves to the nonempty cluster whose centroid is nearest in `d_A`,
  ties broken towards the smallest index (ties have probability zero); the count is the number of
  iterations that change the partition, computed with the fuel `kⁿ + 1` (enough, since the
  potential strictly decreases while the partition changes, except on a null set of ties).
* Initialisation: the maximum over all initial partitions. Starting from centres `c_1, …, c_k` is the
  same as starting from the partition they induce, up to one iteration, so this is the usual
  worst-case-initialisation form of the smoothed bound.
* Perturbation model of Arthur–Manthey–Röglin: unperturbed points in the unit cube, isotropic
  Gaussian noise with `σ ≤ 1`. `k ≤ n`, so no separate dependence on `k` is needed.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.LloydMahalanobisSmoothed

open MeasureTheory ProbabilityTheory

/-- Quadratic form `vᵀ A v`. -/
noncomputable def quadForm {d : ℕ} (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * A i j * v j

/-- `A` is symmetric positive definite. -/
def PosDef {d : ℕ} (A : Fin d → Fin d → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < quadForm A v

/-- Mahalanobis divergence `d_A(x, y) = (x − y)ᵀ A (x − y)`. -/
noncomputable def mahalanobis {d : ℕ} (A : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  quadForm A (x - y)

/-- Mean of cluster `j` (zero if the cluster is empty). -/
noncomputable def centroid {n d k : ℕ} (X : Fin n → Fin d → ℝ) (part : Fin n → Fin k)
    (j : Fin k) : Fin d → ℝ :=
  let S := Finset.univ.filter fun p => part p = j
  fun i => if S.card = 0 then 0 else (∑ p ∈ S, X p i) / S.card

/-- Nearest nonempty cluster centroid to point `p`, ties to the smallest index. -/
noncomputable def nearest {n d k : ℕ} (A : Fin d → Fin d → ℝ) (X : Fin n → Fin d → ℝ)
    (part : Fin n → Fin k) (p : Fin n) : Fin k :=
  ((List.finRange k).foldl
    (fun acc j =>
      if ∃ q, part q = j then
        match acc with
        | none => some j
        | some cur =>
          if mahalanobis A (X p) (centroid X part j) < mahalanobis A (X p) (centroid X part cur)
          then some j else some cur
      else acc)
    none).getD (part p)

/-- One Lloyd iteration. -/
noncomputable def lloydStep {n d k : ℕ} (A : Fin d → Fin d → ℝ) (X : Fin n → Fin d → ℝ)
    (part : Fin n → Fin k) : Fin n → Fin k :=
  fun p => nearest A X part p

/-- Number of partition-changing iterations, with fuel. -/
noncomputable def stepsAux {n d k : ℕ} (A : Fin d → Fin d → ℝ) (X : Fin n → Fin d → ℝ) :
    ℕ → (Fin n → Fin k) → ℕ
  | 0, _ => 0
  | fuel + 1, part =>
    if lloydStep A X part = part then 0 else 1 + stepsAux A X fuel (lloydStep A X part)

/-- Worst case over initial partitions of the number of Lloyd iterations. -/
noncomputable def maxSteps {n d k : ℕ} (A : Fin d → Fin d → ℝ) (X : Fin n → Fin d → ℝ) : ℕ :=
  Finset.univ.sup fun part : Fin n → Fin k => stepsAux A X (k ^ n + 1) part

/-- Independent `N(x'_{p,i}, σ²)` coordinates. -/
noncomputable def perturb {n d : ℕ} (X' : Fin n → Fin d → ℝ) (σ : ℝ) :
    Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun p => Measure.pi fun i => gaussianReal (X' p i) ⟨σ ^ 2, sq_nonneg σ⟩

/-- Polynomial smoothed complexity of Lloyd's method, uniformly over Mahalanobis divergences. -/
def Goal : Prop :=
  ∃ C a b c : ℕ, ∀ n d k : ℕ, 1 ≤ k → k ≤ n → 1 ≤ d →
    ∀ A : Fin d → Fin d → ℝ, PosDef A →
    ∀ X' : Fin n → Fin d → ℝ, (∀ p i, X' p i ∈ Set.Icc (0 : ℝ) 1) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∫⁻ X, (maxSteps (k := k) A X : ENNReal) ∂(perturb X' σ) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ a * (d : ℝ) ^ b * (1 + 1 / σ) ^ c)

end Boundless.Problems.Curated.LloydMahalanobisSmoothed

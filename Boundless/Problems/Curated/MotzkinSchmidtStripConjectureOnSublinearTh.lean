import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# AS1570: Motzkin-Schmidt Strip Conjecture on Sublinear Three-Point Strip Width in the Unit Square

Primary source:
Krishnendu Bhowmick and Kurt Klement Gottwald (TU Chemnitz),
*On the Motzkin-Schmidt strip problem*,
https://arxiv.org/html/2612.09811v1 (December 6, 2026), Section 1, Conjecture 1.

Open-problem statement (verbatim):
"For every $\varepsilon > 0$ and all sufficiently large $n$, every set of $n$ points in the unit square has three points in a strip of width at most $\varepsilon / n$."

Context:
Let $\Phi(n)$ denote the supremum over all $n$-point subsets $P \subset [0,1]^2$ of the minimum width
of a parallel strip containing three distinct points of $P$. A trivial vertical-strip pigeonhole argument
gives $\Phi(n) \le 2 / (n - 1)$, improved by Bhowmick and Gottwald (Theorem 1.2) to
$\limsup_{n \to \infty} n \Phi(n) \le 3/4$. On the lower-bound side, Theorem 1.1 of Bhowmick and Gottwald
proves $\Phi(n) \ge 10^{-13} n^{-194/103}$ for all $n \ge 3$ via a recursive Cantor-graph construction,
improving Erdős's modular parabola $c n^{-2}$, Komlós-Pintz-Szemerédi $(\log n)/n^2$, and
Niedbala's $c n^{-2 + 1/177022}$. Whether $\lim_{n \to \infty} n \Phi(n) = 0$ remains open.
-/

namespace AI4S.Batch206.AS1570

/-- A point `p = (x, y)` lies in the closed unit square `[0, 1]^2`. -/
def InUnitSquare (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

/-- A direction vector `u = (ux, uy)` has Euclidean norm `1`. -/
def IsUnitVector (u : ℝ × ℝ) : Prop :=
  u.1 ^ 2 + u.2 ^ 2 = 1

/--
A point `p` lies in the closed parallel strip with unit normal `u`, lower offset `c`, and width `w`:
`c ≤ u · p ≤ c + w`. When `IsUnitVector u` and `0 ≤ w`, the Euclidean distance between the two
bounding parallel lines is exactly `w`.
-/
def InStrip (u : ℝ × ℝ) (c w : ℝ) (p : ℝ × ℝ) : Prop :=
  c ≤ u.1 * p.1 + u.2 * p.2 ∧ u.1 * p.1 + u.2 * p.2 ≤ c + w

/-- A finite planar point set `P` has three distinct points contained in a parallel strip of width `w`. -/
def HasThreePointsInStrip (P : Finset (ℝ × ℝ)) (w : ℝ) : Prop :=
  ∃ (u : ℝ × ℝ) (c : ℝ) (T : Finset (ℝ × ℝ)),
    IsUnitVector u ∧ T ⊆ P ∧ T.card = 3 ∧ ∀ p ∈ T, InStrip u c w p

/-- Monotonicity in strip width: if three points fit in a strip of width `w₁`, they fit in any wider strip `w₂ ≥ w₁`. -/
theorem hasThreePointsInStrip_mono {P : Finset (ℝ × ℝ)} {w₁ w₂ : ℝ}
    (h : HasThreePointsInStrip P w₁) (hw : w₁ ≤ w₂) :
    HasThreePointsInStrip P w₂ := by
  rcases h with ⟨u, c, T, hu, hsub, hcard, hstrip⟩
  refine ⟨u, c, T, hu, hsub, hcard, ?_⟩
  intro p hp
  have hp' := hstrip p hp
  exact ⟨hp'.1, by linarith [hp'.2, hw]⟩

/-- Sanity check: any set of at least three points in the unit square fits in a vertical strip of width `1`. -/
theorem unitSquare_three_points_strip_width_one (P : Finset (ℝ × ℝ))
    (hcard : 3 ≤ P.card) (hsq : ∀ p ∈ P, InUnitSquare p) :
    HasThreePointsInStrip P 1 := by
  obtain ⟨T, hsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨(1, 0), 0, T, ?_, hsub, hTcard, ?_⟩
  · unfold IsUnitVector
    norm_num
  · intro p hp
    have hpin : InUnitSquare p := hsq p (hsub hp)
    unfold InStrip
    constructor <;> linarith [hpin.1, hpin.2.1]

/-- Sanity check: three distinct points on a horizontal line lie in a strip of width `0`. -/
theorem three_horizontal_points_zero_width (x₁ x₂ x₃ y : ℝ)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    HasThreePointsInStrip {(x₁, y), (x₂, y), (x₃, y)} 0 := by
  refine ⟨(0, 1), y, {(x₁, y), (x₂, y), (x₃, y)}, ?_, Finset.Subset.rfl, ?_, ?_⟩
  · unfold IsUnitVector
    norm_num
  · simp [h12, h13, h23]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> (unfold InStrip; constructor <;> linarith)

/--
**Motzkin-Schmidt Strip Conjecture** (Bhowmick and Gottwald, arXiv:2612.09811v1, Section 1, Conjecture 1):
For every $\varepsilon > 0$ and all sufficiently large $n$, every set of $n$ points in the unit square
$[0,1]^2$ has three distinct points in a parallel strip of width at most $\varepsilon / n$.
-/
def MotzkinSchmidtStripConjecture : Prop :=
  ∀ eps : ℝ, 0 < eps →
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ∀ P : Finset (ℝ × ℝ), P.card = n →
          (∀ p ∈ P, InUnitSquare p) →
            HasThreePointsInStrip P (eps / (n : ℝ))

end AI4S.Batch206.AS1570
